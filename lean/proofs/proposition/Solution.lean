import Target

private def cornerClass (n k : ℕ) (i : Fin (n + 1)) (j : Fin (k + 1)) : Fin 3 :=
  if i = 0 ∧ j = Fin.last k then 0 else if i = Fin.last n ∧ j = 0 then 1 else 2

private def pivot (n k : ℕ) (b : Fin 3) : Fin (n + 1) × Fin (k + 1) :=
  ![(0, Fin.last k), (Fin.last n, 0), (0, 0)] b

private theorem pivot_class {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (b : Fin 3) :
    cornerClass n k (pivot n k b).1 (pivot n k b).2 = b := by
  have hn' : (Fin.last n : Fin (n + 1)) ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
    omega
  have hk' : (Fin.last k : Fin (k + 1)) ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
    omega
  fin_cases b <;> simp [pivot, cornerClass, hn', Ne.symm hn', Ne.symm hk']

private def flipBit (a b : Bool) : Bool := if b then !a else a

private theorem flip_self (a : Bool) : flipBit a a = false := by
  cases a <;> rfl

private theorem flip_false (a : Bool) : flipBit false a = a := by
  cases a <;> rfl

private theorem flip_again (a b : Bool) : flipBit (flipBit a b) b = a := by
  cases a <;> cases b <;> rfl

private def flipClasses {n k : ℕ} (A : Fin (n + 1) → Fin (k + 1) → Bool)
    (bits : Fin 3 → Bool) : Fin (n + 1) → Fin (k + 1) → Bool :=
  fun i j => flipBit (A i j) (bits (cornerClass n k i j))

private def traceAt {n k : ℕ} (A : Fin (n + 1) → Fin (k + 1) → Bool) (i j : ℕ) : ℕ :=
  let e : ℕ → ℕ → ℕ := fun r c =>
    if h : r < n + 1 ∧ c < k + 1 then (A ⟨r, h.1⟩ ⟨c, h.2⟩).toNat else 0
  e i j + e (i + 1) (j + 1)

private theorem flip_trace {n k : ℕ} (A : Fin (n + 1) → Fin (k + 1) → Bool)
    (bits : Fin 3 → Bool) {i j : ℕ} (hi : i < n) (hj : j < k) :
    traceAt (flipClasses A bits) i j =
      if bits 2 then 2 - traceAt A i j else traceAt A i j := by
  have h₀ : i < n + 1 ∧ j < k + 1 := by omega
  have h₁ : i + 1 < n + 1 ∧ j + 1 < k + 1 := by omega
  have notTopRight : (⟨j, h₀.2⟩ : Fin (k + 1)) ≠ Fin.last k := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have notBottomLeft : (⟨i, h₀.1⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have notTop : (⟨i + 1, h₁.1⟩ : Fin (n + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have notLeft : (⟨j + 1, h₁.2⟩ : Fin (k + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  simp only [traceAt, dite_eq_left h₀, dite_eq_left h₁, flipClasses, cornerClass, notTopRight,
    notBottomLeft, notTop, notLeft, and_false, false_and, ite_false]
  cases bits 2 <;> cases A ⟨i, h₀.1⟩ ⟨j, h₀.2⟩ <;>
    cases A ⟨i + 1, h₁.1⟩ ⟨j + 1, h₁.2⟩ <;> rfl

private theorem trace_bound {n k : ℕ} {A : Fin (n + 1) → Fin (k + 1) → Bool} (i j : ℕ) :
    traceAt A i j ≤ 2 := by
  simp only [traceAt]
  have hb (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
  change _ + _ ≤ 1 + 1
  apply Nat.add_le_add <;> split <;> first | apply hb | decide

private theorem flip_admissible {n k : ℕ} {A : Fin (n + 1) → Fin (k + 1) → Bool}
    (bits : Fin 3 → Bool) (hA : traceAdmissible n (k + 1) A) :
    traceAdmissible n (k + 1) (flipClasses A bits) := by
  change (∀ i j, i < n → j + 2 < k + 1 → traceAt A i j ≠ traceAt A i (j + 1)) ∧
    (∀ i j, i + 1 < n → j + 1 < k + 1 → traceAt A i j ≠ traceAt A (i + 1) j) at hA
  change (∀ i j, i < n → j + 2 < k + 1 →
      traceAt (flipClasses A bits) i j ≠ traceAt (flipClasses A bits) i (j + 1)) ∧
    (∀ i j, i + 1 < n → j + 1 < k + 1 →
      traceAt (flipClasses A bits) i j ≠ traceAt (flipClasses A bits) (i + 1) j)
  constructor
  · intro i j hi hj
    rw [flip_trace A bits hi (by omega), flip_trace A bits hi (by omega)]
    have hd := hA.1 i j hi hj
    have ha := trace_bound (A := A) i j
    have hb := trace_bound (A := A) i (j + 1)
    cases bits 2 <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · intro i j hi hj
    rw [flip_trace A bits (by omega) (by omega), flip_trace A bits hi (by omega)]
    have hd := hA.2 i j hi hj
    have ha := trace_bound (A := A) i j
    have hb := trace_bound (A := A) (i + 1) j
    cases bits 2 <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega

private abbrev Admissible (n k : ℕ) :=
  {A : Fin (n + 1) → Fin (k + 1) → Bool // traceAdmissible n (k + 1) A}

private abbrev Normalized (n k : ℕ) :=
  {A : Fin (n + 1) → Fin (k + 1) → Bool //
    traceAdmissible n (k + 1) A ∧ ∀ b, A (pivot n k b).1 (pivot n k b).2 = false}

private def pivotBits {n k : ℕ} (A : Fin (n + 1) → Fin (k + 1) → Bool)
    (b : Fin 3) : Bool :=
  A (pivot n k b).1 (pivot n k b).2

private theorem flip_pivot {n k : ℕ} (A : Fin (n + 1) → Fin (k + 1) → Bool)
    (bits : Fin 3 → Bool) (hn : 1 ≤ n) (hk : 1 ≤ k) (b : Fin 3) :
    pivotBits (flipClasses A bits) b = flipBit (pivotBits A b) (bits b) := by
  unfold pivotBits flipClasses
  rw [pivot_class hn hk]

private def normalizeEquiv {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Admissible n k ≃ (Fin 3 → Bool) × Normalized n k where
  toFun A := (pivotBits A.1, ⟨flipClasses A.1 (pivotBits A.1), flip_admissible _ A.2, by
    intro b
    change pivotBits (flipClasses A.1 (pivotBits A.1)) b = false
    rw [flip_pivot _ _ hn hk, flip_self]⟩)
  invFun p := ⟨flipClasses p.2.1 p.1, flip_admissible _ p.2.2.1⟩
  left_inv A := by
    ext i j
    exact flip_again _ _
  right_inv p := by
    have hbits : pivotBits (flipClasses p.2.1 p.1) = p.1 := by
      funext b
      rw [flip_pivot _ _ hn hk, show pivotBits p.2.1 b = false from p.2.2.2 b, flip_false]
    apply Prod.ext hbits
    apply Subtype.ext
    change flipClasses (flipClasses p.2.1 p.1) (pivotBits (flipClasses p.2.1 p.1)) = p.2.1
    rw [hbits]
    funext i j
    exact flip_again _ _

private theorem count_dvd {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : 8 ∣ hardinB n k := by
  change 8 ∣ Nat.card (Admissible n k)
  rw [Nat.card_congr (normalizeEquiv hn hk), Nat.card_prod]
  have h : Nat.card (Fin 3 → Bool) = 8 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [h]
  exact dvd_mul_right 8 _

private theorem trace_transpose {n k : ℕ} (A : Fin (n + 1) → Fin (k + 1) → Bool)
    (i j : ℕ) :
    traceAt (fun (c : Fin (k + 1)) (r : Fin (n + 1)) => A r c) j i = traceAt A i j := by
  simp only [traceAt]
  by_cases h₀ : i < n + 1 ∧ j < k + 1
  · by_cases h₁ : i + 1 < n + 1 ∧ j + 1 < k + 1
    · rw [dite_eq_left h₀, dite_eq_left h₀.symm,
        dite_eq_left h₁, dite_eq_left h₁.symm]
    · rw [dite_eq_left h₀, dite_eq_left h₀.symm,
        dite_eq_right h₁, dite_eq_right (mt And.symm h₁)]
  · by_cases h₁ : i + 1 < n + 1 ∧ j + 1 < k + 1
    · rw [dite_eq_right h₀, dite_eq_right (mt And.symm h₀),
        dite_eq_left h₁, dite_eq_left h₁.symm]
    · rw [dite_eq_right h₀, dite_eq_right (mt And.symm h₀),
        dite_eq_right h₁, dite_eq_right (mt And.symm h₁)]

private theorem transpose_admissible {n k : ℕ} {A : Fin (n + 1) → Fin (k + 1) → Bool}
    (hA : traceAdmissible n (k + 1) A) :
    traceAdmissible k (n + 1) (fun c r => A r c) := by
  change (∀ i j, i < n → j + 2 < k + 1 → traceAt A i j ≠ traceAt A i (j + 1)) ∧
    (∀ i j, i + 1 < n → j + 1 < k + 1 → traceAt A i j ≠ traceAt A (i + 1) j) at hA
  constructor
  · intro i j hi hj
    change traceAt (fun c r => A r c) i j ≠ traceAt (fun c r => A r c) i (j + 1)
    simpa only [trace_transpose] using hA.2 j i (by omega) (by omega)
  · intro i j hi hj
    change traceAt (fun c r => A r c) i j ≠ traceAt (fun c r => A r c) (i + 1) j
    simpa only [trace_transpose] using hA.1 j i (by omega) (by omega)

private theorem count_transpose (n k : ℕ) : hardinB n k = hardinB k n := by
  change Nat.card (Admissible n k) = Nat.card (Admissible k n)
  exact Nat.card_congr
    { toFun := fun A => ⟨fun c r => A.1 r c, transpose_admissible A.2⟩
      invFun := fun A => ⟨fun c r => A.1 r c, transpose_admissible A.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open PowerSeries in
private noncomputable def matrixSeries {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℚ) : Matrix ι ι (PowerSeries ℚ) :=
  fun p q => mk fun n => (T ^ n) p q

open PowerSeries in
private theorem matrixSeries_inv {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℚ) :
    (1 - (X : PowerSeries ℚ) • T.map C : Matrix ι ι (PowerSeries ℚ))⁻¹ = matrixSeries T := by
  let M : Matrix ι ι (PowerSeries ℚ) := 1 - (X : PowerSeries ℚ) • T.map C
  have hconst : M.map constantCoeff = (1 : Matrix ι ι ℚ) := by
    ext p q
    by_cases hpq : p = q
    · subst q
      simp [M]
    · simp [M, hpq]
  have hdet : IsUnit M.det := by
    have h := RingHom.map_det constantCoeff M
    change constantCoeff M.det = (M.map constantCoeff).det at h
    rw [isUnit_iff_constantCoeff, h, hconst, Matrix.det_one]
    exact isUnit_one
  have hmul : M * matrixSeries T = 1 := by
    rw [show M = 1 - (X : PowerSeries ℚ) • T.map C from rfl, sub_mul, one_mul, smul_mul_assoc]
    apply Matrix.ext
    intro p q
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      by_cases hpq : p = q
      · subst q
        simp [matrixSeries, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      · simp [matrixSeries, hpq, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
    | succ n =>
      have hm :
          coeff n ((T.map C * matrixSeries T) p q) = (T ^ (n + 1)) p q := by
        rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, map_sum]
        simp only [Matrix.map_apply, coeff_C_mul, matrixSeries, coeff_mk]
      have hz : coeff (n + 1) ((1 : Matrix ι ι (PowerSeries ℚ)) p q) = 0 := by
        by_cases hpq : p = q
        · subst q
          simp [coeff_one]
        · simp [hpq]
      simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matrixSeries, hm, hz]
  calc
    M⁻¹ = M⁻¹ * 1 := (mul_one _).symm
    _ = M⁻¹ * (M * matrixSeries T) := by rw [hmul]
    _ = matrixSeries T := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]

private abbrev Walks {ι : Type} (R : ι → ι → Prop) (l : ℕ) :=
  {f : Fin (l + 1) → ι // ∀ i : Fin l, R (f i.castSucc) (f i.succ)}

private abbrev WalksFrom {ι : Type} (R : ι → ι → Prop) (l : ℕ) (p : ι) :=
  {f : Walks R l // f.1 0 = p}

private def walkSucc {ι : Type} (R : ι → ι → Prop) (l : ℕ) (p : ι) :
    WalksFrom R (l + 1) p ≃ Σ q : {q // R p q}, WalksFrom R l q.1 where
  toFun f := ⟨⟨f.1.1 (0 : Fin (l + 1)).succ, by
    have h := f.1.2 (0 : Fin (l + 1))
    rw [Fin.castSucc_zero, f.2] at h
    exact h⟩, ⟨⟨Fin.tail f.1.1, fun i => f.1.2 i.succ⟩, rfl⟩⟩
  invFun f := ⟨⟨Fin.cons p f.2.1.1, by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [f.2.2] using f.1.2
    · simpa using f.2.1.2 j⟩, by simp⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    change Fin.cons p (Fin.tail f.1.1) = f.1.1
    calc
      Fin.cons p (Fin.tail f.1.1) = Fin.cons (f.1.1 0) (Fin.tail f.1.1) :=
        congrArg (fun x => Fin.cons x (Fin.tail f.1.1)) f.2.symm
      _ = f.1.1 := Fin.cons_self_tail _
  right_inv f := by
    rcases f with ⟨⟨q, hq⟩, ⟨⟨f, hf⟩, h0⟩⟩
    change f 0 = q at h0
    subst q
    rfl

private def walkStart {ι : Type} (R : ι → ι → Prop) (l : ℕ) :
    Walks R l ≃ Σ p, WalksFrom R l p where
  toFun f := ⟨f.1 0, f, rfl⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨p, f, hf⟩
    subst p
    rfl

private theorem card_walk_zero {ι : Type} (R : ι → ι → Prop) (p : ι) :
    Nat.card (WalksFrom R 0 p) = 1 := by
  have : Nonempty (WalksFrom R 0 p) :=
    ⟨⟨⟨fun _ => p, fun i => Fin.elim0 i⟩, rfl⟩⟩
  have : Subsingleton (WalksFrom R 0 p) := ⟨fun f g => by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    simpa [hi] using f.2.trans g.2.symm⟩
  exact Nat.card_unique

private theorem card_walkFrom {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → ι → Prop)
    [DecidableRel R] (T : Matrix ι ι ℚ) (hT : ∀ p q, T p q = if R p q then 1 else 0)
    (l : ℕ) (p : ι) :
    (Nat.card (WalksFrom R l p) : ℚ) = ∑ q, (T ^ l) p q := by
  classical
  induction l generalizing p with
  | zero =>
    rw [card_walk_zero, pow_zero, Nat.cast_one]
    simp [Matrix.one_apply]
  | succ l ih =>
    rw [Nat.card_congr (walkSucc R l p), Nat.card_sigma, Nat.cast_sum]
    simp_rw [ih]
    symm
    calc
      ∑ q, (T ^ (l + 1)) p q =
          ∑ x, if R p x then ∑ q, (T ^ l) x q else 0 := by
            simp_rw [pow_succ', Matrix.mul_apply]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.mul_sum, hT]
            split <;> simp
      _ = ∑ x : {x // R p x}, ∑ q, (T ^ l) x.1 q := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (fun x => by simp) _

private theorem card_walks {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → ι → Prop)
    [DecidableRel R] (T : Matrix ι ι ℚ) (hT : ∀ p q, T p q = if R p q then 1 else 0) (l : ℕ) :
    (Nat.card (Walks R l) : ℚ) = ∑ p, ∑ q, (T ^ l) p q := by
  rw [Nat.card_congr (walkStart R l), Nat.card_sigma, Nat.cast_sum]
  simp_rw [card_walkFrom R T hT l]

private def compatible {m : ℕ} (p q : States m) : Prop :=
  p.1.2 = q.1.1 ∧ ∀ j : ℕ, j + 1 < m → tau p.1 j ≠ tau q.1 j

private def adjacentRows {n m : ℕ} (A : Fin (n + 1) → Fin m → Bool)
    (i : Fin n) : (Fin m → Bool) × (Fin m → Bool) :=
  (A i.castSucc, A i.succ)

private theorem adjacent_trace {n k : ℕ} (A : Fin (n + 1) → Fin (k + 1) → Bool)
    (i : Fin n) {j : ℕ} (hj : j + 1 < k + 1) :
    tau (adjacentRows A i) j = traceAt A i j := by
  have hj₀ : j < k + 1 := by omega
  have hi : i.val < n + 1 := by have := i.isLt; omega
  have hi₁ : i.val + 1 < n + 1 := by have := i.isLt; omega
  simp [tau, adjacentRows, rowVal, traceAt, hi, hi₁, hj₀, hj]
  rfl

private def rowsToWalk {l k : ℕ} (A : Admissible (l + 1) k) :
    Walks (@compatible (k + 1)) l :=
  ⟨fun i => ⟨adjacentRows A.1 i, by
    intro j hj
    rw [adjacent_trace _ _ (by omega), adjacent_trace _ _ (by omega)]
    exact A.2.1 i j i.isLt hj⟩, by
    intro i
    refine ⟨rfl, ?_⟩
    intro j hj
    change tau (adjacentRows A.1 i.castSucc) j ≠ tau (adjacentRows A.1 i.succ) j
    rw [adjacent_trace _ _ hj, adjacent_trace _ _ hj]
    exact A.2.2 i j (by have := i.isLt; omega) hj⟩

private def walkRows {l k : ℕ} (f : Walks (@compatible (k + 1)) l) :
    Fin (l + 2) → Fin (k + 1) → Bool :=
  Fin.cons (f.1 0).1.1 (fun i => (f.1 i).1.2)

private theorem recovered_pair {l k : ℕ} (f : Walks (@compatible (k + 1)) l)
    (i : Fin (l + 1)) : adjacentRows (walkRows f) i = (f.1 i).1 := by
  apply Prod.ext
  · refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact (f.2 j).1
  · rfl

private def walkToRows {l k : ℕ} (f : Walks (@compatible (k + 1)) l) :
    Admissible (l + 1) k :=
  ⟨walkRows f, by
    constructor
    · intro i j hi hj
      change traceAt (walkRows f) i j ≠ traceAt (walkRows f) i (j + 1)
      let x : Fin (l + 1) := ⟨i, hi⟩
      change traceAt (walkRows f) x j ≠ traceAt (walkRows f) x (j + 1)
      rw [← adjacent_trace _ x (by omega), ← adjacent_trace _ x (by omega), recovered_pair]
      exact (f.1 x).2 j hj
    · intro i j hi hj
      change traceAt (walkRows f) i j ≠ traceAt (walkRows f) (i + 1) j
      let x : Fin l := ⟨i, by omega⟩
      change traceAt (walkRows f) x.castSucc j ≠ traceAt (walkRows f) x.succ j
      rw [← adjacent_trace _ x.castSucc hj, ← adjacent_trace _ x.succ hj,
        recovered_pair, recovered_pair]
      exact (f.2 x).2 j hj⟩

private def arrayWalkEquiv (l k : ℕ) : Admissible (l + 1) k ≃ Walks (@compatible (k + 1)) l where
  toFun := rowsToWalk
  invFun := walkToRows
  left_inv A := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv f := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact recovered_pair f i

open scoped Classical in
private noncomputable def transferRat (k : ℕ) : Matrix (States (k + 1)) (States (k + 1)) ℚ :=
  (transferMatrix (k + 1)).map fun t : ℤ => (t : ℚ)

open scoped Classical in
private theorem hardin_walk_card (l k : ℕ) :
    (hardinB (l + 1) k : ℚ) = ∑ p, ∑ q, (transferRat k ^ l) p q := by
  classical
  change (Nat.card (Admissible (l + 1) k) : ℚ) = _
  rw [Nat.card_congr (arrayWalkEquiv l k)]
  apply card_walks compatible
  intro p q
  by_cases h : p.1.2 = q.1.1 ∧ ∀ j : ℕ, j + 1 < k + 1 → tau p.1 j ≠ tau q.1 j
  · simp [transferRat, transferMatrix, compatible, h]
  · simp [transferRat, transferMatrix, compatible]

open PowerSeries in
open scoped Classical in
private theorem hardin_series (k : ℕ) :
    let M : Matrix (States (k + 1)) (States (k + 1)) (PowerSeries ℚ) :=
      1 - (X : PowerSeries ℚ) •
        (transferMatrix (k + 1)).map (fun x : ℤ => (x : PowerSeries ℚ))
    mk (fun n => if n = 0 then 0 else (hardinB n k : ℚ))
      = X * ∑ p : States (k + 1), ∑ q : States (k + 1), M⁻¹ p q := by
  dsimp only
  have hmap : (transferRat k).map C =
      (transferMatrix (k + 1)).map (fun x : ℤ => (x : PowerSeries ℚ)) := by
    apply Matrix.ext
    intro p q
    simp [transferRat]
  rw [← hmap, matrixSeries_inv]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mk, ite_eq_right (Nat.succ_ne_zero _)]
    simp only [map_sum, matrixSeries, coeff_mk]
    exact hardin_walk_card n k

private theorem power_rec {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℚ) (l : ℕ) :
    let d := T.charpoly.natDegree
    T ^ (l + d) =
      ∑ j : Fin d, (-T.charpoly.coeff (d - (j.val + 1))) • T ^ (l + (d - (j.val + 1))) := by
  classical
  dsimp only
  let d := T.charpoly.natDegree
  have h := Matrix.aeval_self_charpoly T
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    Polynomial.coeff_natDegree, T.charpoly_monic, one_smul] at h
  have hpower : T ^ d = -∑ i ∈ Finset.range d, T.charpoly.coeff i • T ^ i := by
    exact eq_neg_of_add_eq_zero_right h
  rw [pow_add, hpower, Matrix.mul_neg, Matrix.mul_sum, ← Finset.sum_neg_distrib]
  simp_rw [Matrix.mul_smul, ← pow_add, ← neg_smul]
  rw [← Fin.sum_univ_eq_sum_range]
  let f : Fin d → Matrix ι ι ℚ := fun j => (-T.charpoly.coeff j.val) • T ^ (l + j.val)
  change ∑ j, f j = _
  rw [← Equiv.sum_comp (Fin.revPerm) f]
  apply Finset.sum_congr rfl
  intro j _
  have hindex : (Fin.rev j).val = d - (j.val + 1) := rfl
  change (-T.charpoly.coeff (Fin.rev j).val) • T ^ (l + (Fin.rev j).val) = _
  rw [hindex]

private theorem sum_entries_smul {ι β : Type} [Fintype ι] [Fintype β]
    (c : β → ℚ) (M : β → Matrix ι ι ℚ) :
    (∑ p, ∑ q, (∑ j, c j • M j) p q) = ∑ j, c j * ∑ p, ∑ q, M j p q := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ p, ∑ q, ∑ j, c j * M j p q) = ∑ p, ∑ j, ∑ q, c j * M j p q :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ p, ∑ q, c j * M j p q := Finset.sum_comm
    _ = ∑ j, c j * ∑ p, ∑ q, M j p q := by simp_rw [Finset.mul_sum]

open scoped Classical in
private theorem hardin_column (k : ℕ) :
    EventuallyLinRec (fun n => (hardinB n k : ℚ)) := by
  let T := transferRat k
  let d := T.charpoly.natDegree
  let coeffs : Fin d → ℚ := fun j => -T.charpoly.coeff (d - (j.val + 1))
  refine ⟨d, coeffs, 1, ?_⟩
  intro n hn
  dsimp only
  let l := n - 1
  have hl : l + 1 = n := by dsimp [l]; omega
  have htop : (l + d) + 1 = n + d := by omega
  rw [← htop, hardin_walk_card]
  change ∑ p, ∑ q, (T ^ (l + d)) p q = _
  rw [power_rec T l]
  change (∑ p, ∑ q, (∑ j : Fin d, coeffs j • T ^ (l + (d - (j.val + 1)))) p q) = _
  rw [sum_entries_smul]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val < d := j.isLt
  have hidx : (l + (d - (j.val + 1))) + 1 = (l + d) + 1 - (j.val + 1) := by omega
  rw [← hidx, hardin_walk_card]

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨fun _ _ hn hk => count_dvd hn hk, fun k _ => hardin_series k,
    fun k _ => hardin_column k,
    fun n _ => by simpa only [count_transpose] using hardin_column n⟩
