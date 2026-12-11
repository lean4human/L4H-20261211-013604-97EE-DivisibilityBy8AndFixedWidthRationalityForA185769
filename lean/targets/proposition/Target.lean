import Mathlib

open Classical

/-- Source (note.tex, Section 1): trace-admissible `(n+1) × m` binary arrays. -/
def traceAdmissible (n m : ℕ) (A : Fin (n + 1) → Fin m → Bool) : Prop :=
  let e : ℕ → ℕ → ℕ := fun i j =>
    if h : i < n + 1 ∧ j < m then (A ⟨i, h.1⟩ ⟨j, h.2⟩).toNat else 0
  let t : ℕ → ℕ → ℕ := fun i j => e i j + e (i + 1) (j + 1)
  (∀ i j : ℕ, i < n → j + 2 < m → t i j ≠ t i (j + 1)) ∧
  (∀ i j : ℕ, i + 1 < n → j + 1 < m → t i j ≠ t (i + 1) j)

/-- Number of admissible `(n+1) × m` binary arrays. -/
noncomputable def traceCount (n m : ℕ) : ℕ :=
  Nat.card {A : Fin (n + 1) → Fin m → Bool // traceAdmissible n m A}

/-- Source (Section 6): `b_{n,k}` counts admissible `(n+1) × (k+1)` arrays (A185769). -/
noncomputable def hardinB (n k : ℕ) : ℕ := traceCount n (k + 1)

/-- Entry `r_j` of a binary row of length `m` as a natural number (0 out of range). -/
def rowVal {m : ℕ} (r : Fin m → Bool) (j : ℕ) : ℕ :=
  if h : j < m then (r ⟨j, h⟩).toNat else 0

/-- Source (Section 2): `τ_j(r,s) = r_j + s_{j+1}`. -/
def tau {m : ℕ} (p : (Fin m → Bool) × (Fin m → Bool)) (j : ℕ) : ℕ :=
  rowVal p.1 j + rowVal p.2 (j + 1)

/-- Source (Section 2): state set `S_m = {(r,s) : τ_j ≠ τ_{j+1} for 0 ≤ j < m-2}`. -/
def inStates (m : ℕ) (p : (Fin m → Bool) × (Fin m → Bool)) : Prop :=
  ∀ j : ℕ, j + 2 < m → tau p j ≠ tau p (j + 1)

/-- The state type `S_m`. -/
abbrev States (m : ℕ) := {p : (Fin m → Bool) × (Fin m → Bool) // inStates m p}

/-- Source (Section 2): transfer matrix `T_m`; entry `((r,s),(s',t))` is `1` exactly when
`s' = s` and `τ_j(r,s) ≠ τ_j(s,t)` for every `0 ≤ j < m-1`. -/
noncomputable def transferMatrix (m : ℕ) : Matrix (States m) (States m) ℤ :=
  fun p q => if p.1.2 = q.1.1 ∧ ∀ j : ℕ, j + 1 < m → tau p.1 j ≠ tau q.1 j then 1 else 0

/-- Eventual homogeneous linear recurrence with fixed rational coefficients. -/
def EventuallyLinRec (u : ℕ → ℚ) : Prop :=
  ∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    u (n + d) = ∑ j : Fin d, c j * u (n + d - (j.val + 1))

/-- Corollary 7: (i) `8 ∣ b_{n,k}` for all `n, k ≥ 1`; (ii) for each `k ≥ 1`,
`Σ_{n≥1} b_{n,k} z^n = z 1ᵀ (I - z T_{k+1})⁻¹ 1` in `ℚ⟦z⟧`; (iii) every fixed column
`n ↦ b_{n,k}` and every fixed row `k ↦ b_{n,k}` satisfies an eventual homogeneous
linear recurrence with fixed rational coefficients. -/
def wishpool_target_prop : Prop :=
  (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 8 ∣ hardinB n k) ∧
  (∀ k : ℕ, 1 ≤ k →
    let M : Matrix (States (k + 1)) (States (k + 1)) (PowerSeries ℚ) :=
      1 - (PowerSeries.X : PowerSeries ℚ) •
        (transferMatrix (k + 1)).map (fun x : ℤ => (x : PowerSeries ℚ))
    PowerSeries.mk (fun n => if n = 0 then 0 else (hardinB n k : ℚ))
      = PowerSeries.X * ∑ p : States (k + 1), ∑ q : States (k + 1), M⁻¹ p q) ∧
  (∀ k : ℕ, 1 ≤ k → EventuallyLinRec (fun n => (hardinB n k : ℚ))) ∧
  (∀ n : ℕ, 1 ≤ n → EventuallyLinRec (fun k => (hardinB n k : ℚ)))
