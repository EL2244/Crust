import Freshet.Proof.Views.HideSpan
/-! # Two locks: the key's polynomial evaluates to the first lock at 0

`keyPoly` interpolates `Φ(0, ·)` at the first `f + 1` parties' points. For the first lock of a dealt view, `Φ(0, ·)` is
a polynomial of degree at most `f` (the known part has degree at most `f`, and the free part adds a multiple of `Z`),
so the interpolation recovers it, and its coefficients evaluate to `Φ(0, y)` everywhere (`keyPoly_eval`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function Polynomial

variable {St : Setting}

/-- One polynomial of a dealt view at `a = 0`, as a polynomial in its second variable. -/
def rowPoly (ψ : Known St) (φ : Free St) (k : Fin 4) : St.F[X] :=
  (∑ l, ∑ τ : Fin (St.f + 1), C (ψ k l τ * 0 ^ (l : ℕ)) * X ^ (τ : ℕ)) +
    C (Zc 0 * ∑ l, ∑ τ : Fin 1, φ k l τ * 0 ^ (l : ℕ)) * zPoly

theorem rowPoly_eval (ψ : Known St) (φ : Free St) (k : Fin 4) (b : St.F) :
    (rowPoly ψ φ k).eval b = fullP ψ φ k 0 b := by
  simp only [rowPoly, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, zPoly_eval, fullP, poly2,
    Locks.shift, Zc]
  congr 1
  simp only [Fin.val_eq_zero, pow_zero, mul_one]
  ring

theorem rowPoly_deg (hV : St.Valid) (ψ : Known St) (φ : Free St) (k : Fin 4) :
    rowPoly ψ φ k ∈ degreeLE St.F (St.f : WithBot ℕ) := by
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun τ _ => ?_) ?_
  · rw [mem_degreeLE]
    refine (degree_C_mul_X_pow_le _ _).trans ?_
    exact_mod_cast Nat.lt_succ_iff.1 τ.2
  · rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (mem_degreeLE.2 ?_)
    rw [degree_eq_natDegree zPoly_monic.ne_zero, zPoly_natDegree hV]

/-- The first lock at `a = 0`, as a polynomial in its second variable. -/
def keyQ (ψ : Known St) (φ : Free St) (α : Fin 2 → St.F) : St.F[X] :=
  rowPoly ψ φ 0 + C (α 0) * rowPoly ψ φ 1 + C (α 1) * rowPoly ψ φ 2

theorem keyQ_eval (ψ : Known St) (φ : Free St) (α : Fin 2 → St.F) (b : St.F) :
    (keyQ ψ φ α).eval b = firstLock (fullP ψ φ) α 0 b := by
  simp [keyQ, rowPoly_eval, firstLock]

theorem keyQ_deg (hV : St.Valid) (ψ : Known St) (φ : Free St) (α : Fin 2 → St.F) :
    keyQ ψ φ α ∈ degreeLE St.F (St.f : WithBot ℕ) := by
  have h := fun k => rowPoly_deg hV ψ φ k
  refine Submodule.add_mem _ (Submodule.add_mem _ (h 0) ?_) ?_
  · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (h 1)
  · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (h 2)

/-- **The key's polynomial evaluates to the first lock at 0.** -/
theorem keyPoly_eval (hV : St.Valid) (ψ : Known St) (φ : Free St) (α : Fin 2 → St.F) (y : St.F) :
    Locks.evalRow (keyPoly (firstLock (fullP ψ φ) α)) y = firstLock (fullP ψ φ) α 0 y := by
  have hle : St.f + 1 ≤ St.N := by have := hV.1; omega
  set v : Fin (St.f + 1) → St.F := fun j => St.x (Fin.castLE hle j) with hv
  have hinj : Set.InjOn v (univ : Finset (Fin (St.f + 1))) := fun a _ b _ h =>
    Fin.castLE_injective hle (hV.2.2.1 h)
  have hdeg0 := mem_degreeLE.1 (keyQ_deg hV ψ φ α)
  have hdeg : (keyQ ψ φ α).degree < (#(univ : Finset (Fin (St.f + 1))) : WithBot ℕ) := by
    refine lt_of_le_of_lt hdeg0 ?_
    simp only [card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self _
  have hk : keyPoly (firstLock (fullP ψ φ) α) = fun τ : Fin (St.f + 1) => (keyQ ψ φ α).coeff τ := by
    funext τ
    simp only [keyPoly, dif_pos hle]
    have e : (fun j => firstLock (fullP ψ φ) α 0 (St.x (Fin.castLE hle j))) = fun j => (keyQ ψ φ α).eval (v j) := by
      funext j; rw [keyQ_eval]
    rw [e, ← Lagrange.eq_interpolate hinj hdeg]
  rw [hk, ← keyQ_eval]
  have hnat : (keyQ ψ φ α).natDegree < St.f + 1 := by
    rcases eq_or_ne (keyQ ψ φ α) 0 with h0 | h0
    · rw [h0]; simp
    · have := (degree_eq_natDegree h0) ▸ hdeg0
      exact Nat.lt_succ_of_le (by exact_mod_cast this)
  rw [eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range (fun i => (keyQ ψ φ α).coeff i * y ^ i)]
  rfl
end Freshet.Views
