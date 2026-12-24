import GyreHelped.Engine.Statement.Bare
import GyreHelped.Proof.Layer.Shamir
import GyreHelped.Proof.Layer.KStep
/-! # The fixed shares of the key

The polynomial `Z` of the bare layer has degree at most `|P|`, is one at zero and is zero at the points of `P`. So over any
set of more than `|P|` holders its values sum to one with the Lagrange weights, and the fixed shares `Z(j') s₁` and
`Z(j') σᵢ` sum to `s₁` and `σᵢ`. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common Polynomial
open GyreHelped.Layer (LockField sigma point weight point_ne_zero sum_weight_eval KeysFit)
open scoped BigOperators
variable {N : ℕ}

/-- The polynomial `Z = ∏_{p ∈ P} (p' - X)/p'`. -/
def Zpoly (P : Finset (Fin N)) : Fq[X] := ∏ p ∈ P, (C (point p) - X) * C (point p)⁻¹

/-- `vanishing` is the value of `Zpoly`. -/
theorem vanishing_eval (P : Finset (Fin N)) (y : Fq) : vanishing P y = (Zpoly P).eval y := by
  simp only [vanishing, Zpoly, eval_prod, eval_mul, eval_sub, eval_C, eval_X]

/-- `Zpoly P` has degree at most `|P|`. -/
theorem natDegree_Zpoly (P : Finset (Fin N)) : (Zpoly P).natDegree ≤ #P := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [card_eq_sum_ones]
  refine sum_le_sum fun p _ => (natDegree_mul_C_le _ _).trans ?_
  exact (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)

/-- `Z` is one at zero. -/
theorem vanishing_zero (hN : N < q) (P : Finset (Fin N)) : vanishing P 0 = 1 :=
  prod_eq_one fun p _ => by rw [sub_zero, mul_inv_cancel₀ (point_ne_zero hN p)]

/-- `Z` is zero at the points of `P`. -/
theorem vanishing_mem {P : Finset (Fin N)} {c : Fin N} (hc : c ∈ P) : vanishing P (point c) = 0 :=
  prod_eq_zero hc (by rw [sub_self, zero_mul])

/-- Over more than `|P|` holders, the values of `Z` sum to one with the Lagrange weights. -/
theorem sum_weight_vanishing (hN : N < q) {P S : Finset (Fin N)} (hS : #P < #S) :
    ∑ j ∈ S, weight S j * vanishing P (point j) = 1 := by
  simp only [vanishing_eval]
  rw [sum_weight_eval hN S ((natDegree_Zpoly P).trans_lt hS), ← vanishing_eval, vanishing_zero hN]

/-- The fixed shares of a value sum to it with the Lagrange weights, over more than `|P|` holders. -/
theorem sum_weight_vanishing_smul (hN : N < q) {P S : Finset (Fin N)} (hS : #P < #S) {M : Type} [AddCommGroup M]
    [Module Fq M] (v : M) : ∑ j ∈ S, weight S j • vanishing P (point j) • v = v := by
  simp only [smul_smul]
  rw [← Finset.sum_smul, sum_weight_vanishing hN hS, one_smul]

/-- **The fixed shares of the key meet the Lagrange condition** on `s₁` and on each `σᵢ`, over every set of `T` holders. -/
theorem keysFit_keyOf (L : LockField) (T : ℕ) (a : Rho × Mat) (s : Pair) (K : Fin N → Fin L.ℓ → L.F)
    {P : Finset (Fin N)} (hN : N < q) (hP : #P < T) : KeysFit L T a s K (keyOf L a.2 s P K) :=
  ⟨fun _ hS => sum_weight_vanishing_smul hN (hS ▸ hP) (modq s.1),
    fun _ hS i k => sum_weight_vanishing_smul hN (hS ▸ hP) (sigma L a.2 s (K i) k)⟩

/-- A holder of `P`, and so every corrupt holder, holds zero. -/
theorem keyOf_mem (L : LockField) (A : Mat) (s : Pair) (K : Fin N → Fin L.ℓ → L.F) {P : Finset (Fin N)} {c : Fin N}
    (hc : c ∈ P) : keyOf L A s P K c = 0 := by
  simp only [keyOf, vanishing_mem hc, zero_smul]
  rfl
end GyreHelped.Engine.Bare
