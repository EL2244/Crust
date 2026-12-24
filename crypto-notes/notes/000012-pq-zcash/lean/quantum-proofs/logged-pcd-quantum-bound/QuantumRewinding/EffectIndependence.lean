import QuantumRewinding.FillProcedure
/-! Dephase and Test depend only on the effect, not on its realisation. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} {ι' : E →ₗ[ℂ] G} {Y' : G →ₗ[ℂ] G}
/-- (a, b) ↦ (1 − Y)ιa + Yιb. -/
def two (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) : E × E →ₗ[ℂ] F := ((1 - Y) ∘ₗ ι).coprod (Y ∘ₗ ι)
theorem two_ap (x : E × E) : two ι Y x = ι x.1 - Y (ι x.1) + Y (ι x.2) := by simp [two]
variable (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {X : E →ₗ[ℂ] E} (e : ι† ∘ₗ Y ∘ₗ ι = X)
include hY in
theorem two_Y (x : E × E) : Y (two ι Y x) = two ι Y (0, x.2) ∧ (1 - Y) (two ι Y x) = two ι Y (x.1, 0) := by
  simp [two_ap, hY.ap]
include hι e in
theorem two_adj (x : E × E) : ι† (two ι Y x) = x.1 - X x.1 + X x.2 := by
  simp only [two_ap, map_add, map_sub, ← e, comp_apply, show ι† (ι x.1) = x.1 from LinearMap.congr_fun hι x.1]
include hι e in
theorem two_out (x : E × E) : (1 - ι ∘ₗ ι†) (two ι Y x) = two ι Y (x - (x.1 - X x.1 + X x.2, x.1 - X x.1 + X x.2)) := by
  rw [map_sub (two ι Y), LinearMap.sub_apply, comp_apply, two_adj hι e, two_ap (x.1 - X x.1 + X x.2, _), sub_add_cancel]; rfl
/-- Rot in these coordinates. -/
def rot2 (X : E →ₗ[ℂ] E) (x : E × E) : E × E :=
  (2 : ℂ) • (x.1 - X x.1 - X x.2, x.1 - X x.1 - X x.2) - (x.1, -x.2)
include hι hY e in
theorem two_rot (j : ℕ) (x : E × E) : (Rot ι Y ^ j) (two ι Y x) = two ι Y ((rot2 X)^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have a : (1 - 2 * Y) (two ι Y x) = two ι Y (x.1, -x.2) := by
      simp only [two_mul, LinearMap.sub_apply, LinearMap.add_apply, two_ap, map_add, map_sub, map_neg, hY.ap,
        Module.End.one_apply]; abel
    rw [pow_succ, Module.End.mul_apply, Function.iterate_succ_apply, ← ih, Rot, Module.End.mul_apply, a, rot2]
    congr 1
    rw [map_sub (two ι Y), map_smul, two_mul, LinearMap.sub_apply, LinearMap.add_apply, comp_apply, two_adj hι e,
      two_ap (x.1 - X x.1 - X x.2, _), sub_add_cancel, two_smul]
    simp [sub_eq_add_neg]
variable (hι' : ι'† ∘ₗ ι' = 1) (hY' : Proj Y') (e' : ι'† ∘ₗ Y' ∘ₗ ι' = X)
include hι hY e hι' hY' e'
theorem ret_indep (f : Unit → E → ℝ) (C : ℕ) : ∀ x, (ret ι Y C).ex f (two ι Y x) = (ret ι' Y' C).ex f (two ι' Y' x) := by
  induction C with
  | zero => intro x; simp [ret]
  | succ C ih =>
    intro x
    simp only [ret, Prog.ex_bind, Prog.ex_meas, Prog.ex_add, Prog.ex_one, Fintype.sum_bool, if_true, Bool.false_eq_true,
      if_false, two_Y hY, two_Y hY', two_adj hι e, two_adj hι' e', two_out hι e, two_out hι' e', ih]
theorem dephase_indep (n C : ℕ) (f : ℝ → E → ℝ) (x : E) : (dephase ι Y n C).ex f x = (dephase ι' Y' n C).ex f x := by
  simp only [dephase, Prog.ex_bind, Prog.ex_meas, winK, comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    show ι x = two ι Y (x, x) by simp [two_ap], show ι' x = two ι' Y' (x, x) by simp [two_ap], two_rot hι hY e,
    two_rot hι' hY' e', ← map_smul, ← map_sum, ret_indep hι hY e hι' hY' e']
theorem test_indep (μ : ℝ) (n : ℕ) : test ι Y μ n = test ι' Y' μ n := by
  have k : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {ι : E →ₗ[ℂ] F}
      {Y : F →ₗ[ℂ] F}, ι† ∘ₗ ι = 1 → Proj Y → ι† ∘ₗ Y ∘ₗ ι = X → ∀ x : E × E,
      ‖two ι Y x‖ ^ 2 = ev X x.2 + (‖x.1‖ ^ 2 - ev X x.1) := fun {F} _ _ _ {ι Y} a b c x => by
    have := b.pyth (ι x.1)
    rw [show two ι Y x = Y (ι x.2) + (1 - Y) (ι x.1) from add_comm _ _, b.split, ← c, ev_conj, ev_conj, b.ev_eq, b.ev_eq,
      ← ev_one x.1, ← a, ev_gram']
    linarith
  refine eq_of_ev test_pos.sym test_pos.sym fun x => ?_
  simp only [ev_test, testK, LinearMap.smul_apply, LinearMap.sum_apply, show ι x = two ι Y (x, x) by simp [two_ap],
    show ι' x = two ι' Y' (x, x) by simp [two_ap], two_rot hι hY e, two_rot hι' hY' e', ← map_smul, ← map_sum,
    k hι hY e, k hι' hY' e']
end

end QuantumRewinding
