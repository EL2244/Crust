import Model.Lighter.AsHid1
/-! Limits of the symmetric kernels. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
open HidAux (lim_fun lim_plain_exp)

theorem E1p_block (p : Part) (L : Rat) (N : Nat) {a : Nat} (ha : a < 32) (f : Nat → ℝ → ℝ) :
    E1p p L N (fun y => prodTo p.d fun t => f t (y (p.d * a + t)))
      = prodTo p.d fun t => E1 ((p.gr L).h N) ((p.gr L).K N) fun k => f t ((p.gr L).h N * (k : ℝ)) := by
  have := one_block (mean_E1 ((p.gr L).h N) ((p.gr L).K N)) p.d ha (fun t k => f t ((p.gr L).h N * (k : ℝ)))
  unfold E1p GSeq.E Rej.EA
  exact this

theorem cosh_exp (u y k : ℝ) : cosh (u * y) * exp k = 1 / 2 * (exp (u * y + k) + exp (-u * y + k)) := by
  rw [exp_add, exp_add, show -u * y = -(u * y) by grind]; unfold cosh; grind
theorem cosh_sq_exp (u y k : ℝ) : cosh (u * y) * exp k * (cosh (u * y) * exp k)
    = 1 / 4 * (exp (2 * u * y + 2 * k) + exp (-(2 * u) * y + 2 * k)) + 1 / 2 * exp (2 * k) := by
  have a := exp_mul_exp_neg (u * y)
  rw [show 2 * u * y + 2 * k = (u * y + u * y) + (k + k) by grind, show -(2 * u) * y + 2 * k = (-(u * y) + -(u * y)) + (k + k) by grind,
    show 2 * k = k + k by grind]
  simp only [exp_add]; unfold cosh
  generalize exp (u * y) = A at *
  generalize exp (-(u * y)) = A' at *
  generalize exp k = K at *
  have : (A + A') / 2 * K * ((A + A') / 2 * K) = 1 / 4 * (A * A * (K * K) + A' * A' * (K * K)) + 1 / 2 * (A * A') * (K * K) := by grind
  rw [this, a]; grind

theorem lim_c1 (g : GSeq) (u : ℝ) :
    IsLim (fun N => E1 (g.h N) (g.K N) fun k => cosh (u * (g.h N * (k : ℝ))) * exp (-(u * u / 2))) 1 := by
  refine lim_fun (IsLim.smul (1 / 2) (IsLim.add (lim_plain_exp g u (-(u * u / 2))) (lim_plain_exp g (-u) (-(u * u / 2))))) (fun N => ?_) ?_
  · rw [← (mean_E1 _ _).add, ← (mean_E1 _ _).smul]; congr 1; funext k; rw [cosh_exp]
  · rw [show u * u / 2 + -(u * u / 2) = 0 by grind, show -u * -u / 2 + -(u * u / 2) = 0 by grind, exp_zero]; grind
theorem lim_c2 (g : GSeq) (u : ℝ) : IsLim (fun N => E1 (g.h N) (g.K N) fun k =>
    cosh (u * (g.h N * (k : ℝ))) * exp (-(u * u / 2)) * (cosh (u * (g.h N * (k : ℝ))) * exp (-(u * u / 2)))) (cosh (u * u)) := by
  refine lim_fun (IsLim.add (IsLim.smul (1 / 4) (IsLim.add (lim_plain_exp g (2 * u) (2 * -(u * u / 2)))
    (lim_plain_exp g (-(2 * u)) (2 * -(u * u / 2))))) (IsLim.const (1 / 2 * exp (2 * -(u * u / 2))))) (fun N => ?_) ?_
  · rw [← (mean_E1 (g.h N) (g.K N)).const (1 / 2 * exp (2 * -(u * u / 2))), ← (mean_E1 _ _).add, ← (mean_E1 _ _).smul, ← (mean_E1 _ _).add]
    congr 1; funext k; rw [cosh_sq_exp]
  · rw [show 2 * u * (2 * u) / 2 + 2 * -(u * u / 2) = u * u by grind, show -(2 * u) * -(2 * u) / 2 + 2 * -(u * u / 2) = u * u by grind,
      show 2 * -(u * u / 2) = -(u * u) by grind]
    unfold cosh; grind
theorem lim_c3 {p : Part} {L : Rat} (h : p.Ok L) (g : GSeq) (x u : ℝ) : IsLim (fun N => E1 (g.h N) (g.K N) fun k =>
    p.ker (g.h N) (g.K N) (g.h N * (k : ℝ)) x * (cosh (u * (g.h N * (k : ℝ))) * exp (-(u * u / 2))))
    (cosh (u * x) * exp (-(p.r2 * (u * u) / 2))) := by
  refine lim_fun (IsLim.smul (1 / 2) (IsLim.add (Part.lim_ker_exp h g x u (-(u * u / 2))) (Part.lim_ker_exp h g x (-u) (-(u * u / 2)))))
    (fun N => ?_) ?_
  · rw [← (mean_E1 _ _).add, ← (mean_E1 _ _).smul]; congr 1; funext k; rw [cosh_exp]; grind
  · rw [cosh_exp]; unfold Part.bb
    congr 2 <;> congr 1 <;> grind

theorem lim_Kc1 (p : Part) (L : Rat) {a : Nat} (ha : a < 32) (u : Nat → ℝ) : IsLim (fun N => E1p p L N (Kc1 p a u)) 1 := by
  refine lim_fun (lim_prodTo p.d (fun t _ => lim_c1 (p.gr L) (u (p.d * a + t)))) (fun N => ?_) (prodTo_one _)
  exact (E1p_block p L N ha (fun t y => cosh (u (p.d * a + t) * y) * exp (-(u (p.d * a + t) * u (p.d * a + t) / 2)))).symm
theorem lim_Kc1_sq (p : Part) (L : Rat) {a : Nat} (ha : a < 32) (u : Nat → ℝ) :
    IsLim (fun N => E1p p L N fun y => Kc1 p a u y * Kc1 p a u y) (p.chb a u u) := by
  refine lim_fun (lim_prodTo p.d (fun t _ => lim_c2 (p.gr L) (u (p.d * a + t)))) (fun N => ?_) rfl
  rw [← E1p_block p L N ha (fun t y => cosh (u (p.d * a + t) * y) * exp (-(u (p.d * a + t) * u (p.d * a + t) / 2))
    * (cosh (u (p.d * a + t) * y) * exp (-(u (p.d * a + t) * u (p.d * a + t) / 2))))]
  congr 1; funext y
  unfold Kc1; rw [← prodTo_mul]
/-- The symmetric form of an exponential in the nonce. -/
noncomputable def Xc1 (p : Part) (a : Nat) (u x : Nat → ℝ) : ℝ :=
  prodTo p.d fun t => cosh (u (p.d * a + t) * x (p.d * a + t)) * exp (-(p.r2 * (u (p.d * a + t) * u (p.d * a + t)) / 2))
theorem lim_KbKc {p : Part} {L : Rat} (h : p.Ok L) {a : Nat} (ha : a < 32) (u x : Nat → ℝ) :
    IsLim (fun N => E1p p L N fun y => p.Kb L N a y x * Kc1 p a u y) (Xc1 p a u x) := by
  refine lim_fun (lim_prodTo p.d (fun t _ => lim_c3 h (p.gr L) (x (p.d * a + t)) (u (p.d * a + t)))) (fun N => ?_) rfl
  rw [← E1p_block p L N ha (fun t y => p.ker ((p.gr L).h N) ((p.gr L).K N) y (x (p.d * a + t))
    * (cosh (u (p.d * a + t) * y) * exp (-(u (p.d * a + t) * u (p.d * a + t) / 2))))]
  congr 1; funext y
  unfold Kc1 Part.Kb; rw [← prodTo_mul]

theorem lim_Kc (R : Row) {a : Nat} (ha : a < 32) (u : XR) : IsLim (fun N => EE R N (Kc R a u)) 1 :=
  lim_fun ((lim_Kc1 R.p1 R.L ha u.1).mul (lim_Kc1 R.p2 R.L ha u.2)) (fun N => (EE_two R N (Kc1 R.p1 a u.1) (Kc1 R.p2 a u.2)).symm)
    (Semiring.mul_one 1)
theorem lim_Kc_sq (R : Row) {a : Nat} (ha : a < 32) (u : XR) :
    IsLim (fun N => EE R N fun y => Kc R a u y * Kc R a u y) (R.chb a u u) := by
  refine lim_fun ((lim_Kc1_sq R.p1 R.L ha u.1).mul (lim_Kc1_sq R.p2 R.L ha u.2)) (fun N => ?_) rfl
  rw [← EE_two R N (fun y => Kc1 R.p1 a u.1 y * Kc1 R.p1 a u.1 y) (fun y => Kc1 R.p2 a u.2 y * Kc1 R.p2 a u.2 y)]
  congr 1; funext y; unfold Kc; grind
noncomputable def Xc (R : Row) (a : Nat) (u : XR) (x : XI) : ℝ := Xc1 R.p1 a u.1 (R.xh x).1 * Xc1 R.p2 a u.2 (R.xh x).2
theorem lim_hid {R : Row} (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) {a : Nat} (ha : a < 32) (T : Nat) (α : Nat → ℝ) (B : Nat → XR) (x : XI) :
    IsLim (fun N => EE R N fun y => R.Kb N a y (R.xh x) * sumTo T fun t => α t * Kc R a (B t) y) (sumTo T fun t => α t * Xc R a (B t) x) := by
  refine lim_fun (lim_sumTo T (fun t _ => IsLim.smul (α t)
    ((lim_KbKc h1 ha (B t).1 (R.xh x).1).mul (lim_KbKc h2 ha (B t).2 (R.xh x).2)))) (fun N => ?_) rfl
  have M := mean_EE R N
  simp only [← sumTo_mul_left]
  rw [lin_sumTo M.toLinExp]
  apply sumTo_congr; intro t _
  rw [← EE_two R N (fun y => R.p1.Kb R.L N a y (R.xh x).1 * Kc1 R.p1 a (B t).1 y) (fun y => R.p2.Kb R.L N a y (R.xh x).2 * Kc1 R.p2 a (B t).2 y),
    ← M.smul]
  congr 1; funext y; unfold Kc Row.Kb; grind
end Lighter.As
