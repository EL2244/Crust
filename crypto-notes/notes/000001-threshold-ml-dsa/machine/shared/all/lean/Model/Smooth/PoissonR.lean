import Model.Smooth.Kernel
import Model.Smooth.Convert
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo exp th G eps

theorem TN.part_eq (n : Nat) : Gauss.part exp n = TN.pt Gauss.s2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have r : Gauss.rho exp (n + 1) = rho Gauss.s2 ((n + 1 : Nat) : ℝ) := by
      unfold Gauss.rho rho Gauss.s2
      rw [cast_mul, cast_mul, cast_ofNat 25, cast_ofNat 8712, cast_ofNat 17424, cast_ofNat 100]
      congr 1; grind
    rw [Gauss.part_succ, TN.pt_succ, ih, r]

theorem poisson_real : Gauss.Poisson exp G eps where
  Gpos _ ht := G_pos ht
  Gmul _ _ _ _ ha hb hc hd h := G_mul ha hb hc hd h
  eps_nonneg _ ht := eps_nonneg ht
  eps_anti _ _ hs h := eps_anti hs h
  upper _ c N ht := Std.le_trans ((th_hasSum ht c).ub.symSum_le N) (th_le ht c)
  norm := by
    have h : (0 : ℝ) < Gauss.s2 := Gauss.s2_pos
    rw [← th_zero h]
    exact ⟨fun n => by rw [TN.part_eq]; exact TN.pt_le_th h n,
      fun U hU => TN.th_le_of_pt h (fun n => by rw [← TN.part_eq]; exact hU n)⟩
  eps_le t h1 h2 := by
    have a := eps_le_two_exp h1 h2
    have b := Noise.mul_nonneg' (eps_nonneg (t := t) (by grind))
      (Std.le_of_lt (exp_pos (-(((197392088 : Nat) : ℝ) / ((10000000 : Nat) : ℝ) * t))))
    generalize exp (-(((197392088 : Nat) : ℝ) / ((10000000 : Nat) : ℝ) * t)) = e at *
    grind

theorem D_eq_DG {t : ℝ} (ht : 0 < t) (k : Int) : Gauss.D exp G eps t k = DG t 0 k := by
  unfold Gauss.D DG
  rw [th_zero ht, Field.div_eq_mul_inv, show (k : ℝ) - 0 = (k : ℝ) by grind]
  rfl

end Sm
