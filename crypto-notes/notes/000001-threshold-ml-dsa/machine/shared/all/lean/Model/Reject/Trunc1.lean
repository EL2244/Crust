import Model.Reject.Model
import Model.Reject.Mehler
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

noncomputable def ck : ℝ := G 1 * G (1 / 183) / (G bb * G bb)
noncomputable def kk (x x' : ℝ) : ℝ := ck * exp (-((x * x + x' * x') / (2 * bb)) + (x + x') * (x + x') / (2 * bb * (2 - bb)))

namespace TruncAux
theorem bb_pos : 0 < bb := by unfold bb; grind
theorem symSum_mul_left (K : Nat) (c : ℝ) (f : Int → ℝ) : symSum K (fun a => c * f a) = c * symSum K f :=
  sumTo_mul_left _ c _
theorem rho_ker (y x : ℝ) : rho 1 y * exp (-((y - x) * (y - x) / (2 * bb)) + y * y / 2) = rho bb (y - x) := by
  unfold rho; rw [← exp_add]; congr 1; unfold bb; grind
theorem rho_ker2 (y x x' : ℝ) : rho bb (y - x) * exp (-((y - x') * (y - x') / (2 * bb)) + y * y / 2)
    = exp (-((x * x + x' * x') / (2 * bb)) + (x + x') * (x + x') / (2 * bb * (2 - bb))) * rho (1 / 183) (y - (x + x') * (92 / 183)) := by
  unfold rho; rw [← exp_add, ← exp_add]; congr 1; unfold bb; grind
theorem th_bb_pos {h : ℝ} (hh : 0 < h) : 0 < th (bb / (h * h)) 0 :=
  th_pos (by rw [Field.div_eq_mul_inv]; exact mul_pos' bb_pos (Noise.inv_pos' (mul_pos' hh hh))) 0
theorem E1_ker {h : ℝ} (hh : 0 < h) (K : Nat) (x : ℝ) (f : Int → ℝ) :
    E1 h K (fun a => ker h K (h * (a : ℝ)) x * f a)
      = h * symSum K (fun a => rho bb (h * (a : ℝ) - x) * f a) * (h * th (bb / (h * h)) 0)⁻¹ := by
  have e : (fun a : Int => rho 1 (h * (a : ℝ)) * (ker h K (h * (a : ℝ)) x * f a))
      = fun a : Int => cK h K * (rho bb (h * (a : ℝ) - x) * f a) := by
    funext a; rw [← rho_ker, ker]; grind
  have z := Zg_pos h K
  have t := th_bb_pos hh
  rw [E1, e, symSum_mul_left, cK]
  generalize symSum K _ = S
  generalize th (bb / (h * h)) 0 = T at *
  generalize Zg h K = Z at *
  have : T ≠ 0 := by grind
  have : Z ≠ 0 := by grind
  have : h ≠ 0 := by grind
  grind
end TruncAux
open TruncAux

theorem ck_pos : 0 < ck := by
  have a := G_pos (t := 1) (by grind)
  have b := G_pos (t := 1 / 183) (by grind)
  have c := G_pos bb_pos
  rw [ck, Field.div_eq_mul_inv]
  exact mul_pos' (mul_pos' a b) (Noise.inv_pos' (mul_pos' c c))
theorem ck_sq : ck * ck * (1 - r2 * r2) = 1 := by
  have a := G_sq (t := 1) (by grind)
  have b := G_sq (t := 1 / 183) (by grind)
  have c := G_sq bb_pos
  have k := kappa_pos
  rw [ck, c]
  have e : G 1 * G (1 / 183) / (kappa * bb) * (G 1 * G (1 / 183) / (kappa * bb))
      = (G 1 * G 1) * (G (1 / 183) * G (1 / 183)) / (kappa * bb * (kappa * bb)) := by
    have : kappa ≠ 0 := by grind
    unfold bb; grind
  rw [e, a, b]
  have : kappa ≠ 0 := by grind
  unfold bb r2; grind

variable (g : GSeq)
theorem TruncAux.lim_inv_th : IsLim (fun N => (g.h N * th (bb / (g.h N * g.h N)) 0)⁻¹) (G bb)⁻¹ :=
  lim_inv (g.lim_th bb_pos) (by have := G_pos bb_pos; grind)
theorem lim_cK : IsLim (fun N => cK (g.h N) (g.K N)) (G 1 / G bb) := by
  rw [Field.div_eq_mul_inv]
  refine lim_congr (Exp.IsLim.mul g.lim_Zg (lim_inv_th g)) (ev_of_forall (fun N => ?_))
  have t := th_bb_pos (g.pos N)
  have p := g.pos N
  show _ = cK _ _
  rw [cK]
  generalize th (bb / (g.h N * g.h N)) 0 = T at *
  generalize Zg (g.h N) (g.K N) = Z
  generalize g.h N = h at *
  have : T ≠ 0 := by grind
  have : h ≠ 0 := by grind
  grind
theorem lim_ker {f : ℝ → ℝ} {x L : ℝ} (h : IsLim (g.S bb x f) L) :
    IsLim (fun N => E1 (g.h N) (g.K N) (fun a => ker (g.h N) (g.K N) (g.h N * (a : ℝ)) x * f (g.h N * (a : ℝ)))) L := by
  have p := G_pos bb_pos
  have a := Exp.IsLim.mul h (Sm.IsLim.smul (G bb) (lim_inv_th g))
  rw [Field.mul_inv_cancel (by grind), Semiring.mul_one] at a
  refine lim_congr a (ev_of_forall (fun N => ?_))
  show _ = E1 _ _ _
  rw [E1_ker (g.pos N), GSeq.S]
  generalize symSum (g.K N) _ = S
  generalize (g.h N * th (bb / (g.h N * g.h N)) 0)⁻¹ = T
  generalize G bb = B at *
  have : B ≠ 0 := by grind
  grind
theorem lim_ker_He (x : ℝ) (d : Nat) : IsLim (fun N => E1 (g.h N) (g.K N)
    (fun a => ker (g.h N) (g.K N) (g.h N * (a : ℝ)) x * He 1 d (g.h N * (a : ℝ)))) (He r2 d x) := by
  have a := g.lim_He bb_pos x 1 d
  rw [show (1 : ℝ) - bb = r2 by unfold bb r2; grind] at a
  exact lim_ker g a
theorem lim_ker_ker (x x' : ℝ) : IsLim (fun N => E1 (g.h N) (g.K N)
    (fun a => ker (g.h N) (g.K N) (g.h N * (a : ℝ)) x * ker (g.h N) (g.K N) (g.h N * (a : ℝ)) x')) (kk x x') := by
  have p := G_pos bb_pos
  have p' := G_pos (t := 1 / 183) (by grind)
  generalize hQ : exp (-((x * x + x' * x') / (2 * bb)) + (x + x') * (x + x') / (2 * bb * (2 - bb))) = Q
  have a := Exp.IsLim.mul (Exp.IsLim.mul (lim_cK g) (lim_inv_th g))
    (Sm.IsLim.smul (Q * G (1 / 183)) (g.lim_mass (v := 1 / 183) (by grind) ((x + x') * (92 / 183))))
  have e : G 1 / G bb * (G bb)⁻¹ * (Q * G (1 / 183) * 1) = kk x x' := by
    rw [kk, hQ, ck]
    generalize G bb = B at *
    have : B ≠ 0 := by grind
    grind
  rw [e] at a
  refine lim_congr a (ev_of_forall (fun N => ?_))
  show _ = E1 _ _ _
  have e2 : (fun a : Int => rho bb (g.h N * (a : ℝ) - x) * ker (g.h N) (g.K N) (g.h N * (a : ℝ)) x')
      = fun a : Int => cK (g.h N) (g.K N) * Q * (rho (1 / 183) (g.h N * (a : ℝ) - (x + x') * (92 / 183)) * 1) := by
    funext a
    have r := rho_ker2 (g.h N * (a : ℝ)) x x'
    rw [hQ] at r
    rw [ker, Semiring.mul_one, Semiring.mul_assoc _ Q, ← r]; grind
  rw [E1_ker (g.pos N), e2, symSum_mul_left, GSeq.S]
  generalize symSum (g.K N) _ = S
  generalize (g.h N * th (bb / (g.h N * g.h N)) 0)⁻¹ = T
  generalize G (1 / 183) = B at *
  have : B ≠ 0 := by grind
  grind
theorem lim_ker_poly (n m : Nat) (φ : List Nat → ℝ) (x : Nat → ℝ) :
    IsLim (fun N => g.E n N (fun y => prodTo n (fun i => ker (g.h N) (g.K N) (y i) (x i)) * poly 1 n m φ y))
      (poly r2 n m φ x) := by
  have a := lim_sumVec n m (x := fun N w => φ w * prodTo n (fun i => E1 (g.h N) (g.K N)
      (fun a => ker (g.h N) (g.K N) (g.h N * (a : ℝ)) (x i) * He 1 (w.count i) (g.h N * (a : ℝ)))))
    (y := fun w => φ w * W r2 n w x)
    (fun w _ _ => Sm.IsLim.smul (φ w) (lim_prodTo n (fun i _ => lim_ker_He g (x i) (w.count i))))
  refine lim_congr a (ev_of_forall (fun N => ?_))
  have L := (g.mean_E n N).toLinExp
  have e : (fun y : Nat → ℝ => prodTo n (fun i => ker (g.h N) (g.K N) (y i) (x i)) * poly 1 n m φ y)
      = fun y => sumVec n m (fun w => φ w * prodTo n (fun i => ker (g.h N) (g.K N) (y i) (x i) * He 1 (w.count i) (y i))) := by
    funext y
    rw [poly, ← sumVec_mul_left]
    exact sumVec_congr (fun w _ _ => by rw [prodTo_mul, W]; grind)
  show _ = g.E n N _
  rw [e, lin_sumVec L]
  refine sumVec_congr (fun w _ _ => ?_)
  rw [L.smul, g.E_prod n N (fun i y => ker (g.h N) (g.K N) y (x i) * He 1 (w.count i) y)]

end Rej
