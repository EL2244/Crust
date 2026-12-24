import RimeCapped.Levers.Proof.End.Extract
import RimeCapped.Proof.End.Top
/-! # The last step: from Game 9 with a uniform image to SelfTargetMSIS -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row}

/-- The image is uniform, or the target is. -/
theorem run_swap (early : Bool) (S : Source ρ) (a : Rho × Mat) (E : Sim.State ρ → Bytes → Bytes → Prop) (B : Core.Player ρ) (T) :
    (mean (unif (Vec 6 Fq)) fun t => law (Box.run early S a.2 (Sim.ends a (fun _ => t) E B)) T True) =
      mean (unif (Vec 6 Fq)) fun t => law (Box.run early S a.2 (Sim.ends a (t - ·) E B)) T True := by
  have e (F : Vec 6 Fq → Box.Player ρ Prop) : (mean (unif (Vec 6 Fq)) fun t => law (Box.run early S a.2 (F t)) T True) =
      law (Box.run early S a.2 (sample (unif (Vec 6 Fq)) >>= F)) T True := (law_sample_seq _ _ _).symm
  rw [e, e, law_eq_lazy, law_eq_lazy]
  exact congrArg (· True) ((((Sim.ends_swap a E B).serve _ _).map _).lazy_eq _ _)
/-- The chance of the solver, as a mean over its draws. -/
theorem target_eq (D : Draws ρ) (B : Core.Caller ρ) : World.rom.stmsis65 (toTarget D B) =
    (mean (unif (Rho × Mat)) fun a => mean ρ.piece fun x => mean D.samples fun s => mean (unif (Vec 6 Fq)) fun t =>
      law (Box.run true (knows ρ x) a.2 (Sim.solver a t (B (a, s))) >>= solved a.2 t) (fun _ => none) True).toReal := by
  have : World.rom.stmsis65 (toTarget D B) = Pr (sample (unif (Rho × Mat)) >>= fun a => sample (unif (Vec 6 Fq)) >>= fun t =>
      sample ρ.piece >>= fun x => sample D.samples >>= fun s =>
        Box.run true (knows ρ x) a.2 (Sim.solver a t (B (a, s))) >>= solved a.2 t) := World.rom_pr _
  rw [this, Pr]
  simp only [law_sample_seq]
  refine congrArg ENNReal.toReal (mean_congr _ fun a _ => ?_)
  rw [mean_comm]
  exact mean_congr _ fun x _ => mean_comm _ _ _

/-- The number under the fraction in the flip is positive. -/
theorem Fit.flip_pos {κ : Choice} (F : Fit ρ κ) : 0 < if ρ.k < ρ.g then min (ρ.M - 1) (ρ.k * (ρ.M - 1) - 1) else ρ.M - 1 := by
  have := sub_pos.2 F.orders.1
  split_ifs with c
  exacts [lt_min this (sub_pos.2 (F.pick.2.2.2.1 c)), this]
theorem endStep_of (hF : Flips) (hS : Slots) : EndStep := by
  intro ρ κ hfit D w B
  have f0 : 0 ≤ flip ρ w := by
    cases w
    · exact zero_le_one
    · exact add_nonneg zero_le_one (div_nonneg zero_le_one hfit.flip_pos.le)
  have b0 : 0 ≤ boxFactor ρ κ := (Real.exp_pos _).le
  have s0 : 0 ≤ stopTerm ρ := by unfold stopTerm; positivity
  set G := fun (a : Rho × Mat) (x : Pair) (s : ρ.Samples) (t : Vec 6 Fq) =>
    law (Box.run true (knows ρ x) a.2 (Sim.solver a t (B (a, s))) >>= solved a.2 t) (fun _ => none) True with hG
  have one (a : Rho × Mat) (x : Pair) (s : ρ.Samples) :
      (mean (unif (Vec 6 Fq)) fun t => ind (Good ρ κ a.2) * law (ideal w a x t (B (a, s))) (fun _ => none) True) ≤
        .ofReal (flip ρ w) * (.ofReal (boxFactor ρ κ) * (mean (unif (Vec 6 Fq)) (G a x s) + .ofReal (stopTerm ρ))) := by
    by_cases hA : Good ρ κ a.2
    · simp only [ind_pos hA, one_mul, ideal, Sim.wins_eq]
      rw [run_swap, ← mean_add_const, ← mean_mul, ← mean_mul]
      refine mean_mono _ fun t _ => (hF ρ κ hfit _ a _ w _).trans (mul_le_mul_right ?_ _)
      have h := (hS ρ κ hfit a.2 hA (real x) (fraction x) (Sim.ends a (t - ·) Sim.Unwritten (B (a, s))) (fun _ => none) _
        List.mem_cons_self).1
      have h' := ENNReal.ofReal_le_ofReal h
      rw [odds, odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_mul b0,
        ENNReal.ofReal_add ENNReal.toReal_nonneg s0, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at h'
      exact h'.trans (mul_le_mul_right (add_le_add_left (extract true _ a t _ _) _) _)
    · simp only [ind_neg hA, zero_mul, mean_const]
      exact zero_le
  have top : (mean (unif (Rho × Mat)) fun a => mean ρ.piece fun x => mean D.samples fun s => mean (unif (Vec 6 Fq)) (G a x s)) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => law_le_one _ _
  rw [target_eq, Pr]
  simp only [law_sample_seq, law_and]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul f0, ENNReal.ofReal_mul b0, ENNReal.ofReal_add ENNReal.toReal_nonneg s0, ENNReal.ofReal_toReal top]
  refine (mean_mono _ fun a _ => mean_mono _ fun x _ => mean_mono _ fun s _ => one a x s).trans ?_
  simp only [mean_mul, mean_add_const, le_refl]
end RimeCapped.Levers
