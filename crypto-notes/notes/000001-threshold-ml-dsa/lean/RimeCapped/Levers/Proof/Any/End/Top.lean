import RimeCapped.Levers.Proof.Any.End.Extract
import RimeCapped.Levers.Proof.End.Top
/-! # Any T of N: from Game 9′ with a uniform image to SelfTargetMSIS -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {G : Sharing}

/-- The image is uniform, or the target is. -/
theorem run_swap (early : Bool) (S : Source G) (a : Rho × Mat) (shown : Key G) (E : Sim.State G → Bytes → Bytes → Prop)
    (B : Core.Player G) (T) :
    (mean (unif (Vec 6 Fq)) fun t => law (Box.run early S a.2 (Sim.ends a shown (fun _ => t) E B)) T True) =
      mean (unif (Vec 6 Fq)) fun t => law (Box.run early S a.2 (Sim.ends a shown (t - ·) E B)) T True := by
  have e (F : Vec 6 Fq → Box.Player G Prop) : (mean (unif (Vec 6 Fq)) fun t => law (Box.run early S a.2 (F t)) T True) =
      law (Box.run early S a.2 (sample (unif (Vec 6 Fq)) >>= F)) T True := (law_sample_seq _ _ _).symm
  rw [e, e, law_eq_lazy, law_eq_lazy]
  exact congrArg (· True) ((((Sim.ends_swap shown a E B).serve _ _).map _).lazy_eq _ _)
/-- The chance of the solver, as a mean over its draws. -/
theorem target_eq (D : Draws G) (B : Core.Caller G) : World.rom.stmsis65 (toTarget D B) =
    (mean (unif (Rho × Mat)) fun a => mean D.mixed fun k => mean D.checks fun s => mean (unif (Vec 6 Fq)) fun t =>
      law (Box.run true (knows G (k.piece G.C)) a.2 (Sim.solver a k.shown t (B (a, k.shown, s))) >>= solved a.2 t)
        (fun _ => none) True).toReal := by
  have : World.rom.stmsis65 (toTarget D B) = Pr (sample (unif (Rho × Mat)) >>= fun a => sample (unif (Vec 6 Fq)) >>= fun t =>
      sample D.mixed >>= fun k => sample D.checks >>= fun s =>
        Box.run true (knows G (k.piece G.C)) a.2 (Sim.solver a k.shown t (B (a, k.shown, s))) >>= solved a.2 t) := World.rom_pr _
  rw [this, Pr]
  simp only [law_sample_seq]
  refine congrArg ENNReal.toReal (mean_congr _ fun a _ => ?_)
  rw [mean_comm]
  exact mean_congr _ fun x _ => mean_comm _ _ _

theorem endStep_of (hF : Flips) (hS : Slots) : EndStep := by
  intro G κ ℓ hfit D w B
  have f0 : 0 ≤ flip G.ρ w := by
    cases w
    · exact zero_le_one
    · exact add_nonneg zero_le_one (div_nonneg zero_le_one hfit.row.1.flip_pos.le)
  have b0 : 0 ≤ boxFactor κ G := (Real.exp_pos _).le
  have s0 : 0 ≤ stopTerm G := by unfold stopTerm; positivity
  set F := fun (a : Rho × Mat) (k : Key G) (s : Checks G) (t : Vec 6 Fq) =>
    law (Box.run true (knows G (k.piece G.C)) a.2 (Sim.solver a k.shown t (B (a, k.shown, s))) >>= solved a.2 t)
      (fun _ => none) True with hF'
  have one (a : Rho × Mat) (k : Key G) (s : Checks G) :
      (mean (unif (Vec 6 Fq)) fun t => ind (Good G.ρ κ a.2) * law (ideal w a k t (B (a, k.shown, s))) (fun _ => none) True) ≤
        .ofReal (flip G.ρ w) * (.ofReal (boxFactor κ G) * (mean (unif (Vec 6 Fq)) (F a k s) + .ofReal (stopTerm G))) := by
    by_cases hA : Good G.ρ κ a.2
    · simp only [ind_pos hA, one_mul, ideal, Sim.wins_eq]
      rw [run_swap, ← mean_add_const, ← mean_mul, ← mean_mul]
      refine mean_mono _ fun t _ => (hF G κ hfit.row.1 _ _ a _ _ w _).trans (mul_le_mul_right ?_ _)
      have h := (hS G κ ℓ hfit a.2 hA (real (k.piece G.C)) (near (k.piece G.C))
        (Sim.ends a k.shown (t - ·) Sim.Unwritten (B (a, k.shown, s))) (fun _ => none) _ List.mem_cons_self).1
      have h' := ENNReal.ofReal_le_ofReal h
      rw [odds, odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_mul b0,
        ENNReal.ofReal_add ENNReal.toReal_nonneg s0, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at h'
      exact h'.trans (mul_le_mul_right (add_le_add_left (extract true _ a _ t _ _) _) _)
    · simp only [ind_neg hA, zero_mul, mean_const]
      exact zero_le
  have top : (mean (unif (Rho × Mat)) fun a => mean D.mixed fun k => mean D.checks fun s => mean (unif (Vec 6 Fq)) (F a k s)) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => law_le_one _ _
  rw [target_eq, Pr]
  simp only [law_sample_seq, law_and]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul f0, ENNReal.ofReal_mul b0, ENNReal.ofReal_add ENNReal.toReal_nonneg s0, ENNReal.ofReal_toReal top]
  refine (mean_mono _ fun a _ => mean_mono _ fun k _ => mean_mono _ fun s _ => one a k s).trans ?_
  simp only [mean_mul, mean_add_const, le_refl]
end RimeCapped.Levers.Any
