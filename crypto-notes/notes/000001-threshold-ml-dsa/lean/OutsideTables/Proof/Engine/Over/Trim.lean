import OutsideTables.Proof.Engine.Over.Basic
import OutsideTables.Proof.Engine.Over.Kernel
import MoulinTables.Proof.Engine.Join
import MoulinTables.Proof.Engine.Touch.Law

/-! # Enrolment reads the points of the key alone -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinTables.Run (fixed_served)
open MoulinTables.Run.Touch (each_pure)
attribute [local instance] MoulinTables.Run.exactDraws

variable [Draws] {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder) (cap : ℕ) (X : F.Rules C C')
theorem left_trim (g key υ x s) : fixed g (Over.left Cs cap X false key υ x s) = fixed g (Over.left Cs cap X true key υ x s) := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | x | _
  case late =>
    cases x
    case enrol a S =>
      simp only [Over.left, trimmed, turnBy, turn, Frame.Late, wired_eq, move, if_true, Bool.false_eq_true, if_false, outer_ite, apply_ite (_ <$> ·),
        serveRuns_ite]
      split_ifs
      · have o (z : Wire.Table F.R) (f) : fixed g (serveRuns X (outer (look z)) f) = .pure (g (.inr z), f) := rfl
        have all (f) : fixed g (serveRuns X (outer (each p.most fun i => look (.guards (nameOf 0 i)))) f) =
            .pure (fun i : Fin p.most => g (.inr (.guards (nameOf 0 i))), f) := by
          rw [serveRuns_outer, fixed_map, outer_each, each_pure g _ (fun i : Fin p.most => g (.inr (.guards (nameOf 0 i)))) fun _ => rfl, PMF.pure_map]
        simp only [Wire.points, enrol, outer_bind, outer_map, outer_pure, _root_.map_bind, serveRuns_bind, serveRuns_map, bind_assoc, pure_bind,
          Functor.map_map, fixed_bind, fixed_map]
        erw [o, PMF.pure_bind, PMF.pure_bind, all, PMF.pure_bind]
        rfl
      · rfl
    all_goals rfl
  all_goals rfl
theorem stepTrim : StepTrim := by
  intro p F C C' Cs cap X P won g
  simp only [gameL, whole_eq, fixed_bind, fixed_served]
  have e (key υ) : (fun x s => fixed g (Over.host (Over.left Cs cap X false key υ) x s)) = fun x s => fixed g (Over.host (Over.left Cs cap X true key υ) x s) := by
    funext x s
    rcases x with z | x
    exacts [rfl, left_trim Cs cap X g key υ x s]
  simp only [e]

end OutsideTables.Run
