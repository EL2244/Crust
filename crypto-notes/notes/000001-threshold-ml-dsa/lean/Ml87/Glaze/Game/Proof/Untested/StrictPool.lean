import Ml87.Glaze.Game.Proof.Untested.StrictPlan
import Ml87.Glaze.Game.Proof.Untested.Pool
-- A copy of `Glaze.Game.Proof.Untested.StrictPool` at the constants of ML-DSA-87.
/-! # One pool under all rules has the distribution of the draws -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Run OnePool
open Finset hiding image

theorem strictGives : StrictGives := by
  intro Γ Qa Qs P row ⟨size, ls, mem, other, _, _, _, _, same⟩ g k d K st id w hst fresh
  refine (prepare_law (G := fun e t E y => (scoreFor P g k d 0 e y).map (result strict P g k d 0 e t E y)) size same ls mem (rows_few _ row)
    (fun Q pl sd y w a dr t => (Cpl.map_eq ((hear_cpl row size same mem other hst pl 0 (.inl a) dr t).imp fun _ _ e => e.1))) fresh).trans ?_
  refine congrArg (PMF.bind _) (funext fun e => congrArg (PMF.bind _) (funext fun t => congrArg (PMF.bind _) (funext fun E =>
    congrArg (PMF.bind _) (funext fun y => ?_))))
  refine .trans ?_ (fixed_steered _ _ _).symm
  unfold result
  simp only [scoreFor, pickFor, add_zero]
  cases pickAt g.H (Γ.rules #P.S) k (muAt g.H k.pk P.M) (cells (image k.1.2 y.2)) with
  | none => split_ifs; exacts [PMF.pure_map _ _, rfl]
  | some p =>
    split_ifs with fit
    · refine congrArg (PMF.bind _) (funext fun θ => congrArg PMF.pure ?_)
      simp only [Option.bind_some, fit, implies_true, true_and, true_imp_iff, add_sub_assoc, Int.cast_add]
    · refine .trans (PMF.bind_const _ _).symm (congrArg (PMF.bind _) (funext fun θ => congrArg PMF.pure ?_))
      exact (if_neg fun h => fit h.1).symm

theorem sameLiar : SameLiar := fun κ Γ P h => by
  funext pub st mu id
  rw [Probe.lie, Probe.ask, eq_false h]

end Glaze.Game.Untested.Proof
