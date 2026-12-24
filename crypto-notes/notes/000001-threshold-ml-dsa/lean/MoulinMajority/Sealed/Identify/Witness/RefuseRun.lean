import MoulinMajority.Sealed.Identify.Witness.SeatRun
import MoulinMajority.Sealed.Identify.Witness.RefuseStatement
/-! # A phase with no pick is a refusal -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Seen
open MoulinMajority.Sessions (types pairOf share holding mine drive drive_calls startsBatch)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More hiding Goes
open MoulinMajority.Witness.Beside hiding first
open MoulinMajority.Linking.Mch hiding At
open Shared.Games Shared.Gauss Moulin Moulin.Proof Moulin.Engine
open Moulin.Proof.Box (Ora X)

theorem refuses' : Refuses := by
  obtain ⟨F, rd, a, z, o, ho, quiet, reads, told, y, play, bud, t, c, p, part, got, lg, fm, ro, fl, -⟩ := seat_run (fun _ => rfl) (phased_none pick_dull)
  have nd (x : Ask) : fixed dullTable (Sessions.answered x) = .pure (x.at dullTable) := by
    rw [show Sessions.answered x = x.code by cases x <;> rfl]; exact fixed_eval _ (noDraw_code x)
  have miss : fixed (fun z => o (.inl z)) ((Outcome.phase t c p part [0] [] got).refuses (fun i => (y.2.state i).2) []) = .pure True := by
    rw [show (fun z => o (.inl z)) = dullTable from ho, Outcome.refuses, fl, Option.elim_some, fixed_map, Outcome.takes, Hop.fixed_bind,
      show fixed dullTable (call (Box.Ora.a p.key.rho)) = .pure 0 from rfl, PMF.pure_bind, Hop.fixed_bind, nd, PMF.pure_bind, Hop.fixed_bind, nd, PMF.pure_bind]
    simp only [pick_dull]
    exact (PMF.pure_map ..).trans (by simp)
  refine ⟨trio 1, F, rd, a, z, [], trio_ok 1, rfl, rfl, quiet, reads, told, ?_⟩
  rw [Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full_support o) (walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, Hop.fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨y, play, ?_⟩, by simp⟩
  unfold refusals
  rw [fixed_map, Sure.fixed_left, lg, List.mapM_cons, List.mapM_cons, Hop.fixed_bind, Outcome.refuses, Hop.fixed_pure, PMF.pure_bind, Hop.fixed_bind, Hop.fixed_bind, miss,
    PMF.pure_bind]
  exact (PMF.mem_support_map_iff ..).2 ⟨[False, True], (PMF.mem_support_bind_iff ..).2 ⟨[True], (PMF.mem_support_pure_iff ..).2 rfl,
    (PMF.mem_support_pure_iff ..).2 rfl⟩, by simp [bud]⟩
end MoulinMajority.Sealed.Identify
