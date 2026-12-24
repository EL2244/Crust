import Refine.PingoHelped.Proof.Dealt.DeskBlocks
import Refine.PingoHelped.Proof.Dealt.DeskCells
import Refine.PingoHelped.Proof.Dealt.DeskCombine
import Refine.PingoHelped.Proof.Dealt.DeskSteers
import Refine.PingoHelped.Proof.Desk.Mu
/-! # The coordinator on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open glaze_helped.dealt.coordinator
open List (range)

theorem pools : Pools := fun hw co _ _ x h => by
  refine ⟨named_did hw h x, rooted_did hw h x, tossed_did hw h x, linked_did hw h x, fun r y r' e1 e2 => ?_,
    fun b => ⟨commit_spec b, committed_spec hw h b x⟩⟩
  unfold Coordinator.impl.coins
  rcases e : co.relay with _ | u <;> rw [e] at e1 <;> simp only [Option.elim] at e1
  all_goals
    simp only [core.option.Option.take, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, glaze_helped.rows.Plan.impl.receivers, bind_tc_ok, e1, e2,
      uncurry_apply_pair]
    rcases y with (_ | _) | _ <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok]

theorem blocks : Blocks := fun hw _ _ _ h =>
  ⟨fun _ _ V ctx msg hc => reveal_spec hw h hc V ctx msg, fun _ _ x hs =>
    ⟨revealed_did h hs x, proved_did hw h hs x, fun _ k full hp => scored_did hw h full hp hs x k⟩⟩

theorem keeps : Keeps := by
  refine ⟨fun co G D r h => ⟨⟨h.group, h.names, h.coins⟩, fun c hc => ⟨h.group, h.names, rfl, rfl, by simpa using hc⟩⟩,
    fun G D m => ⟨fun x V ctx msg y e => ?_, fun y steer k => ⟨?_, ?_, ?_⟩⟩⟩
  · unfold Group.asks at e
    split at e
    · split at e <;> cases e
      assumption
    · cases e
  · unfold Group.revealed
    rw [Q.get_bind, Q.must_bind, Q.must_bind, Q.set_bind]
    split_ifs <;> rfl
  · unfold Group.scored
    rw [Q.get_bind, Q.must_bind, Q.must_bind, Q.must_bind, Q.lift_bind]
    split_ifs <;> try rfl
    split <;> try rfl
    rw [Q.lift_bind]
    split <;> try rfl
    split <;> rfl
  · unfold Group.proved orFail ended
    rw [Q.get_bind, Q.must_bind]
    split_ifs <;> try rfl
    cases y.call <;> try rfl
    simp only [Option.elim, pure_bind]
    split <;> rfl

end Refine.PingoHelped.Dealt
