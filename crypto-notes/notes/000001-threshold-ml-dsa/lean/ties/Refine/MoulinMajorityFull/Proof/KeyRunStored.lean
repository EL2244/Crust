import Refine.MoulinMajorityFull.Proof.KeyOpenRunTrade
import Refine.MoulinMajorityFull.Proof.WireRounds
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem make_round28 (ρ : ℕ) : (Task.keygen ρ : MoulinMajority.Task G).rounds.getD 27 [] =
    [.echo "stored" (Task.keygen ρ : MoulinMajority.Task G).partyList (Task.keygen ρ : MoulinMajority.Task G).partyList [] []] := by
  simp [Task.rounds, checkRounds]

theorem stored_ok (hok : G.Ok) {ρ : ℕ} {H : Here G} (hK : KeygenAt H ρ 27) {fs : alloc.vec.Vec wire.Field}
    (hfs : rounds.empty wire.Name.Stored = ok fs) :
    LinkRoundK .committed fs (vecOne (alloc.vec.Vec.new U8)) H {} H.l.task.parties false false .other := by
  obtain ⟨y, hy, c, hc1, hc2⟩ := spec_imp_exists (rounds_empty_zero (G := G) wire.Name.Stored)
  rw [hfs] at hy
  obtain rfl : fs = y := by simpa using hy
  have hfl : H.l.task.rounds.getD H.l.n [] = [.echo "stored" H.l.task.partyList H.l.task.partyList [] []] := by
    rw [hK.task, hK.count]; exact make_round28 ρ
  have hS : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hK.party
  have hk0 : H.l.task.slots = 0 := by rw [hK.task]; rfl
  have htt : H.l.task.attempts = 0 := by rw [hK.task]; rfl
  have hlen : H.l.task.partyList.length ≤ 256 := by
    have a : H.l.task.partyList.length ≤ 128 := by
      rw [show H.l.task.partyList.length = H.l.task.parties.card from Finset.length_sort _]
      exact (Finset.card_le_card hK.ok.1).trans (card_on_le hok _)
    omega
  refine echoRound_gen hok hK.ok hK.np hK.small hK.attempts htt (by rw [hK.count]; norm_num) "stored" H.l.task.partyList H.l.task.partyList []
    (by simp [Form.size]) hfl hc1 (fun kept => by simpa [nameOf] using hc2 H.l.task H.l.n kept hk0) (by simp) hS (olds_nodup H.l.task)
    hlen
    (fun j hj _ => (Finset.mem_sort _).1 hj) (fun _ j hj hne => hK.keys j hj hne) (fun h => absurd h Bool.false_ne_true)
    (fun _ => by funext k; simp [cut]) (fun _ => by rfl) ?_
  refine trade_one (hn0 := by norm_num) hK (f := .echo "stored" H.l.task.partyList H.l.task.partyList [] [])
    (by rw [hK.task]; exact make_round28 ρ) (by simp [Field.senders]) ?_ ?_ ?_ hc1 (by simpa [nameOf] using hc2 H.l.task 27 false hk0)
  · intro j hj
    simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
    exact ⟨hj.1, fun e => by subst e; exact ((olds_nodup H.l.task).not_mem_erase) (of_decide_eq_true hj.2)⟩
  · simp [Field.common, Field.senders, Field.entry, Loops.piecesCount, sizeOf', Form.size, width]; scalar_tac
  · have hs : (Field.sources H.l.task H.l.party (.echo "stored" H.l.task.partyList H.l.task.partyList [] [] : MoulinMajority.Field G)).length ≤ 256 :=
      le_trans (List.length_filter_le _ _) (by simpa [Field.senders] using hlen)
    simp [privateForms, Field.pieceAt, Field.piece, Loops.piecesCount, sizeOf', Form.size]
    scalar_tac
end Refine.MoulinMajorityFull
