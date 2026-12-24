import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.WalkHeard
/-! # The move beside a corrupt member: WalkReply -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand.Walk
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open MoulinHelped.ByteMove.Hand.Walk hiding First Shape audits_plain bytesAt cands_plain common_eq csAt cs_keys cutOf cut_eq find_eq find_seats handed_eq heard_eq listed_eq listed_first listed_late lone mem_act mem_ps pieceAt private_eq ps_find shape sort0 sort1 spreads st
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.ByteBlame.Road (after' isList)
structure Shape (t : Task Tri) : Prop where
  (first : First (at' t 0)) (plain : t.slots = 0) (tries : t.attempts = 0) (nosum : ∀ a f, Field.sum a f ∉ at' t 0)
  caps : ∀ f ∈ at' t 0, ∀ i j, j ∈ f.sources t i → j ∈ act t ∧ ∃ a a', f = .ciphertexts a a'
  late : ∀ n, ∀ f ∈ at' t (n + 1), f ≠ .nonces ∧ ∀ a a', f ≠ .ciphertexts a a'
theorem shape {t : Task Tri} (u : Kind t) : Shape t := by
  refine ⟨?_, ?_, ?_, fun a f => ?_, ?_, fun n => ?_⟩
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> exact ⟨_, rfl, by simp [isList]⟩
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> rfl
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> rfl
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> simp [at', Task.rounds]
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> simp +contextual [at', Task.rounds, Field.sources, Field.targets, Field.senders, ← mem_act]
  · rw [show at' t (n + 1) = t.rounds.tail.getD n [] by simp [at']]
    refine Linking.Keep.mem_getD (P := fun F => ∀ f ∈ F, f ≠ Field.nonces ∧ ∀ a a', f ≠ .ciphertexts a a') ?_ (by simp)
    rcases u with rfl | ⟨key, -, rfl⟩ <;> simp [Task.rounds, checkRounds, tagTestRounds]
end MoulinHelped.Moved.ByteMove.Hand.Walk
