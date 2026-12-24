import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.KeyTop
/-! # The run beside a corrupt member: RunWalkReply -/
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Beside.ByteMove.Run.Walk
open MoulinMajority.ByteMove
open MoulinMajority.ByteMove.Run hiding Early' Fits Has Hit KeyRun Keys Late' Plain Sit Tested Tri all_rounds at' commonOf handOf heard hit_one keyRun_of keyRun_zero listOf listed lvl lvl_next lvl_other lvl_out lvl_self number_inj outOf ownOf padEnd padEnd_inj padEnd_length padEnd_one privateOf seatAt spotAt sumOf tableG tablePrf
open MoulinMajority.ByteMove.Run.Walk hiding First Shape audits_plain bytesAt cands_plain common_eq csAt cs_keys cutOf cut_eq find_eq find_seats handed_eq heard_eq listed_eq listed_first listed_late lone mem_ps on_zero pieceAt private_eq ps_find s0 s1 s2 shape sit sorted spreads
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte
open MoulinMajority.Approvals (Path Does hashOf)
open MoulinMajority.ByteBlame.Road (reply_eq testing viewing auditing stepping primed after' isList)
open MoulinMajority.Linking.Keep (mem_getD)
structure Shape (t : Task Tri) : Prop where
  (olds : t.partyList = univ.sort (· ≤ ·)) (news : t.receiverList = []) (new : t.receivers = ∅) (first : First t (at' t 0))
  caps : ∀ f ∈ at' t 0, ∀ i j, j ∈ f.sources t i → t.attempts = 0 ∧ j ≠ i ∧ ∃ a a', f = .ciphertexts a a'
  late : ∀ n, ∀ f ∈ at' t (n + 1), f ≠ .nonces ∧ ∀ a a', f ≠ .ciphertexts a a'
  echo : ∀ n name a t' x y, Field.echo name a t' x y ∈ at' t n → t' = t.partyList
  plain : t.slots = 0
theorem shape {t : Task Tri} (u : t = .keygen 0 ∨ ∃ key, key.committee = 0 ∧ t = .batch univ key 4) : Shape t := by
  have olds : t.partyList = univ.sort (· ≤ ·) := by
    rcases u with rfl | ⟨key, -, rfl⟩
    exacts [congrArg (Finset.sort · (· ≤ ·)) Witness.trio_on_zero, rfl]
  have new : t.receivers = ∅ := by rcases u with rfl | ⟨key, -, rfl⟩ <;> rfl
  have news : t.receiverList = [] := by simp [Task.receiverList, new]
  have all (j) : j ∈ t.partyList ++ t.receiverList := by simp [olds]
  refine ⟨olds, news, new, ⟨?_, all⟩, ?_, fun n => ?_, fun n name a t' x y => ?_, ?_⟩
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> exact ⟨_, rfl, by simp [isList]⟩
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> simp [at', Task.rounds, Field.sources, Field.targets, Task.attempts]
    intro i j _ m e; subst e
    exact (Finset.sort_nodup ..).not_mem_erase (of_decide_eq_true m)
  · rw [show at' t (n + 1) = t.rounds.tail.getD n [] by simp [at']]
    refine Linking.Keep.mem_getD (P := fun F => ∀ f ∈ F, f ≠ Field.nonces ∧ ∀ a a', f ≠ .ciphertexts a a') ?_ (by simp)
    rcases u with rfl | ⟨key, -, rfl⟩ <;> simp [Task.rounds, checkRounds]
  · refine Linking.Keep.mem_getD (P := fun F => Field.echo name a t' x y ∈ F → t' = t.partyList) ?_ (by simp)
    rcases u with rfl | ⟨key, -, rfl⟩ <;> simp +contextual [Task.rounds, checkRounds]
  · rcases u with rfl | ⟨key, -, rfl⟩ <;> rfl
end MoulinMajority.Beside.ByteMove.Run.Walk
