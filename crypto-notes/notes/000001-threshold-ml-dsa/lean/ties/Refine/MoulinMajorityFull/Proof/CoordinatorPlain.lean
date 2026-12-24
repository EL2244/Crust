import Refine.MoulinMajorityFull.Proof.CoordinatorPlan
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {t : MoulinMajority.Task G} {l : Link G} {b : Board G}

theorem after_plain (k0 : t.slots = 0) : t.afterCommit = t := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | rfl | cases k0
theorem signers_plain (k0 : t.slots = 0) : t.signers = t.parties := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | rfl | cases k0
theorem stage_plain (k0 : t.slots = 0) (n) : stage t n = t := by rw [stage, after_plain k0, ite_self]
theorem readers_plain (k0 : t.slots = 0) (b : Board G) : b.readers t = t.partyList := by rw [Board.readers, after_plain k0, ite_self]
theorem audits_plain (k0 : t.slots = 0) : t.audits = t.attempts := if_pos k0
theorem cands_plain (k0 : t.slots = 0) : t.candidates = 2 * t.attempts := by rw [Task.candidates, audits_plain k0]; omega
def Packs : MoulinMajority.Field G → Bool | .packed _ | .clear _ => true | _ => false
theorem unpacked (k0 : l.task.slots = 0) : ∀ f ∈ l.fields, Packs f = false := by
  have a : l.task.rounds.all (fun F => F.all fun f => !Packs f) = true := by
    revert k0; rcases l.task with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | exact fun _ => rfl | exact nofun
  have b : (onlineRounds l.task l.attempts l.live l.taken).all (fun F => F.all fun f => !Packs f) = true := rfl
  have : l.fields.all (fun f => !Packs f) = true := by
    unfold Link.fields; split_ifs
    · exact Linking.Keep.mem_getD (P := fun F => F.all (fun f => !Packs f) = true) (List.all_eq_true.1 a) rfl
    · exact Linking.Keep.mem_getD (P := fun F => F.all (fun f => !Packs f) = true) (List.all_eq_true.1 b) rfl
  exact fun f m => by simpa using List.all_eq_true.1 this f m
theorem squared_zero (k0 : t.slots = 0) (b : Board G) (m) : b.Squared t m := fun _ _ _ _ u => absurd u (by omega)
theorem after_sub (t : MoulinMajority.Task G) : t.afterCommit.parties ⊆ t.parties := t.after_old ▸ t.keepers_subset
theorem after_olds (t : MoulinMajority.Task G) : t.afterCommit.partyList <+: t.partyList := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> try exact List.prefix_rfl
  show ((S.sort (· ≤ ·)).take w).toFinset.sort (· ≤ ·) <+: _
  rw [(List.toFinset_sort _ ((sort_nodup _ _).sublist (List.take_sublist _ _))).2 ((pairwise_sort _ _).sublist (List.take_sublist _ _))]
  exact List.take_prefix _ _
theorem Sited.after {k : Kit G} {i} (S : Sited k t i) : Indexed k t.afterCommit i := by
  have hb : Road.Batch t.afterCommit := ⟨Task.Ok.after S.ok.1 S.batch.1, by
    obtain ⟨S', key, ⟨K, _ | k', w⟩, rfl⟩ := S.batch.form <;> rfl⟩
  refine ⟨S.ok, hb, ?_, t.after_k⟩
  obtain ⟨r, e⟩ := after_olds t
  have := S.least
  obtain ⟨j, hj⟩ := hb.1.2.1
  rw [← e] at this
  cases u : t.afterCommit.partyList with
  | nil => exact absurd (Linking.Keep.mem_olds.2 hj) (by rw [u]; exact List.not_mem_nil)
  | cons a L => rw [u] at this; exact this
theorem partiesFor_none {z : Finding G} (h : z.misfit = none) : partiesFor t z = t.partyList := by rw [partiesFor, h]; rfl
theorem stage_late {n} (h : Road.lockAt t < n) : stage t n = t.afterCommit := by
  unfold Road.lockAt at h
  split_ifs at h with z
  · rw [stage_plain z, after_plain z]
  · exact if_neg (by omega)
theorem stage_early {n} (h : n ≤ Road.lockAt t) : stage t n = t := if_pos (by unfold Road.lockAt at h; split_ifs at h <;> omega)
end Refine.MoulinMajorityFull.Coordinator
