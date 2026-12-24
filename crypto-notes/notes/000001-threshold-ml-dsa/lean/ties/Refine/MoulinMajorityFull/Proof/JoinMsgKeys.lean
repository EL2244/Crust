import Refine.MoulinMajorityFull.Proof.JoinMsgSecrets
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Msg
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem tags_rows (t : MoulinMajority.Task G) (i : Party G) : ∀ row ∈ t.rounds, ∀ fd ∈ row, Tags fd →
    ∃ s ∈ [t.partyList, t.receiverList, t.partyList ++ t.receiverList, holders t true], fd.targets t i = s.erase i := by
  cases t with
  | batch S key K => rcases K with ⟨K, _ | k, w⟩ <;> simp [Task.rounds, checkRounds, Tags, Field.targets]
  | _ => simp [Task.rounds, checkRounds, Tags, Field.targets]

theorem tags_first (t : MoulinMajority.Task G) : ∀ fd ∈ t.rounds.getD 0 [] ++ t.rounds.getD 1 [], ¬ Tags fd := by
  cases t with
  | batch S key K => rcases K with ⟨K, _ | k, w⟩ <;> simp [Task.rounds, Tags]
  | _ => simp [Task.rounds, Tags]

theorem tags_online (t : MoulinMajority.Task G) (i : Party G) (n live taken : ℕ) : ∀ row ∈ onlineRounds t n live taken, ∀ fd ∈ row, Tags fd →
    fd.senders t = t.partyList ∧ fd.targets t i = t.partyList.erase i := by
  simp [onlineRounds, Tags, Field.senders, Field.targets]

theorem nodup_rows (t : MoulinMajority.Task G) (hd : Disjoint t.parties t.receivers) :
    ∀ s ∈ [t.partyList, t.receiverList, t.partyList ++ t.receiverList, holders t true], s.Nodup ∧ s ⊆ t.partyList ++ t.receiverList := by
  have h1 : t.partyList.Nodup := Finset.sort_nodup _ _
  have h2 : t.receiverList.Nodup := Finset.sort_nodup _ _
  have h3 : (t.partyList ++ t.receiverList).Nodup := List.nodup_append.2 ⟨h1, h2, fun a ha b hb hab => by
    subst hab; exact Finset.disjoint_left.1 hd ((Finset.mem_sort _).1 ha) ((Finset.mem_sort _).1 hb)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl | rfl)
  · exact ⟨h1, List.subset_append_left _ _⟩
  · exact ⟨h2, List.subset_append_right _ _⟩
  · exact ⟨h3, fun _ h => h⟩
  · refine ⟨Finset.sort_nodup _ _, fun j hj => List.mem_append_left _ ?_⟩
    have hk : ∀ x ∈ t.signers, x ∈ t.parties := by
      intro x hx
      cases t with
      | batch S key K =>
        rcases K with ⟨K, _ | k, w⟩
        · exact hx
        · simp only [Task.signers, List.mem_toFinset] at hx
          exact (Finset.mem_sort _).1 (List.mem_of_mem_take hx)
      | _ => exact hx
    have hj' : j ∈ t.signers := by simpa [holders] using hj
    exact (Finset.mem_sort _).2 (hk _ hj')

theorem keys_of (l : Link G) (H : Here G) (s : Safe G) (hSec : Secrets s l H) (hd : Disjoint l.task.parties l.task.receivers)
    (hw : l.attempts ≠ 0 → ¬ (l.task matches .keygen _) ∨ 1 ≤ l.n) :
    ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Tags fd → ∀ j ∈ fd.targets l.task l.party, s.pairs.getD (l.keys j) [] = H.keys j := by
  intro fd hfd hse ht j hj
  unfold Link.fields at hfd
  split_ifs at hfd with htr
  · obtain ⟨row, hrow, hx⟩ := mem_getD_row hfd
    obtain ⟨s', hs', htg⟩ := tags_rows l.task l.party row hrow fd hx ht
    rw [htg] at hj
    obtain ⟨hnd, hsub⟩ := nodup_rows l.task hd s' hs'
    obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff hnd).1 hj
    have hn : 1 ≤ l.n := by
      by_contra h0
      have : l.n = 0 := by omega
      rw [this] at hfd
      exact tags_first l.task fd (List.mem_append_left _ hfd) ht
    exact (hSec.keys j (hsub hmem) hne (Or.inl hn)).1
  · obtain ⟨row, hrow, hx⟩ := mem_getD_row hfd
    obtain ⟨hsd, htg⟩ := tags_online l.task l.party _ _ _ row hrow fd hx ht
    rw [htg] at hj
    rw [hsd] at hse
    obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff (Finset.sort_nodup _ _)).1 hj
    refine (hSec.keys j (List.mem_append_left _ hmem) hne ?_).1
    rcases hw htr with hm | hn
    · exact Or.inr ⟨(Finset.mem_sort _).1 hse, (Finset.mem_sort _).1 hmem, hm⟩
    · exact Or.inl hn

theorem alike_message_sec {k : Kit G} {X : Tables} {ch : Pick} {w : Wires G} {b : GameState G × Safe G × KemState G} {f : Feed}
    {L : Line} (l : Link G) (H : Here G) (hS : Same l H.l) (hbare : H.bare = false) (hSec : Secrets b.2.1 l H) (hd : Disjoint l.task.parties l.task.receivers)
    (hw : l.attempts ≠ 0 → ¬ (l.task matches .keygen _) ∨ 1 ≤ l.n) (B : Message G) :
    Alike k X ch w b f L (l.message B) (H.message B) :=
  alike_message_of l H hS hbare hSec (keys_of l H b.2.1 hSec hd hw) B
end Msg
end Refine.MoulinMajorityFull
