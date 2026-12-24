import Refine.MoulinMajorityFull.Proof.CoordinatorRoundStep
import Refine.MoulinMajorityFull.Proof.ReplayEnd
import Refine.MoulinMajorityFull.Proof.ReplayLoop
open Refine.MoulinMajorityFull.Coordinator.Lifted MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch unbound)
variable {G : Setup} {t : MoulinMajority.Task G} {j : Party G}

theorem show_long (hG : G.Ok) (hb : Batch t) (j : Party G) : 64 ≤ disclosureLength t j := by
  have a := f_bounds hG hb.1; have b := dealers_ge hG hb.1
  have : 1 ≤ (t.partners j).length := by
    unfold Task.partners
    rw [List.length_erase]
    split_ifs <;> (try simp only [List.length_append, Task.partyList, length_sort]) <;> omega
  unfold disclosureLength; omega
theorem ending_both : EndingBoth := by
  intro G k X O out t i parts h l p l' L s c log l₀ hs _ ch three most R au lt lr ln st si
  have hG := hs.ok.1; have hb := hs.batch; have ht := Lifted.apart hs
  have few := hs.few
  have mo {j : Party G} : j ∈ t.partyList ↔ j ∈ t.parties := Linking.Keep.mem_olds
  obtain ⟨A, -⟩ := ch.after hb
  rw [Road.ending_eq]
  simp only [ended, Session.calls, LawfulMonad.bind_assoc, si]
  refine call_pure ?_
  simp only [Option.isSome_some, if_true, LawfulMonad.bind_assoc, bind_map_left]
  refine trk_words lt fun w at' l₁ h₁ => ?_
  have wl := words_filter (t := t) (w := w) fun _ => true
  simp only [List.filter_true, and_true] at wl
  dsimp only
  rw [wl, lt]
  simp only [map_eq_pure_bind]
  refine feed_shows (K := k.K) ht (out := out) _ s _ ((sort_nodup ..).filter _) (fun j m => ⟨mo.1 (List.mem_filter.1 m).1, rfl⟩) st si
    fun ys I a1 a2 a3 a4 => Trk.lead ?_
  simp only [Bool.false_or, List.mem_filter, decide_eq_true_eq, mo] at a1 a2 a3
  have ow : I.owing t = t.partyList.filter (w · = none) := List.filter_congr fun j m => by
    rw [a2]; cases w j <;> simp [mo.1 m]
  have one (j d a) (e : blames t j d = some a) : d.length ≠ disclosureLength t j := by
    have := show_long hG hb j; rw [(blames_one e).1]; omega
  have bl (j d) : complainedOf l' j d t.partyList = blames t j d := by subst lt; exact blamed_eq hb _ j d
  simp only [Session.finding, Option.elim_some, st, Session.owing, if_true, ow]
  split_ifs with some'
  · have ex : ∃ j ∈ t.parties, I.disclosures j = [] := by
      by_contra n
      have all (j) (hj : j ∈ t.parties) : ∃ d, w j = some d ∧ d.length = disclosureLength t j := by
        have := a3 j
        split_ifs at this with v
        · obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 v.1.2
          exact ⟨d, e, by simpa [e] using v.2⟩
        · exact (n ⟨j, hj, this⟩).elim
      simp only [Finding.Nonempty, ByteBlame.sortMessages, lt, bl, ne_eq, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff, mo] at some'
      rcases some' with v | v | v | v
      · exact v fun j hj => by obtain ⟨d, e, u⟩ := all j hj; simp [e, show d.length = _ from u, disclosureLength, many, Road.many]
      · refine v fun j hj => ?_
        obtain ⟨d, e, u⟩ := all j hj
        rcases e' : blames t j d with _ | a
        · simp [e, bl, e']
        · exact (one _ _ _ e' u).elim
      · exact v fun j hj => by obtain ⟨d, e, -⟩ := all j hj; simp [e]
      · cases v
    rw [Inquiry.finding, if_pos ex, pure_bind]
    refine lead_pure (trk_pure ?_)
    rw [a4, fold_blame]
    refine ⟨⟨fun x => ?_, ?_, by simp [ByteBlame.sortMessages, lt], ⟨lt ▸ List.filter_subset_self .., fun e u => ?_, lt ▸ List.filter_subset_self ..⟩, trivial⟩,
      by simpa using (List.length_filter_le ..).trans ((List.length_filter_le ..).trans ((List.length_filter_le ..).trans (few.trans (by omega)))),
      (List.length_filterMap_le ..).trans (lt ▸ few.trans (by omega)), (sort_nodup ..).filter _, nofun⟩
    · simp only [List.nil_append, List.mem_map, ByteBlame.sortMessages, List.mem_filter, lt, bl, decide_eq_true_eq]
      refine exists_congr fun j => and_congr_left fun _ => ?_
      rcases e : w j with _ | d <;> simp [disclosureLength, many, Road.many, and_comm, and_left_comm]
    · simp only [List.nil_append, ByteBlame.sortMessages, lt, List.filterMap_filter, List.filter_filter]
      refine rel_filterMap _ fun j u => ?_
      rcases e : w j with _ | d
      · simp
      · rcases e' : blames t j d with _ | a
        · simp [bl, e']
        · simp only [Option.bind_some, bl, e', Option.getD_some, one _ _ _ e', Option.isSome_some, ne_eq, not_false_eq_true, decide_true,
            Bool.and_self, if_true, Option.map_some]
          exact .some (paired_is ht (mo.1 u) e')
    · obtain ⟨j, a, c⟩ := List.mem_filterMap.1 u
      obtain ⟨i', c', rfl⟩ := Option.map_eq_some_iff.1 c
      obtain ⟨d, -, c⟩ := Option.bind_eq_some_iff.1 c'
      rw [bl] at c
      exact insert_subset (List.mem_toFinset.2 (lt ▸ a)) (singleton_subset_iff.2 (List.mem_toFinset.2 (mo.2 (blames_one c).2.1)))
  simp only [Finding.Nonempty, ByteBlame.sortMessages, lt, bl, ne_eq, not_or, not_not, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff, mo] at some'
  obtain ⟨n1, n2, n3, -⟩ := some'
  have all (j) (hj : j ∈ t.parties) : I.disclosures j = (w j).getD [] ∧ (I.disclosures j).length = disclosureLength t j := by
    have b1 := n1 j hj; have b2 := n2 j hj; have b3 := n3 j hj
    rcases e : w j with _ | d
    · simp [e] at b3
    · have : d.length = disclosureLength t j := by
        simp only [e, Option.bind_some, bl, Option.map_eq_none_iff] at b2
        exact by_contra fun v => b1 (decide_eq_true ⟨d, e, b2, v⟩)
      simp [a3, e, hj, this]
  have R' : Logged X l₁ l₀ h I.log := a1 ▸ ⟨R.parts, R.deal, R.replies, R.told, R.sent.imp fun y e v j => by
    have := v j
    split_ifs at this ⊢
    exacts [this.imp fun d u => ⟨u.1, u.2.mono h₁⟩, this]⟩
  have sil : t.partyList.filter (w · = none) = [] := List.filter_eq_nil_iff.2 fun j m => n3 j (mo.1 m)
  rw [Inquiry.finding, if_neg fun ⟨j, hj, e⟩ => by have := show_long hG hb j; have := (all j hj).2; rw [e] at this; simp at this; omega]
  simp only [LawfulMonad.bind_assoc, pure_bind, sil]
  refine (lead_filterM (v := fun j => decide (¬ Bound X t h I j)) (fun _ _ _ s u y m => s.subset (u y m)) t.partyList l₁ fun j m l₂ =>
    lead_meets hb ch (by omega) (mo.1 m) R' (all j (mo.1 m)).2 l₂).bind ?_
  rintro l₂ _ h₂ ⟨rfl, pts⟩
  have ev := evals_filterM (X := X) t.partyList fun j m => evals_unbound (h := h) (all j (mo.1 m)).1 lt (lr.trans A.sid)
  have pr := pairs_is hG hb fun j hj => (all j hj).1
  have within : ∀ e ∈ Road.unequal t w, e ⊆ t.partyList.toFinset := fun e u => by
    obtain ⟨⟨a, b⟩, m, v⟩ := List.mem_filterMap.1 u
    dsimp only at v
    split_ifs at v
    cases v
    obtain ⟨ha, hb⟩ := List.pair_mem_product.1 m
    exact insert_subset (List.mem_toFinset.2 ha) (singleton_subset_iff.2 (List.mem_toFinset.2 hb))
  split_ifs with z
  swap
  · refine lead_pure (Trk.skip ev ?_)
    rw [if_pos ((not_and_or.1 z).imp_right fun v e => v (List.forall₂_nil_right_iff.1 (e ▸ pr)))]
    exact trk_pure ⟨⟨fun _ => Iff.rfl, pr, rfl, ⟨List.filter_subset_self .., within, nofun⟩, trivial⟩,
      (List.length_map _).trans_le ((List.length_filter_le ..).trans (by omega)),
      (List.length_filterMap_le ..).trans ((List.length_product ..).trans_le ((Nat.mul_le_mul few few).trans (by omega))), .nil, nofun⟩
  by_cases calm : Clash X l₂
  · exact lead_clash calm
  have hl : log <:+ l₂ := h₁.trans h₂
  have RR : Replays X l₂ t i parts h l p I := ⟨hG, hb, ch, three, most, ⟨R'.parts, R'.deal, R'.replies, R'.told, R'.sent.imp fun y e v j => by
      have := v j
      split_ifs at this ⊢
      exacts [this.imp fun d u => ⟨u.1, u.2.mono h₂⟩, this]⟩,
    fun e u a r y m => ⟨hl.subset (au e u a r y m).1, (au e u a r y m).2⟩, calm, fun j hj => by
      have b : Bound X t h I j := by simpa using List.filter_eq_nil_iff.1 z.1 j (mo.2 hj)
      obtain ⟨q1, q2⟩ := pieces_len (many t j) (I.disclosures j) (by rw [(all j hj).2, disclosureLength]; omega)
      exact ⟨q1, q2, fun y m => ⟨pts j (mo.2 hj) y m, b.1 y m⟩, b.2⟩⟩
  have none : Road.unequal t w = [] := List.forall₂_nil_left_iff.1 (z.2 ▸ pr)
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine (lead_replay RR List.suffix_rfl).bind fun l₃ r _ v => lead_pure (Trk.skip ev ?_)
  rw [if_neg fun v => v.elim (fun v => v z.1) fun v => v none]
  refine Trk.skip (evals_each _ _ (fun a => if a ∈ t.parties then I.own X t h a else ⟨0, 0, 0⟩) fun a => ?_) (trk_pure
    ⟨⟨fun x => ?_, by dsimp only; rw [z.2]; exact .nil, rfl, ⟨List.filter_subset_self .., nofun, nofun⟩, trivial⟩,
      (List.length_map _).trans_le (v.2.trans (by omega)), by simp, .nil, nofun⟩)
  · split_ifs with c
    exacts [evals_own (all a c).1 lt (lr.trans A.sid) (ln.trans A.nu) (nu_ne hb ch (by omega)), evals_pure _]
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, v.1, mo]
    refine exists_congr fun j => and_congr_left fun _ => and_congr_right fun hj => ?_
    rw [differs_eq RR hj]
    exact and_congr_right fun _ => forall₂_congr fun a c => by rw [differs_eq RR c]
end Refine.MoulinMajorityFull.Coordinator.Again
namespace Refine.MoulinMajorityFull.Coordinator
theorem ending_both : EndingBoth := Again.ending_both
theorem ending_packed : EndingPacked := fun G k X O out t i parts h l p l' L s c log ok _ => ending_both G k X O out t i parts h l p l' L s c log ok trivial
theorem Chron.chronicle {G : Setup} {X} {t : MoulinMajority.Task G} {i parts h l p} (hb : Plain t) (c : Chron X { bareLink t 0 i with parts := parts } h l p) :
    Chronicle X { bareLink t 0 i with parts := parts } h l p := by
  induction c with
  | start => exact .start
  | @step h l s k m word l' r x _ hm w e ih =>
    have v : Road.viewOf l h m word = ByteBlame.formReply l m word := Plain.formed ((ih.after hb.batch).1.t ▸ hb) ..
    have := Chronicle.step ih hm w (v ▸ e)
    rwa [v] at this
theorem ending : Ending := fun G k X O out t i parts h l p l' L s c log ok ch three most R au a b d e f => by
  refine (ending_both G k X O out t i parts h l p l' L s c log ok.sited trivial (ch.chronicle ok.kind2) three
    (by rwa [Road.lockAt, if_pos ok.plain]) ⟨R.parts, R.deal, ⟨_, .inl rfl, by rw [List.take_length]; exact R.commons, ?_⟩, R.told, R.sent⟩
    au a b d e f).mono fun _ y z _ u => by rwa [partiesFor, ok.kind2.after, ite_self] at u
  rw [R.privates, List.take_length, privatesOf]
  conv_lhs => rw [← List.zipIdx_map_fst 0 h, List.map_map]
  exact List.map_congr_left fun _ _ => funext fun _ => (if_neg fun u => u.1 ok.plain).symm
end Refine.MoulinMajorityFull.Coordinator
