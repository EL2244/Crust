import Refine.StatelessKeygen.Proof.Coord.Reads2a
/-! # Reads of the coordinator's lists that call no hash -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP ControlFlow
open Refine.Stateless (Words64 str8 ascii)
variable [Outside]

variable {B : ℕ} (c : Coordinator)

@[step] theorem has_item_spec (h : keygen.seeds.Header) (j : Usize) (hh : h.from.val < 4) (hj : j.val < 4) :
    lists.Coordinator.has_item c h j ⦃ _ => True ⦄ := by
  unfold lists.Coordinator.has_item lists.Coordinator.has_item_loop
  step as ⟨a, ea⟩
  step as ⟨v, ev⟩
  refine returns _ _ _ _ (by simp) (fun k it it' s hi e => ?_) fun it it' s e => ?_
  · have hi : k.val < v.val.length := by simpa using hi
    subst ea ev
    simp only [lists.Coordinator.has_item_loop.body, e, bind_tc_ok, arrays_eq]
    step*
  · simp only [lists.Coordinator.has_item_loop.body, e, bind_tc_ok]
    step*
theorem supplied_total (j : Usize) (hj : j.val < 4) (h : (toList c.chosen.list).Fits) :
    lists.Coordinator.supplied c j ⦃ _ => True ⦄ := by
  unfold lists.Coordinator.supplied lists.Coordinator.supplied_loop0
  have : c.chosen.list.val.length ≤ 4 := by simpa [toList] using h.1
  step as ⟨need, _, _⟩
  refine returns _ _ _ _ (by simp) (fun k it it' s hi e => ?_) fun it it' s e => ?_
  · have hi : k.val < need.val.length := by simpa using hi
    simp only [lists.Coordinator.supplied_loop0.body, lists.Coordinator.supplied_loop0_loop0, e, bind_tc_ok]
    step as ⟨i, l, _⟩
    step as ⟨o, ho⟩
    refine skip ?_ fun found => ?_
    · cases o
      · simp
      · rename_i a
        obtain ⟨lt, -⟩ := ho
        have : (c.chosen.list.val[a.val]'lt).from.val < 4 := (h.2 _ (List.mem_map_of_mem (List.getElem_mem lt))).1
        step*
    step as ⟨v, ev⟩
    refine skip ?_ fun _ => by step*
    refine returns _ _ _ _ (by simp) (fun k it it' s hi e => ?_) fun it it' s e => ?_
    · have hi : k.val < v.val.length := by simpa using hi
      subst ev
      simp only [lists.Coordinator.supplied_loop0_loop0.body, e, bind_tc_ok]
      step*
    · simp only [lists.Coordinator.supplied_loop0_loop0.body, e, bind_tc_ok]
      step*
  · simp only [lists.Coordinator.supplied_loop0.body, e, bind_tc_ok]
    step*
@[step] theorem supplied_spec (j : Usize) (hj : j.val < 4) (h : GoodChosen B c.chosen) :
    lists.Coordinator.supplied c j ⦃ _ => True ⦄ := supplied_total c j hj h.list
@[step] theorem still_missing_spec (j : Usize) (hj : j.val < 4) (h : GoodChosen B c.chosen) :
    lists.Coordinator.still_missing c j ⦃ _ => True ⦄ := by
  unfold lists.Coordinator.still_missing
  step*
@[step] theorem under_list_spec (h) : lists.Coordinator.under_list c h ⦃ _ => True ⦄ :=
  spec_mono (under_spec c.chosen.list h) fun _ _ => trivial
theorem GoodSigned.set {s : RustSigned} (h : GoodSigned s) (i : ℕ) {x : Option (alloc.vec.Vec U8)} (hx : ∀ y ∈ x, y.val.length = 3309) :
    ∀ z ∈ s.val.set i x, ∀ y ∈ z, y.val.length = 3309 := fun z hz =>
  (List.mem_or_eq_of_mem_set hz).elim (h z) fun e => e ▸ hx
@[step] theorem finals_shown_spec (kd) (h : GoodChosen B c.chosen) :
    lists.Coordinator.finals_shown c kd ⦃ s => GoodSigned s ⦄ := by
  unfold lists.Coordinator.finals_shown lists.Coordinator.finals_shown_loop0
  refine turns _ (fun _ s => GoodSigned s) _ _ _ _ four_le (by simp [GoodSigned, Array.make]) ?_ ?_
  · intro k it it' s hk e hs
    have hk := lt_four hk
    simp only [lists.Coordinator.finals_shown_loop0.body, lists.Coordinator.finals_shown_loop0_loop0, e, bind_tc_ok, arrays_eq]
    step as ⟨o, eo⟩
    have g := h.endings o (eo ▸ List.getElem_mem _)
    rcases o with _ | ⟨x, sigs⟩
    · step*
    have g : GoodSigned sigs := g _ rfl
    refine Check.choose (fun _ => spec_bind (Pₘ := GoodSigned) ?_ fun _ _ => by step*) fun _ => by step*
    refine turns _ (fun _ s => GoodSigned s) _ _ _ _ four_le hs ?_ ?_
    · intro i it it' s hi e hs
      have hi := lt_four hi
      have := hs.set i.val (g _ (mem_at sigs i.val (by simpa using hi)))
      simp only [lists.Coordinator.finals_shown_loop0_loop0.body, e, bind_tc_ok]
      step*
      simp_all [GoodSigned]
      exact this
    · intro it it' s e hs
      simp only [lists.Coordinator.finals_shown_loop0_loop0.body, e, bind_tc_ok]
      step*
  · intro it it' s e hs
    simp only [lists.Coordinator.finals_shown_loop0.body, e, bind_tc_ok]
    step*
@[step] theorem marks_on_spec (l) : lists.Coordinator.marks_on c l ⦃ r => r.val ≤ 4 ⦄ := by
  unfold lists.Coordinator.marks_on lists.Coordinator.marks_on_loop
  refine turns _ (fun k n => n.val ≤ k) _ _ _ _ four_le (by simp) ?_ ?_
  · intro k it it' n hk e hn
    have hk := lt_four hk
    simp only [lists.Coordinator.marks_on_loop.body, e, bind_tc_ok, options_eq]
    step*
  · intro it it' n e hn
    have := parties
    simp only [lists.Coordinator.marks_on_loop.body, e, bind_tc_ok]
    step*
@[step] theorem owes_deal_spec (i : Usize) (hi : i.val < 4) : lists.Coordinator.owes_deal c i ⦃ _ => True ⦄ := by
  unfold lists.Coordinator.owes_deal lists.Coordinator.owes_deal_loop
  refine skip ?_ fun ⟨_, _⟩ => by step*
  refine returns _ _ _ _ four_le (fun k it it' s hi e => ?_) fun it it' s e => ?_
  · have hi := lt_four hi
    simp only [lists.Coordinator.owes_deal_loop.body, e, bind_tc_ok, bind_ite]
    step*
  · simp only [lists.Coordinator.owes_deal_loop.body, e, bind_tc_ok]
    step*
@[step] theorem owes_forward_spec (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) :
    lists.Coordinator.owes_forward c i j ⦃ _ => True ⦄ := by
  unfold lists.Coordinator.owes_forward
  step; step; step
  refine skip (by step*) fun _ => ?_
  step*
@[step] theorem repair_forward_ask_spec (j : Usize) (hj : j.val < 4) (h : GoodEnding B c.ending) :
    ending.Coordinator.repair_forward_ask c j ⦃ a => ∀ x ∈ a, GoodAsk x ⦄ := by
  unfold ending.Coordinator.repair_forward_ask
  split
  · simp
  · rename_i l e
    have := h.repairing l e
    step*
    rintro x ⟨⟩
    exact this
theorem items_at (h : GoodDealt B c.dealt) {i j : ℕ} (hi : i < c.dealt.items.val.length) (hj : j < c.dealt.items.val[i].val.length) :
    let v := c.dealt.items.val[i].val[j]
    v.val.length ≤ B ∧ ∀ x ∈ v.val, (toHeader x.1).Fits ∧ (toItem x.2).Fits :=
  h.items _ (List.getElem_mem hi) _ (List.getElem_mem hj)
@[step] theorem deals_for_spec (j : Usize) (hj : j.val < 4) (h : GoodDealt B c.dealt) :
    lists.Coordinator.deals_for c j ⦃ d => GoodDeals d.val ⦄ := by
  unfold lists.Coordinator.deals_for lists.Coordinator.deals_for_loop0
  have := usize_big
  refine turns _ (fun _ d => GoodDeals d.val) _ _ _ _ four_le (by simp [GoodDeals]) ?_ ?_
  · intro i it it' d hi e hd
    have hi := lt_four hi
    simp only [lists.Coordinator.deals_for_loop0.body, lists.Coordinator.deals_for_loop0_loop0, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨v, ev⟩
    subst ea ev
    refine spec_bind (Pₘ := fun d => GoodDeals d.val) ?_ fun _ _ => by step*
    refine turns _ (fun _ d => GoodDeals d.val) _ _ _ _ (by simp) hd ?_ ?_
    · intro k it it' d hk e hd
      replace hk := hk.trans_eq (vec_len_val _)
      have := (items_at c h (by simpa using hi) (by simpa using hj)).2 _ (List.getElem_mem hk)
      have := hd.1
      simp only [lists.Coordinator.deals_for_loop0_loop0.body, e, bind_tc_ok, deals_cap_eq, Copies.eq]
      step
      refine skip (by step*) fun _ => ?_
      step*
      simp only [GoodDeals] at hd ⊢
      grind
    · intro it it' d e hd
      simp only [lists.Coordinator.deals_for_loop0_loop0.body, e, bind_tc_ok]
      step*
  · intro it it' d e hd
    simp only [lists.Coordinator.deals_for_loop0.body, e, bind_tc_ok]
    step*
@[step] theorem pair_item_spec (j : Usize) (hj : j.val < 4) (h : GoodEnding B c.ending) :
    ending.Coordinator.pair_item c j ⦃ k => ∀ x ∈ k, ∃ l ∈ c.ending.repairing,
      x.val < ((c.dealt.items.val[l.val]!).val[j.val]!).val.length ⦄ := by
  unfold ending.Coordinator.pair_item ending.Coordinator.pair_item_loop
  split
  · simp
  rename_i l el
  have hl := h.repairing l el
  step as ⟨o, _⟩
  cases o
  · simp
  step
  refine Check.choose (fun _ => ?_) fun _ => by simp
  step as ⟨a, ea⟩
  step as ⟨v, ev⟩
  have ev' : ((c.dealt.items.val[l.val]!).val[j.val]!) = v := by simp_all
  subst ea ev
  refine turns _ (fun _ o => ∀ x ∈ o, ∃ l ∈ c.ending.repairing, x.val < ((c.dealt.items.val[l.val]!).val[j.val]!).val.length)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' o hk e ho
    replace hk := hk.trans_eq (vec_len_val _)
    simp only [ending.Coordinator.pair_item_loop.body, e, bind_tc_ok, arrays_eq]
    step*
  · intro it it' o e ho
    simp only [ending.Coordinator.pair_item_loop.body, e, bind_tc_ok]
    step*
@[step] theorem pair_list_spec (a b : Usize) (ha : a.val < 4) (hb : b.val < 4) (h : GoodDealt B c.dealt) :
    lists.Coordinator.pair_list c a b ⦃ l => ∀ x ∈ l, (toList x).Fits ∧ x.val ≠ [] ⦄ := by
  unfold lists.Coordinator.pair_list lists.Coordinator.pair_list_loop
  step as ⟨o, eo⟩
  step as ⟨p, ep⟩
  have ho := h.headers o (eo ▸ List.getElem_mem _)
  have hp := h.headers p (ep ▸ List.getElem_mem _)
  rcases o with _ | x; · simp
  rcases p with _ | y; · simp
  have hx := ho x rfl; have hy := hp y rfl
  have : x.from.val < 4 := hx.1
  have : y.from.val < 4 := hy.1
  have := parties
  step
  refine Check.choose (fun _ => by simp) fun _ => ?_
  step
  refine Check.choose (fun _ => by simp) fun _ => skip ?_ fun _ => ?_
  · refine spec_mono (turns _ (fun k n => n.val ≤ k) (fun _ => True) _ _ _ four_le (by simp) ?_ ?_) fun _ _ => trivial
    · intro k it it' n hk e hn
      have hk := lt_four hk
      simp only [lists.Coordinator.pair_list_loop.body, e, bind_tc_ok]
      step*
    · intro it it' n e hn
      simp only [lists.Coordinator.pair_list_loop.body, e, bind_tc_ok]
      step*
  · have e : ∀ s : Slice keygen.seeds.Header, (alloc.slice.Slice.into_vec s).val = s.val := fun _ => rfl
    simp only [faults]
    step*
    rintro z ⟨⟩
    simp_all [toList, Listed.Fits, Array.make]
@[step] theorem status_spec : Coordinator.status c ⦃ _ => True ⦄ := by
  unfold Coordinator.status
  split <;> simp
@[step] theorem goes_whole_spec (j : Usize) (a : Ask) (hj : j.val < 4) : Coordinator.goes_whole c j a ⦃ _ => True ⦄ := by
  unfold Coordinator.goes_whole
  refine skip (by cases a <;> simp) fun _ => skip (by step*) fun _ => skip (stage_eq _ _) fun _ => ?_
  step*

end Refine.StatelessKeygen.Coord
