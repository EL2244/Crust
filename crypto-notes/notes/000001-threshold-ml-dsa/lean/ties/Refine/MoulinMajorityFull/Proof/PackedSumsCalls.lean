import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.PackedSumsDefs
import Refine.MoulinMajorityFull.Proof.PackedSumsList
import Refine.MoulinMajorityFull.Proof.PackedSumsNat
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Finset

variable {lay : packed.sums.Layout} {ds ss : List ℕ} {dg wd ct : ℕ}

theorem pkUsizeBig : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

@[step] theorem layout_dealings_spec (h : SumsIs lay ds ss dg wd ct) :
    lay.dealings ⦃ r => r.val = dealingsN wd ct ⦄ := by
  unfold packed.sums.Layout.dealings
  split
  · rename_i hz
    have : wd = 0 := by rw [← h.width, hz]; rfl
    simp [dealingsN, this]
  · rename_i hz
    have hw : 0 < lay.width.val := by
      have : lay.width.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by simpa using e))
      omega
    step with Check.div_ceil_spec lay.count lay.width hw as ⟨r, hr⟩
    rw [hr, h.count, h.width]
    simp [dealingsN, show wd ≠ 0 by rw [← h.width]; omega]

theorem parties_len (h : SumsIs lay ds ss dg wd ct) : lay.parties.val.length = ss.length := by
  rw [← h.parties, List.length_map]

@[step] theorem layout_turns_spec (h : SumsIs lay ds ss dg wd ct) (hr : 0 < ss.length) (g0 : Usize) :
    lay.turns g0 ⦃ r => r.val = turnsN ss.length (dealingsN wd ct) g0.val ⦄ := by
  unfold packed.sums.Layout.turns
  step with layout_dealings_spec h as ⟨D, hD⟩
  split
  · rename_i hg
    simp [turnsN, show dealingsN wd ct ≤ g0.val by scalar_tac]
  · rename_i hg
    step as ⟨i, hi⟩
    have hr' : 0 < (alloc.vec.Vec.len lay.parties).val := by simp [parties_len h]; exact hr
    step with Check.div_ceil_spec i (alloc.vec.Vec.len lay.parties) hr' as ⟨q, hq⟩
    rw [hq, hi]
    simp [turnsN, parties_len h, show ¬ dealingsN wd ct ≤ g0.val by scalar_tac, hD]

@[step] theorem layout_served_spec (h : SumsIs lay ds ss dg wd ct) (g : Usize) (hg : g.val * wd ≤ Usize.max) :
    lay.served g ⦃ r => r.val = servedN wd ct g.val ⦄ := by
  unfold packed.sums.Layout.served
  have hw := h.width; have hc := h.count
  step as ⟨first, hf⟩
  split
  · rename_i hle
    simp [servedN, show ct ≤ g.val * wd by rw [← hc, ← hw, ← hf]; scalar_tac]
  · rename_i hle
    step as ⟨i, hi⟩
    split
    · rename_i hlt
      step as ⟨j, hj⟩
      rw [hj, servedN, if_neg (by rw [← hc, ← hw, ← hf]; scalar_tac), if_pos (by rw [← hc, ← hw, ← hf]; scalar_tac), hc, hf, hw]
    · rename_i hlt
      simp only [spec_ok]
      rw [servedN, if_neg (by rw [← hc, ← hw, ← hf]; scalar_tac), if_neg (by rw [← hc, ← hw, ← hf]; scalar_tac), hw]

@[step] theorem layout_count_spec (h : SumsIs lay ds ss dg wd ct) : packed.sums.Layout.impl.count lay ⦃ r => r.val = ct ⦄ := by
  unfold packed.sums.Layout.impl.count; simp [h.count]

@[step] theorem layout_receives_spec (h : SumsIs lay ds ss dg wd ct) (seat : U8) :
    lay.receives seat ⦃ b => b = decide (seat.val ∈ ss) ⦄ := by
  unfold packed.sums.Layout.receives
  refine spec_mono (sums_has_spec _ seat) ?_
  intro b hb
  rw [hb, decide_eq_decide, ← h.parties, val_mem]
  simp [alloc.vec.Vec.deref]

theorem layout_open_loop_spec (r at0 oc : Usize) (hr : 0 < r.val) (ha : at0.val < r.val) (hr2 : r.val ≤ 256)
    (it : core.ops.range.Range Usize) (out : alloc.vec.Vec Usize) (h1 : it.start.val ≤ it.end.val)
    (h3 : out.val.map (·.val) = (List.range it.start.val).filter (fun g => decide (turnPlace r.val at0.val g < oc.val))) :
    packed.sums.Layout.open_dealings_loop it out r at0 oc ⦃ v =>
      v.val.map (·.val) = (List.range it.end.val).filter (fun g => decide (turnPlace r.val at0.val g < oc.val)) ⦄ := by
  unfold packed.sums.Layout.open_dealings_loop
  refine loop.spec_decr_nat (fun x => it.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ it.end.val ∧ x.1.end = it.end ∧
      x.2.val.map (·.val) = (List.range x.1.start.val).filter (fun g => decide (turnPlace r.val at0.val g < oc.val)))
    _ _ _ ?_ ⟨h1, rfl, h3⟩
  rintro ⟨it', o⟩ ⟨a1, a2, a3⟩
  unfold packed.sums.Layout.open_dealings_loop.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨x, it'', hx, hs, he⟩
    subst hx
    simp only []
    have hr' : List.range (it'.start.val + 1) = List.range it'.start.val ++ [it'.start.val] := List.range_succ
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have ht : i3.val = turnPlace r.val at0.val it'.start.val := by
      rw [hi3, hi2, hi1, hi]; unfold turnPlace; rfl
    split
    · rename_i hlt3
      step as ⟨o', ho'⟩
      · have e := congrArg List.length a3
        simp only [List.length_map] at e
        have := List.length_filter_le (fun g => decide (turnPlace r.val at0.val g < oc.val)) (List.range it'.start.val)
        simp only [List.length_range] at this
        scalar_tac
      have hv3 : turnPlace r.val at0.val it'.start.val < oc.val := by rw [← ht]; scalar_tac
      refine ⟨by rw [a2] at hlt; omega, by rw [he, a2], ?_, by rw [a2] at hlt; omega⟩
      rw [ho', hs, hr', List.filter_append, List.map_append, a3]
      simp [hv3]
    · rename_i hlt3
      try simp only [spec_ok]
      refine ⟨by rw [a2] at hlt; omega, by rw [he, a2], ?_, by rw [a2] at hlt; omega⟩
      have hv3 : ¬ turnPlace r.val at0.val it'.start.val < oc.val := by rw [← ht]; scalar_tac
      rw [hs, hr', List.filter_append, a3]
      simp [hv3]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨x, it'', hx, hr'⟩
    subst hx
    simp only [spec_ok]
    rw [a3, show it'.start.val = it.end.val by rw [a2] at hlt; omega]

theorem parties_nodup (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct) : lay.parties.val.Nodup := by
  have := hf.ss_nodup; rw [← h.parties] at this; exact this.of_map _

theorem ss_small (hf : Fits ds ss wd ct) : ss.length ≤ 128 :=
  (List.subperm_of_subset hf.ss_nodup hf.ss_sub).length_le.trans hf.small.1

theorem idxOf_map_val (l : List U8) (a : U8) : (l.map (·.val)).idxOf a.val = l.idxOf a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases e : b = a
    · subst e; simp
    · have : b.val ≠ a.val := fun x => e (UScalar.eq_of_val_eq x)
      have h1 : (b.val == a.val) = false := by simpa using this
      have h2 : (b == a) = false := by simpa using e
      rw [h1, h2]

theorem sums_place_vec_spec (v : alloc.vec.Vec U8) (hl : v.val.Nodup) (seat : U8) :
    packed.sums.place (alloc.vec.Vec.deref v) seat ⦃ r => r.val = if seat ∈ v.val then v.val.idxOf seat else v.val.length ⦄ := by
  refine spec_mono (sums_place_spec _ (by rw [Check.deref_val]; exact hl) seat) ?_
  intro r hr
  rw [hr]
  simp [alloc.vec.Vec.deref]

@[step] theorem layout_open_dealings_spec (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct) (hdg : dg ≤ 255) (seat : U8) :
    lay.open_dealings seat ⦃ v => v.val.map (·.val) = openD ss dg (dealingsN wd ct) seat.val ⦄ := by
  unfold packed.sums.Layout.open_dealings
  have hn := parties_nodup h hf
  have hlen := parties_len h
  have h128 := ss_small hf
  step with sums_place_vec_spec lay.parties hn seat as ⟨a, ha⟩
  have hmem : seat ∈ lay.parties.val ↔ seat.val ∈ ss := by rw [← h.parties, val_mem]
  split
  · rename_i e
    have hnm : seat ∉ lay.parties.val := by
      intro hm
      have : a.val = lay.parties.val.length := by rw [e]; simp
      rw [if_pos hm] at ha
      have := List.idxOf_lt_length_iff.2 hm
      omega
    simp [openD, show seat.val ∉ ss from fun x => hnm (hmem.2 x), alloc.vec.Vec.new]
  · rename_i e
    have hm : seat ∈ lay.parties.val := by
      by_contra hm
      rw [if_neg hm] at ha
      exact e (UScalar.eq_of_val_eq (by rw [ha]; simp))
    have ha' : a.val = lay.parties.val.idxOf seat := by rw [ha, if_pos hm]
    have hal : a.val < ss.length := by rw [ha', ← hlen]; exact List.idxOf_lt_length_iff.2 hm
    have hdeg : lay.degree.val + 1 ≤ Usize.max := by rw [h.degree]; have := pkUsizeBig; omega
    step with sums_open_count_spec (alloc.vec.Vec.deref lay.parties) lay.degree hdeg as ⟨oc, hoc⟩
    step with layout_dealings_spec h as ⟨D, hD⟩
    refine spec_mono (layout_open_loop_spec (alloc.vec.Vec.len lay.parties) a oc (by simp; omega) (by simp; omega)
      (by simp; omega) _ _ (by simp) (by simp [alloc.vec.Vec.new])) ?_
    intro v hv
    rw [hv]
    simp only [openD, if_pos (hmem.1 hm), hD]
    congr 1; funext g
    rw [hoc, h.degree, ha', ← idxOf_map_val, h.parties]
    simp [hlen, alloc.vec.Vec.deref]

theorem dealingsN_mul_le (wd ct : ℕ) : dealingsN wd ct * wd < ct + wd ∨ wd = 0 := by
  unfold dealingsN
  by_cases hw : wd = 0
  · right; exact hw
  · left; simp only [hw, if_false, MoulinMajority.Check.ceilDiv]
    have := Nat.div_mul_le_self (ct + wd - 1) wd
    omega

theorem servedN_le (wd ct g : ℕ) : servedN wd ct g ≤ wd := by
  unfold servedN; split_ifs <;> omega

theorem openD_lt {ss : List ℕ} {dg D s g : ℕ} (hg : g ∈ openD ss dg D s) : g < D := by
  unfold openD at hg; split_ifs at hg
  · simp at hg; exact hg.1
  · simp at hg

theorem layout_sum_count_loop_spec (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct) (o : alloc.vec.Vec Usize)
    (Ls : List ℕ) (hL : o.val.map (·.val) = Ls) (hlt : ∀ g ∈ Ls, g < dealingsN wd ct) (hLl : Ls.length ≤ dealingsN wd ct)
    (it : core.ops.range.Range Usize)
    (total : Usize) (h1 : it.start.val ≤ o.val.length) (h2 : it.end.val = o.val.length)
    (h3 : total.val = ((Ls.take it.start.val).map (servedN wd ct)).sum) :
    packed.sums.Layout.sum_count_loop it lay o total ⦃ r => r.val = (Ls.map (servedN wd ct)).sum ⦄ := by
  have hsm := hf.small
  have hDw := dealingsN_mul_le wd ct
  have hbig := pkUsizeBig
  have hlen : Ls.length = o.val.length := by rw [← hL, List.length_map]
  have key : ∀ l : List ℕ, (l.map (servedN wd ct)).sum ≤ l.length * wd := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := servedN_le wd ct a; nlinarith [ih]
  have hsum : ∀ n, ((Ls.take n).map (servedN wd ct)).sum ≤ n * wd := fun n =>
    (key _).trans (Nat.mul_le_mul_right _ (List.length_take_le n Ls))
  unfold packed.sums.Layout.sum_count_loop
  refine loop.spec_decr_nat (fun x => o.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ o.val.length ∧ x.1.end.val = o.val.length ∧
      x.2.val = ((Ls.take x.1.start.val).map (servedN wd ct)).sum) _ _ _ ?_ ⟨h1, h2, h3⟩
  rintro ⟨it', tot⟩ ⟨a1, a2, a3⟩
  unfold packed.sums.Layout.sum_count_loop.body
  dsimp only at *
  by_cases hl : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hl as ⟨x, it'', hx, hs, he⟩
    subst hx
    simp only []
    have hl' : it'.start.val < Ls.length := by omega
    step as ⟨g, hg⟩
    have hgv : g.val = Ls[it'.start.val] := by simp only [← hL, List.getElem_map, hg]
    have hgD : g.val < dealingsN wd ct := by rw [hgv]; exact hlt _ (List.getElem_mem hl')
    have hgw : g.val * wd ≤ Usize.max := by
      have : g.val * wd ≤ dealingsN wd ct * wd := Nat.mul_le_mul_right _ hgD.le
      rcases hDw with hDw | hDw
      · omega
      · simp [hDw]
    step with layout_served_spec h g hgw as ⟨s, hs'⟩
    have hs'' : s.val ≤ wd := by rw [hs']; exact servedN_le _ _ _
    have hnb := hsum it'.start.val
    step as ⟨tot', ht'⟩
    · have : (it'.start.val + 1) * wd ≤ dealingsN wd ct * wd := Nat.mul_le_mul_right _ (by omega)
      have e : (it'.start.val + 1) * wd = it'.start.val * wd + wd := by ring
      rcases hDw with hDw | hDw
      · rw [a3]; omega
      · rw [a3]; subst hDw; rw [Nat.mul_zero] at hnb; omega
    refine ⟨by omega, by rw [he]; omega, ?_, by omega⟩
    rw [ht', a3, hs', hs, hgv, List.map_take, List.map_take, List.take_add_one, List.getElem?_map,
      List.getElem?_eq_getElem hl']
    simp
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨x, it'', hx, hr'⟩
    subst hx
    simp only [spec_ok]
    rw [a3, show it'.start.val = Ls.length by omega, List.take_length]

@[step] theorem layout_sum_count_spec (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct) (hdg : dg ≤ 255) (seat : U8) :
    lay.sum_count seat ⦃ r => r.val = ((openD ss dg (dealingsN wd ct) seat.val).map (servedN wd ct)).sum ⦄ := by
  unfold packed.sums.Layout.sum_count
  step with layout_open_dealings_spec h hf hdg seat as ⟨o, ho⟩
  refine layout_sum_count_loop_spec h hf o _ ho (fun g hg => openD_lt hg) ?_ _ _ (by simp) (by simp) (by simp)
  unfold openD; split_ifs
  · exact (List.length_filter_le _ _).trans (by simp)
  · simp

end Refine.MoulinMajorityFull.Packed
