import Refine.MoulinMajorityFull.Proof.DealAdd
open Common Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext]

section
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

def readVals (b : ℕ) (y : Bytes) : List (ZMod m) := (Bits.taken b (8 * y.length / b) y).map Nat.cast

omit X in
theorem deal_copy_values_spec (L : Laws I m) {b : U32} (hB : I.BITS = ok b) (hb : b.val ≤ 64) (h0 : 0 < b.val)
    (into : Slice F) (bytes : Slice U8) (fits : 8 * bytes.val.length + 64 ≤ Usize.max)
    (hn : into.val.length ≤ 8 * bytes.val.length / b.val) :
    engine.deal.copy_values I into bytes ⦃ r => r.val.length = into.val.length ∧ Goods L r.val ∧
      r.val.map L.val = (readVals b.val (Rust.bytes bytes.val) : List (ZMod m)).take into.val.length ⦄ := by
  unfold engine.deal.copy_values
  step with Bits.read_values_spec L hB hb h0 bytes fits as ⟨v, hv1, hv2⟩
  have hvl : v.val.length = 8 * bytes.val.length / b.val := by
    have := congrArg List.length hv2; simpa [Bits.taken] using this
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨s, hs, hsl⟩
  step as ⟨r, hr⟩
  subst hr
  have hlen : (↑into.len : ℕ) = into.val.length := by simp
  rw [hlen] at hs
  refine ⟨by rw [hs]; simp [List.slice]; omega, fun y hy => ?_, ?_⟩
  · rw [hs] at hy; simp only [List.slice, List.drop_zero, Nat.sub_zero] at hy; exact hv1 _ (List.mem_of_mem_take hy)
  · rw [hs]; simp only [List.slice, List.drop_zero, Nat.sub_zero, List.map_take, hv2, readVals]
    simp [Rust.bytes]

def sentBefore (me : ℕ) (deals : ℕ → Bool) (k : ℕ) : ℕ := ((List.range k).filter fun k' => k' ≠ me ∧ deals k').length

def receivedBytes (me : ℕ) (deals : ℕ → Bool) (size start length : ℕ) (got : Bytes) (k : ℕ) : Bytes :=
  (((got.drop (size * sentBefore me deals k)).drop start).take length)

def heldRow (L : Laws I m) (b : ℕ) (me : ℕ) (deals : ℕ → Bool) (size start length : ℕ) (got : Bytes)
    (own : List F) (k g : ℕ) : ZMod m :=
  if k = me then (own.map L.val).getD g 0
  else if deals k then (readVals b (receivedBytes me deals size start length got k) : List (ZMod m)).getD g 0 else 0

def pairsBelow (me p : ℕ) (c : ℕ → Bool) : List (List ℕ) := ((List.range p).filter fun k => c k).map fun k => [k, me]
def startsBelow (count p : ℕ) (c : ℕ → Bool) : List ℕ := ((List.range p).filter fun k => c k).map (count * ·)

def HeldAt (L : Laws I m) (b count D me : ℕ) (deals : ℕ → Bool) (size start length : ℕ) (got : Bytes)
    (own : List F) (p : ℕ)
    (st : secret.Secret (alloc.vec.Vec F) × alloc.vec.Vec (Array Usize 2#usize) × alloc.vec.Vec Usize ×
      alloc.vec.Vec (Array Usize 2#usize) × alloc.vec.Vec Usize) : Prop :=
  let held : alloc.vec.Vec F := st.1
  held.val.length = count * D ∧ Goods L held.val ∧
  (∀ k < D, ∀ g < count, (held.val.map L.val).getD (count * k + g) 0 =
    if k < p then heldRow L b me deals size start length got own k g else 0) ∧
  st.2.1.val.map (fun a => a.val.map (·.val)) = pairsBelow me p (fun k => k ≠ me ∧ !deals k) ∧
  st.2.2.1.val.map (·.val) = startsBelow count p (fun k => k ≠ me ∧ !deals k) ∧
  st.2.2.2.1.val.map (fun a => a.val.map (·.val)) = pairsBelow me p (fun k => k ≠ me ∧ deals k) ∧
  st.2.2.2.2.val.map (·.val) = startsBelow count p (fun k => k ≠ me ∧ deals k)

omit X [Fact m.Prime] in
theorem pts_getD_map_setSlice {α β : Type} (f : α → β) (z : β) (l s : List α) (a j : ℕ)
    (h : a + s.length ≤ l.length) : ((l.setSlice! a s).map f).getD j z =
      if a ≤ j ∧ j < a + s.length then (s.map f).getD (j - a) z else (l.map f).getD j z := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hj : j < l.length
  · have hj' : j < (l.setSlice! a s).length := by rw [List.length_setSlice!]; exact hj
    rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj]
    split_ifs with hm
    · rw [List.getElem_setSlice!_middle l s a j ⟨hm.1, by omega, hj⟩,
        List.getElem?_eq_getElem (show j - a < s.length by omega)]
    · by_cases hlt : j < a
      · rw [List.getElem_setSlice!_prefix l s a j ⟨hlt, hj⟩]
      · rw [List.getElem_setSlice!_suffix l s a j ⟨by omega, hj⟩]
  · rw [List.getElem?_eq_none (by rw [List.length_setSlice!]; omega), List.getElem?_eq_none (l := l) (by omega)]
    split_ifs with hm
    · omega
    · rfl

omit X [Fact m.Prime] in
theorem pts_vec_setSlice_val {α : Type} (v : alloc.vec.Vec α) (a : ℕ) (s : List α) :
    (v.setSlice! a s).val = v.val.setSlice! a s := by
  simp [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val]

omit X [Fact m.Prime] in
theorem pts_mem_setSlice {α : Type} (l s : List α) (a : ℕ) (y : α) (h : y ∈ l.setSlice! a s) : y ∈ l ∨ y ∈ s := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 h
  rw [List.length_setSlice!] at hj
  by_cases h1 : j < a
  · exact .inl (e ▸ (List.getElem_setSlice!_prefix l s a j ⟨h1, hj⟩).symm ▸ List.getElem_mem hj)
  · by_cases h2 : j - a < s.length
    · exact .inr (e ▸ (List.getElem_setSlice!_middle l s a j ⟨by omega, h2, hj⟩).symm ▸ List.getElem_mem h2)
    · exact .inl (e ▸ (List.getElem_setSlice!_suffix l s a j ⟨by omega, hj⟩).symm ▸ List.getElem_mem hj)

omit X [Fact m.Prime] in
theorem pts_pairsBelow_succ (me p : ℕ) (c : ℕ → Bool) :
    pairsBelow me (p + 1) c = pairsBelow me p c ++ (if c p then [[p, me]] else []) := by
  unfold pairsBelow; rw [List.range_succ, List.filter_append]; split <;> simp [*]

omit X [Fact m.Prime] in
theorem pts_startsBelow_succ (count p : ℕ) (c : ℕ → Bool) :
    startsBelow count (p + 1) c = startsBelow count p c ++ (if c p then [count * p] else []) := by
  unfold startsBelow; rw [List.range_succ, List.filter_append]; split <;> simp [*]

omit X [Fact m.Prime] in
theorem pts_getD_setRow {α β : Type} (f : α → β) (z : β) (l s : List α) (count i k g : ℕ) (hs : s.length = count)
    (hl : count * i + count ≤ l.length) (hg : g < count) :
    ((l.setSlice! (count * i) s).map f).getD (count * k + g) z =
      if k = i then (s.map f).getD g z else (l.map f).getD (count * k + g) z := by
  rw [pts_getD_map_setSlice f z l s _ _ (by omega), hs]
  by_cases hk : k = i
  · subst hk; simp [hg]
  · rw [if_neg hk, if_neg]
    intro ⟨h1, h2⟩
    rcases Nat.lt_or_gt_of_ne hk with h | h
    · have : count * (k + 1) ≤ count * i := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this; omega
    · have : count * (i + 1) ≤ count * k := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this; omega

theorem deal_points_loop0_spec (L : Laws I m) {b : U32} (hB : I.BITS = ok b) (hb : b.val ≤ 64) (h0 : 0 < b.val)
    (d : engine.deal.Deal) (x : link.Link) (own : secret.Secret (alloc.vec.Vec F)) (got : Slice U8) (cr : quorum.Quorum)
    (count size start length D : Usize) (deals : ℕ → Bool)
    (hdeals : ∀ k : Usize, k.val < D.val → k ≠ x.place → cr.deals d.«to» k x.place ⦃ r => r = deals k.val ⦄)
    (hcD : count.val * D.val ≤ Usize.max)
    (hown : x.place.val < D.val → own.val.length = count.val ∧ Goods L own.val)
    (hgot : ∀ k < D.val, k ≠ x.place.val → deals k →
      size.val * sentBefore x.place.val deals k + start.val + length.val ≤ got.val.length)
    (hfits : 8 * length.val + 64 ≤ Usize.max) (hread : count.val ≤ 8 * length.val / b.val)
    (held0 : secret.Secret (alloc.vec.Vec F)) (hh : (show alloc.vec.Vec F from held0).val.length = count.val * D.val)
    (hz : ∀ y ∈ (show alloc.vec.Vec F from held0).val, L.good y ∧ L.val y = 0) :
    engine.deal.Deal.points_loop0 I d x ⟨0#usize, D⟩ own got cr count size start length 0#usize held0
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ st =>
      HeldAt L b.val count.val D.val x.place.val deals size.val start.val length.val (Rust.bytes got.val)
        (show alloc.vec.Vec F from own).val D.val st ⦄ := by
  unfold engine.deal.Deal.points_loop0
  refine Turns.span_loop _ (HeldAt L b.val count.val D.val x.place.val deals size.val start.val length.val (Rust.bytes got.val)
    (show alloc.vec.Vec F from own).val) _ 0#usize D _ (by simp) ?_ ?_ ?_
  ·
    refine ⟨hh, fun y hy => (hz y hy).1, fun k hk g hg => ?_, by simp [pairsBelow, alloc.vec.Vec.new],
      by simp [startsBelow, alloc.vec.Vec.new], by simp [pairsBelow, alloc.vec.Vec.new], by simp [startsBelow, alloc.vec.Vec.new]⟩
    have hi : count.val * k + g < (show alloc.vec.Vec F from held0).val.length := by
      rw [hh]; have : count.val * (k + 1) ≤ count.val * D.val := Nat.mul_le_mul_left _ hk; rw [Nat.mul_succ] at this; omega
    simp only [show ¬ (k < (0#usize).val) by simp, if_false, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact (hz _ (List.getElem_mem hi)).2
  · intro i it it' st hi en J
    obtain ⟨held, seeded, seeded_at, sent, sent_at⟩ := st
    obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := J
    simp only [engine.deal.Deal.points_loop0.body, en, bind_tc_ok]
    have hle : count.val * i.val + count.val ≤ count.val * D.val := by
      have := Nat.mul_le_mul_left count.val (show i.val + 1 ≤ D.val by omega); rw [Nat.mul_succ] at this; exact this
    step as ⟨i2, hi2⟩
    step as ⟨at', hat⟩
    split
    · rename_i heq
      have hpl : x.place.val < D.val := heq ▸ hi
      obtain ⟨ol, og⟩ := hown hpl
      step as ⟨v, back, hv, hback⟩
      step as ⟨i3, hi3⟩
      step as ⟨s, back2, hs1, hs2, hs3⟩
      step as ⟨v1, hv1⟩
      step as ⟨s2, hs2'⟩
      · rw [hs2, hi3, hv1]; simp [alloc.vec.Vec.deref, ol]
      have hat' : at'.val = count.val * i.val := by rw [hat, hi2, Nat.sub_zero]
      have hs2v : s2.val = (show alloc.vec.Vec F from own).val := by rw [hs2', hv1]; simp [alloc.vec.Vec.deref]
      refine ⟨_, rfl, ?_⟩
      dsimp only at j1 j2 j3 j4 j5 j6 j7
      simp only [HeldAt]
      rw [hback, hs3, hv, hs2v]
      dsimp only
      have hil : count.val * i.val + count.val ≤ (show alloc.vec.Vec F from held).val.length := by rw [j1]; exact hle
      refine ⟨by rw [pts_vec_setSlice_val, List.length_setSlice!, j1], ?_, fun k hk g hg => ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        rw [pts_vec_setSlice_val] at hy
        rcases pts_mem_setSlice _ _ _ _ hy with h | h
        · exact j2 y h
        · exact og y h
      · rw [pts_vec_setSlice_val, hat',
          pts_getD_setRow L.val 0 _ _ _ _ _ _ ol hil hg, j3 k hk g hg]
        by_cases hki : k = i.val
        · subst hki; simp [heldRow, heq]
        · rw [if_neg hki]; split_ifs <;> first | rfl | omega
      · rw [pts_pairsBelow_succ, j4]; simp [heq]
      · rw [pts_startsBelow_succ, j5]; simp [heq]
      · rw [pts_pairsBelow_succ, j6]; simp [heq]
      · rw [pts_startsBelow_succ, j7]; simp [heq]
    · rename_i hne
      step with hdeals i hi hne as ⟨r, hr⟩
      split
      · rename_i hdt
        have hdi : deals i.val = true := by rw [← hr]; simpa using hdt
        have hne' : i.val ≠ x.place.val := fun e => hne (by scalar_tac)
        dsimp only at j1 j2 j3 j4 j5 j6 j7
        have hsent : sent.val.length = sentBefore x.place.val deals i.val := by
          have e := congrArg List.length j6; simp only [List.length_map, pairsBelow] at e
          rw [e]; simp [sentBefore]
        have hsal : sent_at.val.length ≤ i.val := by
          have e := congrArg List.length j7; simp only [List.length_map, startsBelow] at e
          rw [e]; exact (List.length_filter_le _ _).trans (by simp)
        have hg := hgot i.val hi hne' hdi
        rw [← hsent] at hg
        have hat' : at'.val = count.val * i.val := by rw [hat, hi2, Nat.sub_zero]
        step as ⟨v, back, hv, hback⟩
        step as ⟨i3, hi3⟩
        step as ⟨s, back2, hs1, hs2, hs3⟩
        have hgl : got.val.length ≤ Usize.max := by scalar_tac
        have hmul : size.val * sent.val.length ≤ Usize.max := by omega
        step as ⟨i5, hi5⟩
        step as ⟨s1, hs1'⟩
        have hsl5 : i5.val = size.val * sent.val.length := by rw [hi5]; simp
        have hl1 : start.val ≤ s1.val.length := by rw [hs1', List.length_drop]; omega
        step as ⟨s2, hs2'⟩
        have hl2 : length.val ≤ s2.val.length := by rw [hs2', List.length_drop, hs1', List.length_drop]; omega
        step as ⟨s3, hs3'⟩
        have hs3l : s3.val.length = length.val := by rw [hs3']; simp [List.slice]; omega
        have hsl : s.val.length = count.val := by rw [hs1]; simp [List.slice, hi3, hat']; rw [hv]; omega
        step with deal_copy_values_spec L hB hb h0 s s3 (by rw [hs3l]; omega) (by rw [hs3l, hsl]; exact hread) as ⟨s4, h4a, h4b, h4c⟩
        have hsnl : sent.val.length ≤ i.val := by
          rw [hsent, sentBefore]; exact (List.length_filter_le _ _).trans (by simp)
        step with alloc.vec.Vec.push_spec sent _ (by scalar_tac) as ⟨sn, hsn⟩
        step with alloc.vec.Vec.push_spec sent_at _ (by scalar_tac) as ⟨sa, hsa⟩
        have hvb : Rust.bytes s3.val = receivedBytes x.place.val deals size.val start.val length.val (Rust.bytes got.val) i.val := by
          rw [hs3', hs2', hs1', hsl5, hsent]
          simp [receivedBytes, Rust.bytes, List.slice, List.map_take, List.map_drop]
        have hil : count.val * i.val + count.val ≤ (show alloc.vec.Vec F from held).val.length := by rw [j1]; exact hle
        refine ⟨_, rfl, ?_, ?_, fun k hk g hg => ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hback, hs3, hv, pts_vec_setSlice_val, List.length_setSlice!, j1]
        · dsimp only; rw [hback, hs3, hv, pts_vec_setSlice_val]
          intro y hy
          rcases pts_mem_setSlice _ _ _ _ hy with h | h
          · exact j2 y h
          · exact h4b y h
        · dsimp only; rw [hback, hs3, hv, pts_vec_setSlice_val, hat',
            pts_getD_setRow L.val 0 _ _ _ _ _ _ (by rw [h4a, hsl]) hil hg, j3 k hk g hg]
          by_cases hki : k = i.val
          · subst hki
            rw [if_pos rfl, h4c, hsl, hvb]
            simp only [heldRow, hne', if_false, hdi, if_true]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hg]
            rw [if_pos (by omega)]
          · rw [if_neg hki]; split_ifs <;> first | rfl | omega
        · rw [pts_pairsBelow_succ, j4]; simp [hdi]
        · rw [pts_startsBelow_succ, j5]; simp [hdi]
        · rw [hsn, pts_pairsBelow_succ, List.map_append, j6]; simp [hne', hdi, Array.make]
        · rw [hsa, pts_startsBelow_succ, List.map_append, j7]; simp [hne', hdi, hat']
      · rename_i hdt
        have hdi : deals i.val = false := by rw [← hr]; simpa using hdt
        have hne' : i.val ≠ x.place.val := fun e => hne (by scalar_tac)
        dsimp only at j1 j2 j3 j4 j5 j6 j7
        have hsl : seeded.val.length ≤ i.val := by
          have e := congrArg List.length j4; simp only [List.length_map, pairsBelow] at e
          rw [e]; exact (List.length_filter_le _ _).trans (by simp)
        have hsal : seeded_at.val.length ≤ i.val := by
          have e := congrArg List.length j5; simp only [List.length_map, startsBelow] at e
          rw [e]; exact (List.length_filter_le _ _).trans (by simp)
        step with alloc.vec.Vec.push_spec seeded _ (by scalar_tac) as ⟨sd, hsd⟩
        step with alloc.vec.Vec.push_spec seeded_at _ (by scalar_tac) as ⟨sa, hsa⟩
        refine ⟨_, rfl, j1, j2, fun k hk g hg => ?_, ?_, ?_, ?_, ?_⟩
        · rw [j3 k hk g hg]
          by_cases hki : k = i.val
          · subst hki; simp [heldRow, hne', hdi]
          · split_ifs <;> first | rfl | omega
        · rw [hsd, pts_pairsBelow_succ, List.map_append, j4]; simp [hne', hdi, Array.make]
        · rw [hsa, pts_startsBelow_succ, List.map_append, j5]; simp [hne', hdi, hat, hi2]
        · rw [pts_pairsBelow_succ, j6]; simp [hdi]
        · rw [pts_startsBelow_succ, j7]; simp [hdi]
  · intro it it' st en J
    simp only [engine.deal.Deal.points_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J⟩

end
end Refine.MoulinMajorityFull
