import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Rust.MoulinMajorityFull.Funs.PackedDeal
open Common Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority Refine.MoulinMajorityFull
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem pk_streams_inner {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) {b : Bool} {m : ℕ} {label : Str} {w : String} (hw : Spells label w)
    (pairs : Slice (Array Usize 2#usize)) (hp : ∀ a ∈ pairs.val, DealPairOk H x a) (nm : Slice U8)
    (mo : Array U8 8#usize) (hnm : [bytes nm.val, bytes mo.val] = dealMore b (m == q)) (count : Usize)
    (first last : Usize) (hfl : first.val ≤ last.val) (hlast : last.val ≤ pairs.val.length)
    (hbig : count.val * pairs.val.length ≤ Usize.max)
    (st0 : alloc.vec.Vec hash.Stream) (h0 : st0.val = []) (sl0 : alloc.vec.Vec Usize) (h0' : sl0.val = []) :
    packed.deal.streams_loop0_loop0 ⟨first, last⟩ x label nm pairs count mo first st0 sl0 ⦃ r =>
      r.1.val.length = last.val - first.val ∧ r.2.val.length = last.val - first.val ∧
      (∀ l (h : l < r.1.val.length), Opens r.1.val[l] (dealPairStream H w b m pairs.val (first.val + l))) ∧
      ∀ l < last.val - first.val, (r.2.val[l]!).val = count.val * l ⦄ := by
  unfold packed.deal.streams_loop0_loop0
  refine span_loop _ (fun k (st : alloc.vec.Vec hash.Stream × alloc.vec.Vec Usize) => first.val ≤ k ∧
      st.1.val.length = k - first.val ∧ st.2.val.length = k - first.val ∧
      (∀ l (h : l < st.1.val.length), Opens st.1.val[l] (dealPairStream H w b m pairs.val (first.val + l))) ∧
      ∀ l < k - first.val, (st.2.val[l]!).val = count.val * l) _ _ _ _ hfl
    ⟨le_refl _, by simp [h0], by simp [h0'], fun l h => by simp [h0] at h, fun l h => by omega⟩ ?_ ?_
  · rintro i it it' ⟨st, sl⟩ hi en ⟨I0, I1, I2, I3, I4⟩
    simp only [packed.deal.streams_loop0_loop0.body, en, bind_tc_ok]
    have hil : i.val < pairs.val.length := by omega
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp _ (List.getElem_mem hil)
    step as ⟨a, ha⟩
    step as ⟨i0, hi0⟩
    step as ⟨a1, ha1⟩
    step as ⟨i1, hi1⟩
    have e0 : i0.val = ((pairs.val[i.val]).val.getD 0 0#usize).val := by
      rw [hi0, ha]; simp [List.getD_eq_getElem?_getD]
    have e1 : i1.val = ((pairs.val[i.val]).val.getD 1 0#usize).val := by
      rw [hi1, ha1]; simp [List.getD_eq_getElem?_getD]
    step as ⟨s1, hs1⟩
    step with link.Link.stream_of_two_spec f hx hl hn hw i0 i1 nm s1
      (by rw [e0]; exact p1) (by rw [e1]; exact p2)
      (by rw [e0, e1]; exact p4) (by rw [e0, e1]; exact p5) (by rw [e0, e1]; exact p6) as ⟨u, hu⟩
    step as ⟨st', est⟩
    step as ⟨d, hd⟩
    have hcd : count.val * d.val ≤ Usize.max := by
      rw [hd]; exact (Nat.mul_le_mul_left _ (by omega)).trans hbig
    step as ⟨c, hc⟩
    step as ⟨sl', esl⟩
    refine ⟨_, rfl, by omega, ?_, ?_, ?_, ?_⟩
    · rw [est, List.length_append, I1]; simp; omega
    · rw [esl, List.length_append, I2]; simp; omega
    · intro l hl
      by_cases e : l < st.val.length
      · simp only [est, List.getElem_append_left e]; exact I3 l e
      · have el : l = st.val.length := by rw [est] at hl; simp at hl; omega
        have ei : first.val + l = i.val := by rw [el, I1]; omega
        simp only [est, el, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
        rw [← el, ei]
        have hs : s1.val = mo.val := by rw [hs1]; simp [Array.to_slice]
        rw [hs, hnm] at hu
        unfold dealPairStream
        rw [List.getD_eq_getElem _ _ hil, ← e0, ← e1]
        exact hu
    · intro l hl
      have hsl : sl.val.length = i.val - first.val := I2
      by_cases e : l < sl.val.length
      · rw [esl, List.getElem!_eq_getElem?_getD, List.getElem?_append_left e, ← List.getElem!_eq_getElem?_getD]
        exact I4 l (hsl ▸ e)
      · have el : l = sl.val.length := by rw [hsl] at e ⊢; omega
        rw [esl, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), el, Nat.sub_self]
        simp [hc, hd, I2]
  · rintro it it' ⟨st, sl⟩ en ⟨I0, I1, I2, I3, I4⟩
    simp only [packed.deal.streams_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I1, I2, I3, I4⟩

def rowStarts (count n : ℕ) : List ℕ := (List.range n).map (count * ·)

omit X in
theorem rowStarts_getD {count n k : ℕ} (hk : k < n) : (rowStarts count n).getD k 0 = count * k := by
  simp [rowStarts, List.getD_eq_getElem?_getD, hk]

theorem group_window {m : ℕ} (H : Here G) (w : String) (b : Bool) (pairs : List (Array Usize 2#usize)) (count fi n j : ℕ)
    (hn : fi + n ≤ pairs.length) (g : ℕ → MoulinMajority.Stream) (hg : ∀ l < n, g l = dealPairStream H w b m pairs (fi + l)) :
    drawnAt m n count g (fun l => count * l) (fun _ => true) j =
      ∑ k ∈ Ico fi (fi + n), dealTerm m H w b pairs (rowStarts count pairs.length) count true k (count * fi + j) := by
  rw [Finset.sum_Ico_eq_sum_range, show fi + n - fi = n by omega, drawnAt]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  simp only [dealTerm, rowStarts_getD (show fi + l < pairs.length by omega), hg l hl', if_true, one_mul]
  have e1 : (count * l ≤ j ∧ j < count * l + count) ↔ (count * (fi + l) ≤ count * fi + j ∧ count * fi + j < count * (fi + l) + count) := by
    rw [Nat.mul_add]; omega
  by_cases h : count * l ≤ j ∧ j < count * l + count
  · rw [if_pos h, if_pos (e1.1 h)]; congr 2; rw [Nat.mul_add]; omega
  · rw [if_neg h, if_neg (fun h' => h (e1.2 h'))]

theorem group_outside {m : ℕ} (H : Here G) (w : String) (b : Bool) (pairs : List (Array Usize 2#usize)) (count fi n i : ℕ)
    (hn : fi + n ≤ pairs.length) (hi : i < count * fi ∨ count * (fi + n) ≤ i) :
    ∑ k ∈ Ico fi (fi + n), dealTerm m H w b pairs (rowStarts count pairs.length) count true k i = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
  simp only [dealTerm, rowStarts_getD (show k < pairs.length by omega)]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have a := Nat.mul_le_mul_left count hk1
  have c := Nat.mul_le_mul_left count (show k + 1 ≤ fi + n by omega)
  rw [Nat.mul_add, Nat.mul_one] at c
  omega

omit X in
theorem setSlice_getD {F : Type} {m : ℕ} (val : F → ZMod m) (l s : List F) (a i : ℕ) (hi : i < l.length) :
    ((l.setSlice! a s).map val).getD i 0 =
      if a ≤ i ∧ i - a < s.length then (s.map val).getD (i - a) 0 else (l.map val).getD i 0 := by
  have hl : i < (l.setSlice! a s).length := by rw [List.length_setSlice!]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
  split
  · rename_i h
    rw [List.getElem_setSlice!_middle l s a i ⟨h.1, h.2, hi⟩, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h.2]
  · rename_i h
    rw [List.getElem_setSlice!_same l s a i ⟨by omega, hi⟩, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi]

omit X in
theorem slice_getD {F : Type} {m : ℕ} (val : F → ZMod m) (l : List F) (a e j : ℕ) (_he : e ≤ l.length) (hj : j < e - a) :
    ((l.slice a e).map val).getD j 0 = (l.map val).getD (a + j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
  congr 2
  simp only [List.slice, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]

theorem pk_streams_outer {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m)
    (hwid : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6) {H : Here G} {x : link.Link} {s : Stage}
    (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0) {b : Bool}
    {label : Str} {w : String} (hw : Spells label w) (pairs : Slice (Array Usize 2#usize))
    (hp : ∀ a ∈ pairs.val, DealPairOk H x a) (nm : Slice U8) (mo : Array U8 8#usize)
    (hnm : [bytes nm.val, bytes mo.val] = dealMore b (m == q)) (count : Usize) (hc : count.val ≤ 2 ^ 21)
    (hbig : count.val * pairs.val.length ≤ Usize.max)
    (hu : ∀ k < pairs.val.length, (dealPairStream H w b m pairs.val k).Unspent' m 0 count.val)
    (into : secret.Secret (alloc.vec.Vec F)) (first : Usize) (hf : first.val ≤ pairs.val.length)
    (hlen : into.val.length = count.val * pairs.val.length) (hg : Goods L into.val)
    (hv : ∀ i < count.val * pairs.val.length, (into.val.map L.val).getD i 0 =
      ∑ k ∈ range first.val, dealTerm m H w b pairs.val (rowStarts count.val pairs.val.length) count.val true k i) :
    packed.deal.streams_loop0 I x label nm pairs count mo into first ⦃ r =>
      r.val.length = count.val * pairs.val.length ∧ Goods L r.val ∧ ∀ i < count.val * pairs.val.length,
        (r.val.map L.val).getD i 0 =
          ∑ k ∈ range pairs.val.length, dealTerm m H w b pairs.val (rowStarts count.val pairs.val.length) count.val true k i ⦄ := by
  unfold packed.deal.streams_loop0
  refine loop.spec_decr_nat (fun y => pairs.val.length - y.2.val) (fun y => y.2.val ≤ pairs.val.length ∧
    y.1.val.length = count.val * pairs.val.length ∧ Goods L y.1.val ∧ ∀ i < count.val * pairs.val.length,
      (y.1.val.map L.val).getD i 0 =
        ∑ k ∈ range y.2.val, dealTerm m H w b pairs.val (rowStarts count.val pairs.val.length) count.val true k i) _ _ _ ?_
    ⟨hf, hlen, hg, hv⟩
  rintro ⟨vs, fi⟩ ⟨a1, a2, a3, a4⟩
  unfold packed.deal.streams_loop0.body
  dsimp only at *
  split
  · rename_i lt
    step as ⟨i2, hi2⟩
    obtain ⟨last, hl1, hl2⟩ : ∃ last : Usize, (if i2 < 4#usize then ok (Slice.len pairs) else fi + 4#usize) = ok last ∧
        last.val = min pairs.val.length (fi.val + 4) := by
      split
      · exact ⟨_, rfl, by simp only [Slice.len_val]; scalar_tac⟩
      · obtain ⟨z, hz, hzv⟩ := spec_imp_exists (UScalar.add_spec (x := fi) (y := 4#usize) (by scalar_tac))
        exact ⟨z, hz, by scalar_tac⟩
    simp only [hl1, bind_tc_ok]
    have hlt2 : fi.val < last.val := by rw [hl2]; exact lt_min (by scalar_tac) (by omega)
    have hle2 : last.val ≤ pairs.val.length := by rw [hl2]; exact min_le_left _ _
    have hlast4 : last.val - fi.val ≤ 4 := by rw [hl2]; omega
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have ew : (alloc.vec.Vec.with_capacity hash.Stream i3).val = [] := by simp [alloc.vec.Vec.with_capacity]
    have ew' : (alloc.vec.Vec.with_capacity Usize i4).val = [] := by simp [alloc.vec.Vec.with_capacity]
    step with pk_streams_inner f hx hl hn hw pairs hp nm mo hnm count fi last (by omega) hle2 hbig _ ew _ ew'
      as ⟨ss, sl, h1, h2, h3, h4⟩
    simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    have hcl : count.val * last.val ≤ count.val * pairs.val.length := Nat.mul_le_mul_left _ hle2
    have hcf : count.val * fi.val ≤ count.val * last.val := Nat.mul_le_mul_left _ (by omega)
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step with alloc.vec.Vec.index_mut_Range_spec vs ⟨i5, i6⟩ (by scalar_tac) (by simp; scalar_tac)
      as ⟨sw, back, hsw1, hsw2, hsw3⟩
    step as ⟨i7, hi7⟩
    step as ⟨s2, hs2⟩
    have hs2l : s2.val.length = last.val - fi.val := by
      rw [hs2]; simp [Array.repeat, Array.to_slice]; omega
    have hall : ∀ y ∈ s2.val, y = true := by
      intro y hy; rw [hs2] at hy; simpa [Array.repeat, Array.to_slice] using List.mem_of_mem_take hy
    have hs2t : ∀ l < last.val - fi.val, s2.val[l]! = true := by
      intro l hl
      apply hall
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    have hswl : sw.val.length = count.val * (last.val - fi.val) := by
      have := hsw2; simp only [Slice.length] at this; rw [this, hi6, hi5, Nat.mul_sub]
    have hgood : ∀ y ∈ sw.val, L.good y := by
      intro y hy; rw [hsw1] at hy; exact a3 y (List.mem_of_mem_drop (List.mem_of_mem_take (by
        simpa [List.slice] using hy)))
    have hsl : (alloc.vec.Vec.deref sl).val = sl.val := by simp [alloc.vec.Vec.deref]
    step with draws_into_spec L hwid ss count sw (alloc.vec.Vec.deref sl) s2
        (fun l => dealPairStream H w b m pairs.val (fi.val + l)) (by rw [h1]; exact hlast4) hc h3
        (fun l hl => hu _ (by rw [h1] at hl; omega)) hgood (by rw [hsl, h1, h2]) (by rw [h1, hs2l])
        (fun l hl => by
          rw [h1] at hl; rw [hsl, h4 l hl, hswl]
          have := Nat.mul_le_mul_left count.val (show l + 1 ≤ last.val - fi.val by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; exact this)
      as ⟨s3, v1, v2, v3⟩
    have hs3l : s3.val.length = count.val * (last.val - fi.val) := by rw [v1, hswl]
    have hnew : (back s3).val = vs.val.setSlice! i5.val s3.val := by rw [hsw3]; simp only [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val, Slice.from_val]
    refine ⟨hle2, ?_, ?_, ?_, by omega⟩
    · rw [hnew, List.length_setSlice!, a2]
    · intro y hy
      rw [hnew] at hy
      simp only [List.setSlice!, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact a3 y (List.mem_of_mem_take hy)
      · exact v2 y (List.mem_of_mem_take hy)
      · exact a3 y (List.mem_of_mem_drop hy)
    · intro i hi
      rw [hnew, setSlice_getD L.val vs.val s3.val i5.val i (by rw [a2]; exact hi),
        ← Finset.sum_range_add_sum_Ico _ (show fi.val ≤ last.val by omega)]
      have gw := fun j => group_window (m := m) H w b pairs.val count.val fi.val (last.val - fi.val) j
        (by omega) (fun l => dealPairStream H w b m pairs.val (fi.val + l)) (fun l _ => rfl)
      rw [show fi.val + (last.val - fi.val) = last.val by omega] at gw
      split
      · rename_i hwin
        have hj : i - i5.val < sw.val.length := by rw [hswl]; rw [hs3l] at hwin; exact hwin.2
        have e : count.val * fi.val + (i - i5.val) = i := by rw [hi5] at hwin ⊢; omega
        rw [v3 _ hj, hsw1, slice_getD L.val vs.val i5.val i6.val _ (by rw [a2, hi6]; exact hcl) (by
            rw [hi6, hi5, ← Nat.mul_sub]; rw [hswl, hi5] at hj; exact hj),
          show i5.val + (i - i5.val) = i by omega, a4 i hi]
        congr 1
        have hd : drawnAt m ss.val.length count.val (fun l => dealPairStream H w b m pairs.val (fi.val + l))
            (fun l => ((alloc.vec.Vec.deref sl).val[l]!).val) (fun l => s2.val[l]!) (i - i5.val) =
            drawnAt m (last.val - fi.val) count.val (fun l => dealPairStream H w b m pairs.val (fi.val + l))
              (fun l => count.val * l) (fun _ => true) (i - i5.val) := by
          unfold drawnAt
          rw [h1]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hl' : l < last.val - fi.val := Finset.mem_range.1 hl
          simp only [hsl, h4 l hl', hs2t l hl']
        rw [hd, gw (i - i5.val), e]
      · rename_i hwin
        have hout : i < count.val * fi.val ∨ count.val * (fi.val + (last.val - fi.val)) ≤ i := by
          rw [hs3l, hi5] at hwin
          by_cases h : count.val * fi.val ≤ i
          · right; rw [Nat.mul_add]; omega
          · left; omega
        have go := group_outside (m := m) H w b pairs.val count.val fi.val (last.val - fi.val) i (by omega) hout
        rw [show fi.val + (last.val - fi.val) = last.val by omega] at go
        rw [a4 i hi, go, add_zero]
  · rename_i ge
    simp only [spec_ok]
    have e : fi.val = pairs.val.length := by scalar_tac
    refine ⟨a2, a3, fun i hi => by rw [a4 i hi, e]⟩
end Refine.MoulinMajorityFull.Packed
