import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorRead
import Refine.MoulinMajorityFull.Proof.PackedDealForm
open Common _root_.Rust Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext]

def PutP (cur orig : List U64) (s : ℕ) (V : List Fp) : Prop :=
  ∃ W : List U64, W.map fpOf = V ∧ (∀ w ∈ W, FpOk w) ∧ cur = orig.setSlice! s W
def PutQ (cur orig : List U32) (s : ℕ) (V : List Fq) : Prop :=
  ∃ W : List U32, W.map fqOf = V ∧ (∀ w ∈ W, FqOk w) ∧ cur = orig.setSlice! s W

structure EntryAt (form : alloc.vec.Vec wire.Vector) (bytes : Slice U8) (starts : Array Usize 4#usize) (d0 : packed.deal.Decoded)
    (fs : List (Bool × ℕ)) (xs : ℕ → Vals) (st : List ℕ) : Prop where
  (forms : List.Forall₂ FormIs form.val fs)
  (fields : fs.map (·.1) = [false, false, true, false])
  (packs : Rust.bytes bytes.val = ((List.range 4).map fun v => MoulinMajority.pack [fs.getD v (false, 0)] (xs v)).flatten)
  (at0 : starts.val.map (·.val) = st)
  (room : st.getD 0 0 + (fs.getD 0 (false, 0)).2 ≤ d0.plain.val.length ∧ st.getD 1 0 + (fs.getD 1 (false, 0)).2 ≤ d0.kept.val.length ∧
    st.getD 2 0 + (fs.getD 2 (false, 0)).2 ≤ d0.kept_q.val.length ∧ st.getD 3 0 + (fs.getD 3 (false, 0)).2 ≤ d0.told.val.length)
  (small : bytes.val.length ≤ 2 ^ 40)

def valsP (fs : List (Bool × ℕ)) (xs : ℕ → Vals) (v : ℕ) : List Fp := (List.range (fs.getD v (false, 0)).2).map fun e => (xs v e).1
def valsQ (fs : List (Bool × ℕ)) (xs : ℕ → Vals) (v : ℕ) : List Fq := (List.range (fs.getD v (false, 0)).2).map fun e => (xs v e).2

def PartsInv (d0 d : packed.deal.Decoded) (fs : List (Bool × ℕ)) (xs : ℕ → Vals) (st : List ℕ) (v : ℕ) : Prop :=
  (if 0 < v then PutP d.plain.val d0.plain.val (st.getD 0 0) (valsP fs xs 0) else d.plain = d0.plain) ∧
  (if 1 < v then PutP d.kept.val d0.kept.val (st.getD 1 0) (valsP fs xs 1) else d.kept = d0.kept) ∧
  (if 2 < v then PutQ d.kept_q.val d0.kept_q.val (st.getD 2 0) (valsQ fs xs 2) else d.kept_q = d0.kept_q) ∧
  (if 3 < v then PutP d.told.val d0.told.val (st.getD 3 0) (valsP fs xs 3) else d.told = d0.told)
def LoopInv (d0 d : packed.deal.Decoded) (fs : List (Bool × ℕ)) (xs : ℕ → Vals) (st : List ℕ) (v at' : ℕ) : Prop :=
  at' = ((List.range v).map fun v' => Form.size [fs.getD v' (false, 0)]).sum ∧ PartsInv d0 d fs xs st v

theorem decode_loop1_spec (hw64 : System.Platform.numBits = 64) {form : alloc.vec.Vec wire.Vector} {bytes : Slice U8}
    {starts : Array Usize 4#usize} {d0 : packed.deal.Decoded} {fs : List (Bool × ℕ)} {xs : ℕ → Vals} {st : List ℕ}
    (he : EntryAt form bytes starts d0 fs xs st) (it : core.ops.range.Range Usize) (hend : it.end.val = 4)
    (hs : it.start.val ≤ 4) (d : packed.deal.Decoded) (at' : Usize) (hinv : LoopInv d0 d fs xs st it.start.val at'.val) :
    packed.deal.decode_entry_loop1 it bytes d starts form at' ⦃ d' => PartsInv d0 d' fs xs st 4 ⦄ := by
  have hf := he.forms
  have hfl : fs.length = 4 := by have := congrArg List.length he.fields; simpa using this
  have hform_len : form.val.length = 4 := by rw [hf.length_eq, hfl]
  have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw64]
  have hFv : ∀ v (h : v < 4), FormIs (form.val[v]'(by omega)) (fs.getD v (false, 0)) := by
    intro v h
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.Forall₂.get hf (by omega) (by omega)
  have hsz : ∀ v < 4, Form.size [fs.getD v (false, 0)] ≤ 2 ^ 40 := by
    intro v h
    have e := congrArg List.length he.packs
    simp only [bytes_length, List.length_flatten, List.map_map] at e
    have hle : Form.size [fs.getD v (false, 0)] ≤ (((List.range 4).map (List.length ∘ fun v => MoulinMajority.pack [fs.getD v (false, 0)] (xs v)))).sum := by
      have := List.single_le_sum (l := ((List.range 4).map (List.length ∘ fun v => MoulinMajority.pack [fs.getD v (false, 0)] (xs v))))
        (fun _ _ => Nat.zero_le _) (Form.size [fs.getD v (false, 0)]) (List.mem_map.2 ⟨v, List.mem_range.2 h, by simp only [Function.comp]; exact Byte.pack_length _ _⟩)
      exact this
    have := he.small; omega
  have hpieceAt : ∀ v (h : v < 4), ((Rust.bytes bytes.val).drop (((List.range v).map fun v' => Form.size [fs.getD v' (false, 0)]).sum)).take
      (Form.size [fs.getD v (false, 0)]) = MoulinMajority.pack [fs.getD v (false, 0)] (xs v) := by
    intro v h
    have hL : ((List.range 4).map fun v => MoulinMajority.pack [fs.getD v (false, 0)] (xs v)).length = 4 := by simp
    have := flatten_piece ((List.range 4).map fun v => MoulinMajority.pack [fs.getD v (false, 0)] (xs v)) (v := v) (by rw [hL]; exact h)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [Byte.pack_length] at this
    have hsum : ((List.take v ((List.range 4).map fun v => MoulinMajority.pack [fs.getD v (false, 0)] (xs v))).map List.length).sum =
        ((List.range v).map fun v' => Form.size [fs.getD v' (false, 0)]).sum := by
      rw [← List.map_take, List.take_range, List.map_map, Nat.min_eq_left (by omega)]
      apply congrArg; apply List.map_congr_left; intro w _; exact Byte.pack_length _ _
    rw [hsum] at this
    rw [he.packs]; exact this
  unfold packed.deal.decode_entry_loop1
  refine loop.spec_decr_nat (fun y => 4 - y.1.start.val)
    (fun y => y.1.start.val ≤ 4 ∧ y.1.end = it.end ∧ LoopInv d0 y.2.1 fs xs st y.1.start.val y.2.2.val) _ _ _ ?_ ⟨hs, rfl, hinv⟩
  rintro ⟨it', d, at''⟩ ⟨a1, a2, a3, a4⟩
  unfold packed.deal.decode_entry_loop1.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨v, it'', hv, hs', he'⟩
    subst hv
    simp only []
    have hv4 : it'.start.val < 4 := by rw [a2, hend] at hlt; exact hlt
    step as ⟨v1, hv1⟩
    set v := it'.start.val with hvdef
    have hF := hFv v hv4
    have hbl : bytes.val.length = ((List.range 4).map fun v' => Form.size [fs.getD v' (false, 0)]).sum := by
      have e := congrArg List.length he.packs
      simp only [bytes_length, List.length_flatten, List.map_map] at e
      rw [e]; apply congrArg; apply List.map_congr_left; intro w _; exact Byte.pack_length _ _
    have hpre : ((List.range v).map fun v' => Form.size [fs.getD v' (false, 0)]).sum + Form.size [fs.getD v (false, 0)] ≤
        bytes.val.length := by
      have key : ∀ (f : ℕ → ℕ) (n : ℕ), v < n → ((List.range v).map f).sum + f v ≤ ((List.range n).map f).sum := by
        intro f n h
        induction n with
        | zero => omega
        | succ n ih =>
          rw [List.sum_range_succ]
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
          · have := ih h; omega
          · subst h; omega
      rw [hbl]; exact key _ 4 hv4
    step with Bits.form_len_spec (v := v1) (x := fs.getD v (false, 0)) (by rw [hv1]; exact hF) (by have := hsz _ hv4; rw [hmax]; omega) as ⟨ln, hln⟩
    rw [← hvdef] at hln
    step as ⟨i1, hi1⟩
    step as ⟨piece, hp1, hp2⟩
    have hpiece : Rust.bytes piece.val = MoulinMajority.pack [fs.getD v (false, 0)] (xs v) := by
      rw [hp1, ← hpieceAt v hv4]
      simp only [List.slice, Rust.bytes, List.map_take, List.map_drop, hi1, hln, a3]
      congr 1; omega
    step as ⟨v2, hv2⟩
    step with Array.index_usize_spec starts it'.start (by simp; omega) as ⟨start, hstart⟩
    step as ⟨v3, hv3⟩
    step with Bits.form_len_spec (v := v3) (x := fs.getD v (false, 0)) (by rw [hv3]; exact hF) (by have := hsz _ hv4; rw [hmax]; omega) as ⟨ln2, hln2⟩
    rw [← hvdef] at hln2
    step as ⟨at1, hat1⟩
    have hstv : start.val = st.getD v 0 := by
      have e : (starts.val.map (·.val)).getD v 0 = st.getD v 0 := by rw [he.at0]
      rw [← e, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, hstart]
    have hcnt : v2.count.val = (fs.getD v (false, 0)).2 := by rw [hv2]; exact hF.1
    split
    · rename_i hk

      have hvk : v = 2 := by rw [hvdef, hk]; rfl
      have hfk : fs.getD 2 (false, 0) = (true, (fs.getD 2 (false, 0)).2) := by
        have e := congrArg (fun l => l[2]?) he.fields
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show 2 < fs.length by omega)] at e
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact Prod.ext (by simpa using e) rfl
      rw [hvk] at hpiece hcnt hstv hln hln2 a3 a4
      rw [hfk] at hpiece
      have hd0 : d.kept_q = d0.kept_q := by
        simp only [PartsInv] at a4; norm_num at a4; exact a4.2.2.1
      have hroom : st.getD 2 0 + (fs.getD 2 (false, 0)).2 ≤ d.kept_q.val.length := by rw [hd0]; have := he.room; omega
      have hfit : 8 * piece.val.length + 64 ≤ Usize.max := by
        have : piece.val.length ≤ bytes.val.length := by rw [hp1]; exact List.slice_length_le _ _ _
        rw [hmax]; have := he.small; omega
      step as ⟨i3, hi3⟩
      step as ⟨s, back, hsa, hsb, hback⟩
      step with read_pack_q piece (fs.getD 2 (false, 0)).2 (xs 2) hpiece hfit as ⟨r4, hr4g, hr4⟩
      have hr4l : r4.val.length = (fs.getD 2 (false, 0)).2 := by
        have := congrArg List.length hr4; simp at this; exact this
      step as ⟨s1, hs1a, hs1b⟩
      have hsl : s.length = s1.length := by rw [hsb, hs1b, hi3]; omega
      step with core.slice.Slice.copy_from_slice.step_spec _ s s1 hsl as ⟨s2, hs2⟩
      have hW : PutQ (back s2).val d0.kept_q.val (st.getD 2 0) (valsQ fs xs 2) := by
        refine ⟨s2.val, ?_, ?_, ?_⟩
        · rw [hs2, hs1a, List.slice_zero_j, hcnt, List.take_of_length_le (by omega)]; exact hr4
        · intro w hw; rw [hs2, hs1a, List.slice_zero_j] at hw; exact hr4g w (List.mem_of_mem_take hw)
        · rw [hback, ← hd0, ← hstv]; exact Slice.setSlice!_val _ _ _
      refine ⟨by omega, by rw [he', a2], ⟨?_, ?_⟩, by omega⟩
      · rw [hat1, a3, hln2, hs', hvk, List.range_succ, List.map_append, List.sum_append]; simp [List.range_succ] <;> omega
      · rw [hs', hvk]
        simp only [PartsInv] at a4 ⊢
        norm_num at a4 ⊢
        exact ⟨a4.1, a4.2.1, hW, a4.2.2.2⟩
    · rename_i hk2
      split
      · rename_i hk

        have hvk : v = 0 := by rw [hvdef, hk]; rfl
        have hfk : fs.getD 0 (false, 0) = (false, (fs.getD 0 (false, 0)).2) := by
          have e := congrArg (fun l => l[0]?) he.fields
          simp only [List.getElem?_map, List.getElem?_eq_getElem (show 0 < fs.length by omega)] at e
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact Prod.ext (by simpa using e) rfl
        rw [hvk] at hpiece hcnt hstv hln hln2 a3 a4
        rw [hfk] at hpiece
        have hd0 : d.plain = d0.plain := by
          simp only [PartsInv] at a4; norm_num at a4; exact a4.1
        have hroom : st.getD 0 0 + (fs.getD 0 (false, 0)).2 ≤ d.plain.val.length := by rw [hd0]; have := he.room; omega
        have hfit : 8 * piece.val.length + 64 ≤ Usize.max := by
          have : piece.val.length ≤ bytes.val.length := by rw [hp1]; exact List.slice_length_le _ _ _
          rw [hmax]; have := he.small; omega
        step as ⟨i3, hi3⟩
        step as ⟨s, back, hsa, hsb, hback⟩
        step with read_pack_p piece (fs.getD 0 (false, 0)).2 (xs 0) hpiece hfit as ⟨r4, hr4g, hr4⟩
        have hr4l : r4.val.length = (fs.getD 0 (false, 0)).2 := by
          have := congrArg List.length hr4; simp at this; exact this
        step as ⟨s1, hs1a, hs1b⟩
        have hsl : s.length = s1.length := by rw [hsb, hs1b, hi3]; omega
        step with core.slice.Slice.copy_from_slice.step_spec _ s s1 hsl as ⟨s2, hs2⟩
        have hW : PutP (back s2).val d0.plain.val (st.getD 0 0) (valsP fs xs 0) := by
          refine ⟨s2.val, ?_, ?_, ?_⟩
          · rw [hs2, hs1a, List.slice_zero_j, hcnt, List.take_of_length_le (by omega)]; exact hr4
          · intro w hw; rw [hs2, hs1a, List.slice_zero_j] at hw; exact hr4g w (List.mem_of_mem_take hw)
          · rw [hback, ← hd0, ← hstv]; exact Slice.setSlice!_val _ _ _
        refine ⟨by omega, by rw [he', a2], ⟨?_, ?_⟩, by omega⟩
        · rw [hat1, a3, hln2, hs', hvk, List.range_succ, List.map_append, List.sum_append]; simp [List.range_succ] <;> omega
        · rw [hs', hvk]
          simp only [PartsInv] at a4 ⊢
          norm_num at a4 ⊢
          exact ⟨hW, a4.2.1, a4.2.2.1, a4.2.2.2⟩
      · rename_i hk0
        split
        · rename_i hk

          have hvk : v = 1 := by rw [hvdef, hk]; rfl
          have hfk : fs.getD 1 (false, 0) = (false, (fs.getD 1 (false, 0)).2) := by
            have e := congrArg (fun l => l[1]?) he.fields
            simp only [List.getElem?_map, List.getElem?_eq_getElem (show 1 < fs.length by omega)] at e
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact Prod.ext (by simpa using e) rfl
          rw [hvk] at hpiece hcnt hstv hln hln2 a3 a4
          rw [hfk] at hpiece
          have hd0 : d.kept = d0.kept := by
            simp only [PartsInv] at a4; norm_num at a4; exact a4.2.1
          have hroom : st.getD 1 0 + (fs.getD 1 (false, 0)).2 ≤ d.kept.val.length := by rw [hd0]; have := he.room; omega
          have hfit : 8 * piece.val.length + 64 ≤ Usize.max := by
            have : piece.val.length ≤ bytes.val.length := by rw [hp1]; exact List.slice_length_le _ _ _
            rw [hmax]; have := he.small; omega
          step as ⟨i3, hi3⟩
          step as ⟨s, back, hsa, hsb, hback⟩
          step with read_pack_p piece (fs.getD 1 (false, 0)).2 (xs 1) hpiece hfit as ⟨r4, hr4g, hr4⟩
          have hr4l : r4.val.length = (fs.getD 1 (false, 0)).2 := by
            have := congrArg List.length hr4; simp at this; exact this
          step as ⟨s1, hs1a, hs1b⟩
          have hsl : s.length = s1.length := by rw [hsb, hs1b, hi3]; omega
          step with core.slice.Slice.copy_from_slice.step_spec _ s s1 hsl as ⟨s2, hs2⟩
          have hW : PutP (back s2).val d0.kept.val (st.getD 1 0) (valsP fs xs 1) := by
            refine ⟨s2.val, ?_, ?_, ?_⟩
            · rw [hs2, hs1a, List.slice_zero_j, hcnt, List.take_of_length_le (by omega)]; exact hr4
            · intro w hw; rw [hs2, hs1a, List.slice_zero_j] at hw; exact hr4g w (List.mem_of_mem_take hw)
            · rw [hback, ← hd0, ← hstv]; exact Slice.setSlice!_val _ _ _
          refine ⟨by omega, by rw [he', a2], ⟨?_, ?_⟩, by omega⟩
          · rw [hat1, a3, hln2, hs', hvk, List.range_succ, List.map_append, List.sum_append]; simp [List.range_succ] <;> omega
          · rw [hs', hvk]
            simp only [PartsInv] at a4 ⊢
            norm_num at a4 ⊢
            exact ⟨a4.1, hW, a4.2.2.1, a4.2.2.2⟩
        · rename_i hk1
          have hk : it'.start = 3#usize := by
            have n2 : it'.start.val ≠ 2 := fun h => hk2 (UScalar.eq_of_val_eq (by simpa using h))
            have n0 : it'.start.val ≠ 0 := fun h => hk0 (UScalar.eq_of_val_eq (by simpa using h))
            have n1 : it'.start.val ≠ 1 := fun h => hk1 (UScalar.eq_of_val_eq (by simpa using h))
            apply UScalar.eq_of_val_eq; simp; omega

          have hvk : v = 3 := by rw [hvdef, hk]; rfl
          have hfk : fs.getD 3 (false, 0) = (false, (fs.getD 3 (false, 0)).2) := by
            have e := congrArg (fun l => l[3]?) he.fields
            simp only [List.getElem?_map, List.getElem?_eq_getElem (show 3 < fs.length by omega)] at e
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact Prod.ext (by simpa using e) rfl
          rw [hvk] at hpiece hcnt hstv hln hln2 a3 a4
          rw [hfk] at hpiece
          have hd0 : d.told = d0.told := by
            simp only [PartsInv] at a4; norm_num at a4; exact a4.2.2.2
          have hroom : st.getD 3 0 + (fs.getD 3 (false, 0)).2 ≤ d.told.val.length := by rw [hd0]; have := he.room; omega
          have hfit : 8 * piece.val.length + 64 ≤ Usize.max := by
            have : piece.val.length ≤ bytes.val.length := by rw [hp1]; exact List.slice_length_le _ _ _
            rw [hmax]; have := he.small; omega
          step as ⟨i3, hi3⟩
          step as ⟨s, back, hsa, hsb, hback⟩
          step with read_pack_p piece (fs.getD 3 (false, 0)).2 (xs 3) hpiece hfit as ⟨r4, hr4g, hr4⟩
          have hr4l : r4.val.length = (fs.getD 3 (false, 0)).2 := by
            have := congrArg List.length hr4; simp at this; exact this
          step as ⟨s1, hs1a, hs1b⟩
          have hsl : s.length = s1.length := by rw [hsb, hs1b, hi3]; omega
          step with core.slice.Slice.copy_from_slice.step_spec _ s s1 hsl as ⟨s2, hs2⟩
          have hW : PutP (back s2).val d0.told.val (st.getD 3 0) (valsP fs xs 3) := by
            refine ⟨s2.val, ?_, ?_, ?_⟩
            · rw [hs2, hs1a, List.slice_zero_j, hcnt, List.take_of_length_le (by omega)]; exact hr4
            · intro w hw; rw [hs2, hs1a, List.slice_zero_j] at hw; exact hr4g w (List.mem_of_mem_take hw)
            · rw [hback, ← hd0, ← hstv]; exact Slice.setSlice!_val _ _ _
          refine ⟨by omega, by rw [he', a2], ⟨?_, ?_⟩, by omega⟩
          · rw [hat1, a3, hln2, hs', hvk, List.range_succ, List.map_append, List.sum_append]; simp [List.range_succ] <;> omega
          · rw [hs', hvk]
            simp only [PartsInv] at a4 ⊢
            norm_num at a4 ⊢
            exact ⟨a4.1, a4.2.1, a4.2.2.1, hW⟩
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨y, it'', hy, hr'⟩
    subst hy
    simp only [spec_ok]
    have : it'.start.val = 4 := by rw [a2, hend] at hlt; omega
    rw [this] at a4; exact a4
end Refine.MoulinMajorityFull.Packed
