import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.PackedSumsCalls
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem turn_fix_spec (others : Slice U8) (tells : alloc.vec.Vec U8) (D D' : Usize) :
    packed.sums.Turn.new_loop0 { start := 0#usize, «end» := Slice.len others } others tells
      (alloc.vec.Vec.with_capacity Usize D) (alloc.vec.Vec.with_capacity U8 D') ⦃ res =>
      res.1.val.map (·.val) = (List.range others.val.length).filter (fun k => decide (others.val.getD k 0#u8 ∉ tells.val)) ∧
      res.2.val = others.val.filter (fun x => decide (x ∉ tells.val)) ⦄ := by
  unfold packed.sums.Turn.new_loop0
  refine span_loop _ (fun p (st : alloc.vec.Vec Usize × alloc.vec.Vec U8) =>
    st.1.val.map (·.val) = (List.range p).filter (fun k => decide (others.val.getD k 0#u8 ∉ tells.val)) ∧
    st.2.val = (others.val.take p).filter (fun x => decide (x ∉ tells.val))) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro k it it' ⟨fx, fd⟩ hk en ⟨j1, j2⟩
    simp only [packed.sums.Turn.new_loop0.body, en, bind_tc_ok]
    dsimp only at j1 j2
    have hk' : k.val < others.val.length := by simpa using hk
    have hgd : others.val.getD k.val 0#u8 = others.val[k.val] := List.getD_eq_getElem _ _ hk'
    step as ⟨x, hx⟩
    have hgd2 : (others.val[k.val]?).getD 0#u8 = x := by rw [List.getElem?_eq_getElem hk', hx]; rfl
    step with sums_has_spec (alloc.vec.Vec.deref tells) x as ⟨b, hb⟩
    have hmem : x ∈ (alloc.vec.Vec.deref tells).val ↔ x ∈ tells.val := by rw [Check.deref_val]
    split
    · rename_i hbt
      have hin : x ∈ tells.val := hmem.1 (by rw [hb] at hbt; simpa using hbt)
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [j1, List.range_succ, List.filter_append]
        simp [hgd2, hin]
      · rw [j2, List.take_add_one, List.getElem?_eq_getElem hk', List.filter_append]
        simp [← hx, hin]
    · rename_i hbt
      have hin : x ∉ tells.val := fun h => hbt (by rw [hb]; simpa using hmem.2 h)
      step as ⟨fx', hfx'⟩
      · have := congrArg List.length j1; simp at this
        have := List.length_filter_le (fun k => decide (others.val.getD k 0#u8 ∉ tells.val)) (List.range k.val)
        simp at this; scalar_tac
      step as ⟨x2, hx2⟩
      step as ⟨fd', hfd'⟩
      · have := congrArg List.length j2
        have := List.length_filter_le (fun x => decide (x ∉ tells.val)) (others.val.take k.val)
        simp at *; scalar_tac
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [hfx', List.map_append, j1, List.range_succ, List.filter_append]
        simp [hgd2, hin]
      · rw [hfd', j2, List.take_add_one, List.getElem?_eq_getElem hk', List.filter_append, hx2, ← hx]
        simp [hin]
  · rintro it it' ⟨fx, fd⟩ en ⟨j1, j2⟩
    simp only [packed.sums.Turn.new_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using j1, ?_⟩
    rw [j2, List.take_of_length_le (by simp)]

theorem small_u8 (L : Laws I m) (x : U8) :
    I.small (UScalar.hcast .I64 x) ⦃ r => L.good r ∧ L.val r = ((x.val : ℕ) : ZMod m) ⦄ := by
  step with L.small (UScalar.hcast .I64 x) as ⟨r, hr1, hr2⟩
  refine ⟨hr1, ?_⟩
  rw [hr2]
  have hb : ((x.val : ℤ)).bmod 18446744073709551616 = (x.val : ℤ) := by
    have : x.val < 256 := by scalar_tac
    simp only [Int.bmod]; split <;> omega
  rw [UScalar.hcast_val_eq]
  have e : (2 : ℕ) ^ IScalarTy.I64.numBits = 18446744073709551616 := by simp [IScalarTy.numBits]
  rw [e, hb]; simp

theorem turn_told_spec (L : Laws I m) (seats others : Slice U8) (hsn : seats.val.Nodup) (hon : others.val.Nodup)
    (tells : alloc.vec.Vec U8) (pts : alloc.vec.Vec F) (hp : Goods L pts.val) (A B C : Usize) :
    packed.sums.Turn.new_loop1 I { start := 0#usize, «end» := alloc.vec.Vec.len tells } seats others tells pts
      (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) A) (alloc.vec.Vec.with_capacity Usize B)
      (alloc.vec.Vec.with_capacity Usize C) ⦃ res =>
      (∀ v ∈ res.1.val, Goods L v.val) ∧
      res.1.val.map (fun v => v.val.map L.val) = tells.val.map (fun x => lagrL (pts.val.map L.val) ((x.val : ℕ) : ZMod m)) ∧
      res.2.1.val.map (·.val) = tells.val.map (fun x => if x ∈ seats.val then seats.val.idxOf x else seats.val.length) ∧
      res.2.2.val.map (·.val) = tells.val.map (fun x => if x ∈ others.val then others.val.idxOf x else others.val.length) ⦄ := by
  unfold packed.sums.Turn.new_loop1
  refine span_loop _ (fun p (st : alloc.vec.Vec (alloc.vec.Vec F) × alloc.vec.Vec Usize × alloc.vec.Vec Usize) =>
    (∀ v ∈ st.1.val, Goods L v.val) ∧
    st.1.val.map (fun v => v.val.map L.val) = (tells.val.take p).map (fun x => lagrL (pts.val.map L.val) ((x.val : ℕ) : ZMod m)) ∧
    st.2.1.val.map (·.val) = (tells.val.take p).map (fun x => if x ∈ seats.val then seats.val.idxOf x else seats.val.length) ∧
    st.2.2.val.map (·.val) = (tells.val.take p).map (fun x => if x ∈ others.val then others.val.idxOf x else others.val.length))
    _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity],
      by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro t it it' ⟨a, b, c⟩ ht en ⟨j1, j2, j3, j4⟩
    simp only [packed.sums.Turn.new_loop1.body, en, bind_tc_ok, Std.lift]
    dsimp only at j1 j2 j3 j4
    have ht' : t.val < tells.val.length := by simpa using ht
    have hal : a.val.length = t.val := by have := congrArg List.length j2; simpa [ht'.le] using this
    have hbl : b.val.length = t.val := by have := congrArg List.length j3; simpa [ht'.le] using this
    have hcl : c.val.length = t.val := by have := congrArg List.length j4; simpa [ht'.le] using this
    have hbig := pkUsizeBig
    have htl : tells.val.length ≤ Usize.max := tells.property
    step as ⟨x, hx⟩
    step with small_u8 L x as ⟨y, hy1, hy2⟩
    step with points_lagrange_spec L (alloc.vec.Vec.deref pts) (by rw [Check.deref_val]; exact hp) y hy1 as ⟨w, hw1, hw2⟩
    step as ⟨a', ha'⟩
    step as ⟨x2, hx2⟩
    step with sums_place_spec seats hsn x2 as ⟨s, hs⟩
    step as ⟨b', hb'⟩
    step as ⟨x4, hx4⟩
    step with sums_place_spec others hon x4 as ⟨o, ho⟩
    step as ⟨c', hc'⟩
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · intro v hv; rw [ha', List.mem_append] at hv
      rcases hv with hv | hv
      · exact j1 v hv
      · simp at hv; exact hv ▸ hw1
    · rw [ha', List.map_append, j2, List.take_add_one, List.getElem?_eq_getElem ht']
      simp [hw2, hy2, hx, Check.deref_val]
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem ht']; rfl
    · rw [hb', List.map_append, j3, List.take_add_one, List.getElem?_eq_getElem ht']
      simp [hs, hx2]
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem ht']; rfl
    · rw [hc', List.map_append, j4, List.take_add_one, List.getElem?_eq_getElem ht']
      simp [ho, hx4]
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem ht']; rfl
  · rintro it it' ⟨a, b, c⟩ en ⟨j1, j2, j3, j4⟩
    simp only [packed.sums.Turn.new_loop1.body, en, bind_tc_ok]
    have e : tells.val.take (alloc.vec.Vec.len tells).val = tells.val := List.take_of_length_le (by simp)
    rw [e] at j2 j3 j4
    exact (spec_ok _).2 ⟨_, rfl, j1, j2, j3, j4⟩

theorem turn_at_spec (L : Laws I m) («at» : Slice F) (ha : ∀ x ∈ «at».val, L.good x) (pts : alloc.vec.Vec F) (hp : Goods L pts.val)
    (A : Usize) :
    packed.sums.Turn.new_loop2 I { start := 0#usize, «end» := Slice.len «at» } «at» pts
      (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) A) ⦃ res =>
      (∀ v ∈ res.val, Goods L v.val) ∧
      res.val.map (fun v => v.val.map L.val) = «at».val.map (fun x => lagrL (pts.val.map L.val) (L.val x)) ⦄ := by
  unfold packed.sums.Turn.new_loop2
  refine span_loop _ (fun p (st : alloc.vec.Vec (alloc.vec.Vec F)) => (∀ v ∈ st.val, Goods L v.val) ∧
    st.val.map (fun v => v.val.map L.val) = («at».val.take p).map (fun x => lagrL (pts.val.map L.val) (L.val x)))
    _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro p it it' a hp' en ⟨j1, j2⟩
    simp only [packed.sums.Turn.new_loop2.body, en, bind_tc_ok]
    have hp'' : p.val < «at».val.length := by simpa using hp'
    have hal : a.val.length = p.val := by have := congrArg List.length j2; simpa [hp''.le] using this
    have hbig := pkUsizeBig
    have htl : «at».val.length ≤ Usize.max := «at».property
    step as ⟨x, hx⟩
    have hgx : L.good x := ha x (by rw [hx]; exact List.getElem_mem _)
    step with points_lagrange_spec L (alloc.vec.Vec.deref pts) (by rw [Check.deref_val]; exact hp) x hgx as ⟨w, hw1, hw2⟩
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · intro v hv; rw [ha', List.mem_append] at hv
      rcases hv with hv | hv
      · exact j1 v hv
      · simp at hv; exact hv ▸ hw1
    · rw [ha', List.map_append, j2]
      simp [hw2, hx, Check.deref_val]
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hp'']; rfl
  · rintro it it' a en ⟨j1, j2⟩
    simp only [packed.sums.Turn.new_loop2.body, en, bind_tc_ok]
    have e : «at».val.take (Slice.len «at»).val = «at».val := List.take_of_length_le (by simp)
    rw [e] at j2
    exact (spec_ok _).2 ⟨_, rfl, j1, j2⟩
end Refine.MoulinMajorityFull.Packed
