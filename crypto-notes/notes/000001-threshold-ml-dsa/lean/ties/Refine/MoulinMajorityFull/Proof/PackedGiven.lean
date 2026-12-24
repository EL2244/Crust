import Refine.MoulinMajorityFull.Proof.PackedGivenNew
import Refine.MoulinMajorityFull.Proof.PackedGivenPoints
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset Refine.MoulinMajorityFull
variable [X : Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit [X : Rust.Ext] in
@[step] theorem given_weight_spec (L : Laws I m) (points below : Slice F) (hp : Goods L points.val) (hb : Goods L below.val)
    (a : Usize) (ha : a.val < below.val.length) (x : F) (hx : L.good x) :
    packed.given.weight I points below a x ⦃ r => L.good r ∧ L.val r = L.val (below.val[a.val]'ha) *
      (((List.range points.val.length).filter (· ≠ a.val)).map fun b => L.val x - (points.val.map L.val).getD b 0).prod ⦄ :=
  weight_code_spec L points below hp hb a ha x hx

omit [X : Rust.Ext] in
@[step] theorem given_table_new_spec (L : Laws I m) (seats : Slice U8) (at' : Slice F) (f : Usize)
    (ha : Goods L at'.val) (hf : f.val ≤ seats.val.length) (hm : seats.val.length ≤ 256) (hw : at'.val.length ≤ 256) :
    packed.given.GivenTable.new I seats at' f ⦃ T => T.count.val = seats.val.length ∧ T.width.val = at'.val.length ∧
      T.f = f ∧ Goods L T.weights.val ∧
      T.weights.val.map L.val = tableL (seats.val.map (·.val)) (at'.val.map L.val) f.val ⦄ :=
  table_new_code_spec L seats at' f ha hf hm hw

omit [X : Rust.Ext] in
@[step] theorem given_table_points_spec (L : Laws I m) (T : packed.given.GivenTable F) (place first : Usize)
    (values : Slice F) (out : alloc.vec.Vec F) (hT : Goods L T.weights.val) (hv : Goods L values.val)
    (ho : Goods L out.val) (hc : 0 < T.count.val) (hp : place.val < T.count.val) (hw : 0 < T.width.val)
    (hlen : T.width.val * (T.count.val * T.count.val) ≤ T.weights.val.length) (hm : T.count.val ≤ 256)
    (hwm : T.width.val ≤ 256) (hvl : values.val.length % T.width.val = 0)
    (hb : first.val + values.val.length + out.val.length ≤ Usize.max) :
    packed.given.GivenTable.points I T place first values out ⦃ r => Goods L r.val ∧ r.val.map L.val = out.val.map L.val ++
      pointsL (T.weights.val.map L.val) T.count.val T.width.val T.f.val place.val first.val (values.val.map L.val) ⦄ := by
  unfold packed.given.GivenTable.points
  step as ⟨lv, hlv⟩
  have e0 : lv = 0#usize := UScalar.eq_of_val_eq (by rw [hlv]; simpa using hvl)
  rw [if_pos e0]
  step as ⟨n, hn⟩
  have hwn : T.width.val * n.val ≤ values.val.length := by rw [hn]; simp; exact Nat.mul_div_le _ _
  step with points_loop_spec L T place first values out hT hv ho hc hp hw hlen hm hwm n hwn hb as ⟨r, gr, er⟩
  refine ⟨gr, ?_⟩
  rw [er]; congr 1
  unfold pointsUpTo pointsL
  rw [hn]; simp

omit [X : Rust.Ext] in
theorem given_at_loop0_spec (seats : Slice U8) (hn : (seats.val.map (·.val)).Nodup) (seat : U8) :
    packed.given.given_at_loop0 ⟨0#usize, Slice.len seats⟩ seats seat (Slice.len seats) ⦃ p =>
      p.val = (seats.val.map (·.val)).idxOf seat.val ⦄ := by
  unfold packed.given.given_at_loop0
  refine Turns.span_loop _ (fun p (me : Usize) => me.val =
      if seat.val ∈ (seats.val.map (·.val)).take p then (seats.val.map (·.val)).idxOf seat.val
      else seats.val.length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' me hi en I0
    have hl : i.val < seats.val.length := by simpa using hi
    simp only [packed.given.given_at_loop0.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    have htake : (seats.val.map (·.val)).take (i.val + 1) = (seats.val.map (·.val)).take i.val ++ [x.val] := by
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hl, hx]; rfl
    split
    · rename_i e
      refine ⟨_, rfl, ?_⟩
      have e' : (seats.val.map (·.val))[i.val]'(by simpa using hl) = seat.val := by simp [← hx, e]
      rw [htake, if_pos (by simp [← e', hx])]
      rw [← e', List.Nodup.idxOf_getElem hn]
    · rename_i e
      refine ⟨_, rfl, ?_⟩
      have e' : x.val ≠ seat.val := fun h => e (UScalar.eq_of_val_eq h)
      rw [htake, I0]
      simp only [List.mem_append, List.mem_singleton]
      by_cases hm : seat.val ∈ (seats.val.map (·.val)).take i.val
      · simp [hm]
      · simp [hm, Ne.symm e']
  · intro it it' me en I0
    simp only [packed.given.given_at_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have e : (seats.val.map (·.val)).take (Slice.len seats).val = seats.val.map (·.val) :=
      List.take_of_length_le (by simp)
    rw [I0, e]
    split
    · rfl
    · rename_i h; rw [List.idxOf_eq_length h]; simp

omit [X : Rust.Ext] in
theorem given_at_loop1_spec (seats : Slice U8) (f place count : Usize) (hp : place.val < seats.val.length)
    (hm : seats.val.length ≤ 256) :
    packed.given.given_at_loop1 ⟨0#usize, count⟩ seats f (alloc.vec.Vec.new Usize) place ⦃ r =>
      r.val.map (·.val) = (List.range count.val).filter
        (fun g => f.val ≤ turnPlace seats.val.length place.val g) ⦄ := by
  unfold packed.given.given_at_loop1
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec Usize) => r.val.length ≤ p ∧ r.val.map (·.val) =
    (List.range p).filter (fun g => f.val ≤ turnPlace seats.val.length place.val g)) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩ ?_ ?_
  · intro g it it' r hg en ⟨I0, I1⟩
    simp only [packed.given.given_at_loop1.body, en, bind_tc_ok]
    step with is_zero_party_spec (Slice.len seats) f place g (by simp; omega) (by simp; scalar_tac) as ⟨b, hb⟩
    split
    · rename_i hz
      have hz' : turnPlace seats.val.length place.val g.val < f.val := by simpa [hb] using hz
      refine ⟨_, rfl, by omega, ?_⟩
      rw [I1, List.range_succ, List.filter_append]; simp [Nat.not_le.2 hz']
    · rename_i hz
      have hz' : ¬ turnPlace seats.val.length place.val g.val < f.val := by simpa [hb] using hz
      have : r.val.length < Usize.max := by scalar_tac
      step as ⟨r', er⟩
      refine ⟨_, rfl, by rw [er]; simp; omega, ?_⟩
      rw [er, List.map_append, I1, List.range_succ, List.filter_append]; simp [Nat.not_lt.1 hz']
  · intro it it' r en ⟨I0, I1⟩
    simp only [packed.given.given_at_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I1⟩

omit [X : Rust.Ext] in
@[step] theorem given_at_spec (seats : Slice U8) (f : Usize) (seat : U8) (count : Usize)
    (hn : (seats.val.map (·.val)).Nodup) (hm : seats.val.length ≤ 256) :
    packed.given.given_at seats f seat count ⦃ r => r.val.map (·.val) =
      if seat.val ∈ seats.val.map (·.val) then (List.range count.val).filter
        (fun g => f.val ≤ turnPlace seats.val.length ((seats.val.map (·.val)).idxOf seat.val) g)
      else [] ⦄ := by
  unfold packed.given.given_at
  step with given_at_loop0_spec seats hn seat as ⟨p, hp⟩
  split
  · rename_i hlt
    have hmem : seat.val ∈ seats.val.map (·.val) := by
      by_contra h; rw [List.idxOf_eq_length h] at hp; simp at hlt hp; omega
    have hpl : p.val < seats.val.length := by simpa using hlt
    step with given_at_loop1_spec seats f p count hpl hm as ⟨r, er⟩
    rw [if_pos hmem, er, hp]
  · rename_i hge
    have hnot : seat.val ∉ seats.val.map (·.val) := by
      intro h; have := List.idxOf_lt_length_of_mem h; rw [← hp] at this; simp at hge this; omega
    rw [if_neg hnot]; simp [alloc.vec.Vec.new]
end Refine.MoulinMajorityFull.Packed
