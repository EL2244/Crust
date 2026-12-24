import Refine.MoulinMajorityFull.Proof.PackedSumsCalls
import Refine.MoulinMajorityFull.Proof.PointsSpecMixAll
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

def mineN (n part parts : ℕ) : List ℕ := (List.range n).filter (fun i => i % parts = part)

theorem cs_mine_spec (n : Usize) (part parts : Usize) (hp : 0 < parts.val) :
    packed.sums.cover_sums_part_loop0 { start := 0#usize, «end» := n } part parts
      (alloc.vec.Vec.with_capacity Usize n) ⦃ v => v.val.map (·.val) = mineN n.val part.val parts.val ⦄ := by
  unfold packed.sums.cover_sums_part_loop0
  refine span_loop _ (fun p (v : alloc.vec.Vec Usize) => v.val.map (·.val) = mineN p part.val parts.val) _ _ _ _ (by simp)
    (by simp [mineN, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' v hi en I0
    simp only [packed.sums.cover_sums_part_loop0.body, en, bind_tc_ok]
    step as ⟨q, hq⟩
    have hr : mineN (i.val + 1) part.val parts.val = mineN i.val part.val parts.val ++
        (if i.val % parts.val = part.val then [i.val] else []) := by
      simp only [mineN, List.range_succ, List.filter_append]
      split_ifs with h <;> simp [h]
    split
    · rename_i e
      step as ⟨v', hv'⟩
      · have := congrArg List.length I0
        simp only [List.length_map, mineN] at this
        have := List.length_filter_le (fun i => decide (i % parts.val = part.val)) (List.range i.val)
        simp at this; scalar_tac
      refine ⟨_, rfl, ?_⟩
      rw [hv', List.map_append, I0, hr, if_pos (by rw [← hq]; exact congrArg (·.val) e)]
      rfl
    · rename_i e
      refine ⟨_, rfl, ?_⟩
      rw [I0, hr, if_neg (by intro x; apply e; apply UScalar.eq_of_val_eq; rw [hq]; exact x), List.append_nil]
  · intro it it' v en I0
    simp only [packed.sums.cover_sums_part_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0⟩

theorem cs_row_spec (L : Laws I m) (ds : List ℕ) (mine : alloc.vec.Vec Usize) (hmine : ∀ i ∈ mine.val, i.val < ds.length)
    (all : alloc.vec.Vec (alloc.vec.Vec F)) (r : Usize) (hr : r.val < all.val.length)
    (hall : (∀ x ∈ (all.val[r.val]).val, L.good x) ∧ (all.val[r.val]).val.map L.val = ds.map (fun x => (x : ZMod m) ^ r.val)) :
    packed.sums.cover_sums_part_loop1_loop0 { start := 0#usize, «end» := alloc.vec.Vec.len mine } mine all r
      (alloc.vec.Vec.with_capacity F (alloc.vec.Vec.len mine)) ⦃ row =>
      Goods L row.val ∧ row.val.map L.val = mine.val.map (fun i => ((ds.getD i.val 0 : ℕ) : ZMod m) ^ r.val) ⦄ := by
  have hall2 : (all.val[r.val]).val.map L.val = ds.map (fun x : ℕ => (x : ZMod m) ^ r.val) := by
    rw [hall.2]; clear hall hmine; induction ds with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons] at ih ⊢; rw [← ih]; rfl
  have hlen : (all.val[r.val]).val.length = ds.length := by have := congrArg List.length hall2; simpa using this
  unfold packed.sums.cover_sums_part_loop1_loop0
  refine span_loop _ (fun p (row : alloc.vec.Vec F) => row.val.length = p ∧ Goods L row.val ∧
    row.val.map L.val = (mine.val.take p).map (fun i => ((ds.getD i.val 0 : ℕ) : ZMod m) ^ r.val)) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp [Goods, alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · intro a it it' row ha en I0
    simp only [packed.sums.cover_sums_part_loop1_loop0.body, en, bind_tc_ok]
    have hl : a.val < mine.val.length := by simpa using ha
    have hmi : mine.val[a.val].val < ds.length := hmine _ (List.getElem_mem hl)
    step as ⟨v, hv⟩
    subst hv
    step as ⟨i, hi⟩
    subst hi
    step as ⟨x, hx⟩
    have hxv : L.good x ∧ L.val x = ((ds.getD mine.val[a.val].val 0 : ℕ) : ZMod m) ^ r.val := by
      have hil : (mine.val[a.val]).val < (all.val[r.val]).val.length := by rw [hlen]; exact hmi
      refine ⟨hall.1 x (by rw [hx]; exact List.getElem_mem _), ?_⟩
      have := congrArg (·[(mine.val[a.val]).val]?) hall2
      simp only [List.getElem?_map, List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hmi,
        Option.map_some, Option.some.injEq] at this
      rw [hx, this, List.getD_eq_getElem _ _ hmi]
    step as ⟨row', hrow'⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp [hrow', I0.1]
    · intro y hy; rw [hrow', List.mem_append] at hy
      rcases hy with hy | hy
      · exact I0.2.1 y hy
      · simp at hy; exact hy ▸ hxv.1
    · rw [hrow', List.map_append, I0.2.2, List.take_add_one, List.getElem?_eq_getElem hl]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, hxv.2]
  · intro it it' row en I0
    simp only [packed.sums.cover_sums_part_loop1_loop0.body, en, bind_tc_ok]
    have e : mine.val.take (alloc.vec.Vec.len mine).val = mine.val := List.take_of_length_le (by simp)
    exact (spec_ok _).2 ⟨_, rfl, I0.2.1, by rw [I0.2.2, e]⟩

theorem cs_weights_spec (L : Laws I m) (ds : List ℕ) (mine : alloc.vec.Vec Usize) (hmine : ∀ i ∈ mine.val, i.val < ds.length)
    (all : alloc.vec.Vec (alloc.vec.Vec F)) (width : Usize) (hwl : all.val.length = width.val)
    (hall : ∀ r (hr : r < all.val.length), (∀ x ∈ (all.val[r]).val, L.good x) ∧
      (all.val[r]).val.map L.val = ds.map (fun x => (x : ZMod m) ^ r)) :
    packed.sums.cover_sums_part_loop1 { start := 0#usize, «end» := width } mine all
      (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) width) ⦃ w =>
      (∀ v ∈ w.val, Goods L v.val) ∧ w.val.map (fun v => v.val.map L.val) =
        (List.range width.val).map (fun r => mine.val.map (fun i => ((ds.getD i.val 0 : ℕ) : ZMod m) ^ r)) ⦄ := by
  unfold packed.sums.cover_sums_part_loop1
  refine span_loop _ (fun p (w : alloc.vec.Vec (alloc.vec.Vec F)) => (∀ v ∈ w.val, Goods L v.val) ∧
    w.val.map (fun v => v.val.map L.val) = (List.range p).map (fun r => mine.val.map (fun i => ((ds.getD i.val 0 : ℕ) : ZMod m) ^ r)))
    _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · intro r it it' w hr en I0
    simp only [packed.sums.cover_sums_part_loop1.body, en, bind_tc_ok]
    have hr' : r.val < all.val.length := by rw [hwl]; exact hr
    step with cs_row_spec L ds mine hmine all r hr' (hall r.val hr') as ⟨row, h1, h2⟩
    step as ⟨w', hw'⟩
    · have e := congrArg List.length I0.2; simp at e
      have := pkUsizeBig; scalar_tac
    refine ⟨_, rfl, ?_, ?_⟩
    · intro v hv; rw [hw', List.mem_append] at hv
      rcases hv with hv | hv
      · exact I0.1 v hv
      · simp at hv; exact hv ▸ h1
    · rw [hw', List.map_append, I0.2, List.range_succ, List.map_append]
      simp [h2]
  · intro it it' w en I0
    simp only [packed.sums.cover_sums_part_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0⟩
end Refine.MoulinMajorityFull.Packed
