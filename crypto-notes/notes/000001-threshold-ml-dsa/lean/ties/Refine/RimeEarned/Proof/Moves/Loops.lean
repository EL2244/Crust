import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Moves.Order
/-! # The loops that list the sets of ranks -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204
set_option linter.unusedSectionVars false
variable [rime_earned.Ext]
namespace Sets
open Basics ControlFlow
/-- The ranks that the bits of s stand for. -/
def read (s : U16) : List ℕ := (List.range 16).filter s.val.testBit
theorem mem_read (s : U16) (i : ℕ) : i ∈ read s ↔ s.val.testBit i := by
  rw [read, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  intro h
  by_contra c
  rw [Nat.testBit_lt_two_pow (s.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (by simp only [UScalarTy.numBits]; omega)))] at h
  cases h
theorem near_val : pick.NEAR.val = 16 := by unfold pick.NEAR; rfl
theorem ranks_of_spec (x : U32) : pick.ranks_of x
    ⦃ r => read r.1 = ranks 16 x.val ∧ r.2.1.val = (ranks 16 x.val).length ∧ r.2.2.val = cost (ranks 16 x.val) ⦄ := by
  have e3 : pick.MOVE.val = 3 := by unfold pick.MOVE; rfl
  have e16 : (UScalar.cast .U32 pick.NEAR).val = 16 := by rw [UScalar.cast_val_eq, near_val]; rfl
  unfold pick.ranks_of pick.ranks_of_loop
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast .U32 pick.NEAR = n at e16
  refine span_loop steps32 _ (fun k (s : U16 × U32 × U32) => let l := (List.range k).filter fun r => x.val.testBit (15 - r)
    (∀ i, s.1.val.testBit i ↔ i ∈ l) ∧ s.2.1.val = l.length ∧ s.2.2.val = cost l ∧ s.2.1.val ≤ k ∧ s.2.2.val ≤ 18 * k) _ _ _ _
    (by simp [cost]) ?_ ?_
  · rintro r it it' ⟨a, b, c⟩ - hr e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [pick.ranks_of_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    have eb : (i1 &&& 1#u32).val = if x.val.testBit (15 - r.val) then 1 else 0 := by
      rw [show (i1 &&& 1#u32).val = i1.val % 2 ^ 1 from Scalar.and_low (by simp), e1, ei, Nat.testBit_eq_decide_div_mod_eq,
        Nat.shiftRight_eq_div_pow]
      split_ifs with d <;> simp only [decide_eq_true_eq] at d <;> omega
    generalize i1 &&& 1#u32 = bit at eb
    have b1 : bit.val ≤ 1 := by rw [eb]; split <;> omega
    have e2 : (UScalar.cast .U16 bit).val = bit.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    step as ⟨i3, e4⟩
    have p16 : 2 ^ r.val < 2 ^ 16 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have e4 : i3.val = bit.val * 2 ^ r.val := by
      rw [e4, e2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      simp only [U16.size, U16.numBits, UScalarTy.numBits]
      exact (Nat.mul_le_mul_right _ b1).trans_lt (by omega)
    step as ⟨b', eb'⟩
    step as ⟨i4, e5⟩
    have m : bit.val * i4.val ≤ 1 * 18 := Nat.mul_le_mul b1 (by omega)
    step as ⟨i5, e6⟩
    step as ⟨c', ec⟩
    refine .inl ⟨_, rfl, ?_⟩
    dsimp only
    rw [List.range_succ, List.filter_append, List.length_append, cost_append, ← h2, ← h3]
    refine ⟨fun j => ?_, ?_, ?_, by omega, by omega⟩
    · rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, h1, List.mem_append, e4, eb]
      refine or_congr_right ?_
      cases d : x.val.testBit (15 - r.val) <;> simp [d, Nat.testBit_two_pow, eq_comm]
    · rw [eb', eb]
      cases d : x.val.testBit (15 - r.val) <;> simp [d]
    · rw [ec, e6, e5, e3, eb]
      cases d : x.val.testBit (15 - r.val) <;> simp [d, cost]
  · rintro it it' ⟨a, b, c⟩ e ⟨h1, h2, h3, -⟩
    simp only [pick.ranks_of_loop.body, e, bind_tc_ok]
    rw [show max (0#u32).val n.val = 16 by simp [e16]] at h1 h2 h3
    refine (spec_ok _).2 ⟨_, rfl, List.filter_congr fun i hi => ?_, h2, h3⟩
    rw [Bool.eq_iff_iff, h1, List.mem_filter, and_iff_right hi]
/-- The entries hold the sets L with their costs. -/
def Lists (v : List (U16 × U32)) (L : List (List ℕ)) : Prop := v.map (read ·.1) = L ∧ ∀ y ∈ v, y.2.val = cost (read y.1)
theorem small_sets_spec : pick.small_sets ⦃ v => Lists v.val small ∧ v.val.length ≤ 2 ^ 16 ⦄ := by
  have big := @usize_big
  have e5 : pick.MOVES.val = 5 := by unfold pick.MOVES; rfl
  have e16 := near_val
  have top : (1#u32 <<< pick.NEAR : Result U32) ⦃ n => n.val = 2 ^ 16 ⦄ := by
    step as ⟨n, en⟩
    rw [en, e16]; simp [U32.size, U32.numBits]
  unfold pick.small_sets pick.small_sets_loop
  refine spec_bind top fun n en => ?_
  refine span_loop steps32 _ (fun k (v : alloc.vec.Vec (U16 × U32)) => Lists v.val ((down 16 k).filter (·.length ≤ 5)) ∧ v.val.length ≤ k)
    _ _ _ _ (by simp [Lists, down]) ?_ ?_
  · rintro b it it' v - hb e ⟨⟨h1, h2⟩, h3⟩
    simp only [pick.small_sets_loop.body, e, bind_tc_ok]
    refine spec_bind top fun m em => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (ranks_of_spec i2) fun ⟨s, z, c⟩ ⟨r1, r2, r3⟩ => ?_
    dsimp only at r1 r2 r3 ⊢
    have ed : down 16 (b.val + 1) = down 16 b.val ++ [ranks 16 i2.val] := by
      rw [down, List.range_succ, List.map_append, e2, e1, em]; rfl
    rw [ed, List.filter_append]
    show spec (if z ≤ pick.MOVES then _ else _) _
    split
    · next d =>
      have d : (ranks 16 i2.val).length ≤ 5 := by rw [← r2, ← e5]; exact d
      step as ⟨v', ev⟩
      refine .inl ⟨_, rfl, ⟨?_, fun y hy => ?_⟩, by rw [ev]; simp; omega⟩
      · rw [ev, List.map_append, h1, List.filter_cons_of_pos (by simpa using d), List.filter_nil, ← r1]; rfl
      · rw [ev, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        exacts [h2 y hy, by rw [r1]; exact r3]
    · next d =>
      have d : ¬ (ranks 16 i2.val).length ≤ 5 := by rw [← r2, ← e5]; exact d
      refine (spec_ok _).2 (.inl ⟨_, rfl, ⟨?_, h2⟩, by omega⟩)
      rw [h1, List.filter_cons_of_neg (by simpa using d), List.filter_nil, List.append_nil]
  · rintro it it' v e h
    simp only [pick.small_sets_loop.body, e, bind_tc_ok]
    rw [show max (0#u32).val n.val = 2 ^ 16 by rw [← en]; simp] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem put_cost_spec (all : Slice (U16 × U32)) {L} (h : Lists all.val L) (hl : all.val.length ≤ 2 ^ 16) (c : U32)
    (out : alloc.vec.Vec U16) (ho : out.val.length ≤ 2 ^ 16) :
    pick.put_cost all c out ⦃ r => r.val.map read = out.val.map read ++ L.filter (cost · = c.val) ⦄ := by
  have big := @usize_big
  unfold pick.put_cost pick.put_cost_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U16) => r.val.length ≤ out.val.length + k ∧
    r.val.map read = out.val.map read ++ ((all.val.take k).map (read ·.1)).filter (cost · = c.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' r ha e ⟨h1, h2⟩
    have ha : a.val < all.val.length := by simpa using ha
    simp only [pick.put_cost_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index all a ha) fun ⟨s, i⟩ ey => ?_
    have ei : i.val = cost (read s) := h.2 (s, i) (ey ▸ get_mem ha)
    rw [take_succ_get _ _ ha, ← ey, List.map_append, List.filter_append, ← List.append_assoc, ← h2]
    show spec (if i = c then _ else _) _
    split
    · next d =>
      refine spec_bind (slice_index all a ha) fun ⟨s', i'⟩ ey' => ?_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ey.trans ey'.symm)
      show spec (alloc.vec.Vec.push r s >>= _) _
      step as ⟨r', er⟩
      refine ⟨_, rfl, by rw [er]; simp; omega, ?_⟩
      rw [er, List.map_append, List.map_singleton, List.map_singleton, List.filter_cons_of_pos (by simp [← ei, d]), List.filter_nil]
    · next d =>
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [List.map_singleton, List.filter_cons_of_neg (by simpa [← ei] using fun k => d (UScalar.eq_of_val_eq k)), List.filter_nil,
        List.append_nil]
  · rintro it it' r e ⟨-, h2⟩
    simp only [pick.put_cost_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h2, List.take_of_length_le (by simp), h.1]
theorem by_cost_spec (n : Usize) (all : alloc.vec.Vec (U16 × U32)) {L C} (h : Lists all.val L) (hl : all.val.length ≤ 2 ^ 16)
    (hn : n.val ≤ 4096 ∧ n.val ≤ (byCost L C).length) (hC : C ≤ 2 ^ 16) : pick.moves_loop n all (alloc.vec.Vec.new U16) 0#u32
      ⦃ r => n.val ≤ r.val.length ∧ r.val.map read <+: byCost L C ⦄ := by
  unfold pick.moves_loop
  refine loop.spec_decr_nat (fun y => C - y.2.val) (fun y => y.2.val ≤ C ∧ y.1.val.map read = byCost L y.2.val) _ _ _ ?_
    ⟨by simp, by simp [byCost]⟩
  rintro ⟨out, c⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold pick.moves_loop.body
  dsimp only
  split
  · next d =>
    have d : out.val.length < n.val := by simpa using d
    have lt : c.val < C := by
      refine lt_of_le_of_ne h1 fun k => ?_
      rw [← k, ← h2, List.length_map] at hn
      omega
    refine spec_bind (put_cost_spec _ (by rw [deref_val]; exact h) (by rw [deref_val]; exact hl) c out (by omega)) fun r er => ?_
    step as ⟨c', ec⟩
    exact ⟨by omega, by rw [er, ec, h2, byCost_succ], by omega⟩
  · next d =>
    exact (spec_ok _).2 ⟨by simpa using d, h2 ▸ byCost_prefix L h1⟩
theorem moves_spec {M : List (List ℕ)} (hM : M = byCost small 96) (n : Usize) (h : n.val ≤ 4096) (hn : 4096 ≤ M.length) :
    pick.moves n ⦃ v => v.length = n.val ∧ ∀ a < n.val, ∀ i, (v.val[a]!).val.testBit i ↔ i ∈ M[a]! ⦄ := by
  unfold pick.moves
  refine spec_bind small_sets_spec fun all ⟨h1, h2⟩ => ?_
  refine spec_bind (by_cost_spec n all (C := 96) h1 h2 ⟨h, hM ▸ h.trans hn⟩ (by norm_num)) fun r ⟨r1, t, r2⟩ => ?_
  rw [← hM] at r2
  step as ⟨v, ev⟩
  refine ⟨by show v.val.length = _; rw [ev, List.length_take]; omega, fun a ha i => ?_⟩
  have la : a < r.val.length := by omega
  rw [← mem_read, ← r2, ev, getElem!_pos (r.val.take n.val) a (by rw [List.length_take]; omega), List.getElem_take,
    getElem!_pos (_ ++ t) a (by simp; omega), List.getElem_append_left (by simpa using la), List.getElem_map]
end Sets
end Refine.RimeEarned
