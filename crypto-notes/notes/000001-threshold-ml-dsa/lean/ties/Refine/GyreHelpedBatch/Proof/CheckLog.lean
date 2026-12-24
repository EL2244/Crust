import Refine.GyreHelpedBatch.Statement.Check
import Refine.GyreHelpedBatch.Proof.Coin
import GyreHelped.Engine.Proof.Check.Bounded
/-! # The schedule of folds, the counts and the log -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

variable [Wide]

theorem schedule_bound : ∀ fuel len, (scheduleTo fuel len).length ≤ fuel ∧ ∀ K ∈ scheduleTo fuel len, 1 ≤ K ∧ K ≤ 16
  | 0, _ => by simp [scheduleTo]
  | fuel + 1, len => by
    have := schedule_bound fuel ((len + 15) / 16)
    unfold scheduleTo
    split_ifs with c
    · exact ⟨by simpa using this.1, by simpa using this.2⟩
    · simp; omega
theorem schedule_spec (pairs : Usize) (h : pairs.val ≤ 2 ^ 28) : check.schedule pairs ⦃ r => nats r.val = scheduleTo 8 pairs ⦄ := by
  have := Wide.max
  have inner (len : Usize) (h1 : 1 ≤ len.val) (h2 : len.val ≤ 2 ^ 28) : check.schedule_loop (alloc.vec.Vec.new Usize) len ⦃ o l =>
      o.val.length ≤ 8 ∧ nats o.val ++ [l.val] = scheduleTo 8 len ⦄ := by
    unfold check.schedule_loop
    refine loop.spec_decr_nat (fun x => x.2.val) (fun x => ∃ f, x.1.val.length + f = 7 ∧ 1 ≤ x.2.val ∧ x.2.val ≤ 16 ^ (f + 1) ∧
      nats x.1.val ++ scheduleTo (f + 1) x.2.val = scheduleTo 8 len) _ _ _ ?_ ⟨7, by simp, h1, by simp; omega, by simp [nats]⟩
    rintro ⟨o, l⟩ ⟨f, e, l1, l2, e2⟩
    dsimp only at e l1 l2 e2
    simp only [check.schedule_loop.body, check.CHUNKS]
    split
    · rename_i c
      have c : 16 < l.val := c
      step as ⟨o', ho⟩
      step as ⟨l', hl⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by cases f <;> simp_all; omega⟩
      have hl : l'.val = (l.val + 15) / 16 := by simpa using hl
      refine ⟨⟨f, by simp [ho]; omega, by omega, by rw [pow_succ] at l2; omega, ?_⟩, by omega⟩
      rw [← e2, ho, hl, scheduleTo.eq_2 _ (f + 1), if_pos c]
      simp [nats]
    · rename_i c
      have c : ¬ 16 < l.val := c
      simp only [WP.spec_ok]
      refine ⟨by omega, ?_⟩
      rw [← e2, scheduleTo, if_neg c, max_eq_left l1]
  unfold check.schedule
  split
  · rename_i c
    simp only [bind_tc_ok]
    step with inner 1#usize (by simp) (by simp) as ⟨o, l, h1, h2⟩
    step as ⟨r, hr⟩
    subst c
    rw [hr, nats_append]
    exact h2
  · rename_i c
    simp only [bind_tc_ok]
    step with inner pairs (Nat.pos_of_ne_zero fun e => c (UScalar.eq_of_val_eq e)) h as ⟨o, l, h1, h2⟩
    step as ⟨r, hr⟩
    rw [hr, nats_append]
    exact h2
omit [Wide] in
theorem coin_sharings_spec (k : Usize) (h : 1 ≤ k.val) : engine.coin_sharings k ⦃ r => r.val = coinShares k ⦄ := by
  unfold engine.coin_sharings
  step as ⟨r, hr⟩
  simpa [coinShares] using hr
omit [Wide] in
theorem map_sum_range {α M : Type} [Inhabited α] [AddCommMonoid M] (f : α → M) : ∀ l : List α,
    (l.map f).sum = ∑ i ∈ range l.length, f l[i]!
  | [] => by simp
  | a :: l => by simp [sum_range_succ', map_sum_range f l, add_comm]
omit [Wide] in
theorem kept_sum (s : List ℕ) : (s.dropLast.map fun K => 2 * K - 2).sum + (s.getLast?.map (2 * ·)).getD 0 =
    ∑ f ∈ range s.length, if f + 1 = s.length then 2 * s[f]! else 2 * s[f]! - 2 := by
  rcases s.eq_nil_or_concat with rfl | ⟨t, a, rfl⟩
  · simp
  · simp only [List.concat_eq_append, List.dropLast_concat, List.getLast?_concat, List.length_append, List.length_singleton,
      sum_range_succ, if_true, Option.map_some, Option.getD_some]
    congr 1
    · rw [map_sum_range]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [if_neg (by omega), getElem!_pos (t ++ [a]) i (by simp; omega), List.getElem_append_left this, getElem!_pos]
    · simp
theorem check_counts_spec (k pairs : Usize) (h : pairs.val ≤ 2 ^ 28) (h1 : 1 ≤ k.val) :
    engine.check_counts k pairs ⦃ a b => (a.val, b.val) = checkCounts k pairs ⦄ := by
  have := Wide.max
  unfold engine.check_counts engine.check_counts_loop
  step with schedule_spec pairs h as ⟨plan, hp⟩
  obtain ⟨b1, b2⟩ := schedule_bound 8 pairs.val
  have hl : plan.val.length = (scheduleTo 8 pairs.val).length := by rw [← hp]; simp [nats]
  have cell (i : ℕ) (hi : i < plan.val.length) : plan.val[i]!.val = (scheduleTo 8 pairs.val)[i]! ∧ 1 ≤ plan.val[i]!.val ∧
      plan.val[i]!.val ≤ 16 := by
    have e : plan.val[i]!.val = (scheduleTo 8 pairs.val)[i]'(hl ▸ hi) := by simp [← hp, nats, hi]
    exact ⟨by rw [e, getElem!_pos], e ▸ b2 _ (List.getElem_mem _)⟩
  refine WP.spec_bind (index_loop _ (fun f (s : Usize) => s.val ≤ 32 * f ∧ s.val = ∑ j ∈ range f,
    if j + 1 = (scheduleTo 8 pairs.val).length then 2 * (scheduleTo 8 pairs.val)[j]! else 2 * (scheduleTo 8 pairs.val)[j]! - 2)
    (fun s => s.val ≤ 256 ∧ s.val = ((scheduleTo 8 pairs.val).dropLast.map fun K => 2 * K - 2).sum +
      ((scheduleTo 8 pairs.val).getLast?.map (2 * ·)).getD 0) _ _ _ (by simp) (by simp) ?_ ?_) fun s hs => ?_
  · rintro f it it' s hf e ⟨g1, g2⟩
    have hf : f.val < plan.val.length := by simpa using hf
    obtain ⟨c1, c2, c3⟩ := cell _ hf
    simp only [engine.check_counts_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step as ⟨i, hi⟩
    split
    · rename_i c
      have c : f.val + 1 = (scheduleTo 8 pairs.val).length := by rw [← hi, c, ← hl]; simp
      simp only [bind_assoc_eq]
      step with vec_get as ⟨u, hu⟩
      step as ⟨m, hm⟩
      step as ⟨t, ht⟩
      exact ⟨_, rfl, by scalar_tac, by rw [sum_range_succ, if_pos c, ht, hm, hu, g2, c1]⟩
    · rename_i c
      have c : f.val + 1 ≠ (scheduleTo 8 pairs.val).length := fun e => c (UScalar.eq_of_val_eq (by rw [hi, e, ← hl]; simp))
      simp only [bind_assoc_eq]
      step with vec_get as ⟨u, hu⟩
      step as ⟨m, hm⟩
      step as ⟨m', hm'⟩
      step as ⟨t, ht⟩
      exact ⟨_, rfl, by scalar_tac, by rw [sum_range_succ, if_neg c, ht, hm', hm, hu, g2, c1]⟩
  · rintro it it' s e ⟨g1, g2⟩
    simp only [engine.check_counts_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, by simp at g1; omega, ?_⟩
    rw [kept_sum, g2, ← hl]; simp
  · step as ⟨i2, e2⟩
    step with coin_sharings_spec k h1 as ⟨c, ec⟩
    have hc : c.val ≤ 16 := by
      rw [ec, coinShares]; exact Nat.div_le_of_le_mul (by have : k.val ≤ k.val * 16 - 15 := by omega
                                                          omega)
    have e2' : i2.val = (scheduleTo 8 pairs.val).length + 1 := by rw [e2, ← hl]; simp
    have : i2.val * c.val ≤ 9 * 16 := Nat.mul_le_mul (by omega) hc
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨d, ed⟩
    step as ⟨d1, ed1⟩
    step as ⟨d2, ed2⟩
    step as ⟨d3, ed3⟩
    simp only [checkCounts, schedule_min, ed3, ed2, ed1, ed, eb, ea, e2', ec, hs.2]
theorem counts : Counts := fun pairs h => ⟨by rw [schedule_to 8 _ (by omega) (by omega)]; exact schedule_spec pairs h, fun k h1 _ => ⟨coin_sharings_spec k h1, check_counts_spec k pairs h h1⟩⟩

/-! ## The log -/
omit [Wide] in
theorem room_spec {T : Type} (c z) (v : alloc.vec.Vec T) (more least : Usize) (h : v.val.length + more.val ≤ Usize.max) :
    shows.make_room c z v more least ⦃ r => r = v ⦄ := by
  unfold shows.make_room
  step as ⟨i, hi⟩
omit [Wide] in
theorem IsLog.lengths {x l} (h : IsLog x l) : x.xs.val.length = pairsOf l ∧ x.ys.val.length = pairsOf l ∧
    x.starts.val.length = l.length ∧ x.lin.val.length = l.length ∧ x.res.val.length = l.length :=
  ⟨by simpa [pairsOf] using h.xs.length, by simpa [pairsOf] using h.ys.length, by simpa [nats] using congrArg List.length h.starts,
    by simpa using h.lin.length, by simpa using h.res.length⟩
theorem widen_spec {x l} (h : IsLog x l) (h1 : l.length < 2 ^ 25) (h2 : pairsOf l < 2 ^ 57) (s p t : Usize) (hs : s.val < 2 ^ 60)
    (hp : p.val < 2 ^ 60) (ht : t.val ≤ 2) : x.widen s p t ⦃ x' => x' = x ⦄ := by
  have := Wide.max
  obtain ⟨l1, l2, -, l4, l5⟩ := h.lengths
  have b1 : t.val * x.xs.val.length ≤ 2 * 2 ^ 57 := Nat.mul_le_mul ht (by omega)
  have b2 : t.val * x.lin.val.length ≤ 2 * 2 ^ 57 := Nat.mul_le_mul ht (by omega)
  simp only [check.Log.widen, check.Log.shows, check.Log.pairs, bind_tc_ok]
  step as ⟨i, hi⟩
  step with room_spec as ⟨v, hv⟩
  step as ⟨i1, hi1⟩
  step with room_spec as ⟨v1, hv1⟩
  step as ⟨i2, hi2⟩
  step with room_spec as ⟨v2, hv2⟩
  step as ⟨i3, hi3⟩
  step with room_spec as ⟨v3, hv3⟩
  subst hv hv1 hv2 hv3
  rfl
theorem reserve_spec {x l} (h : IsLog x l) (h1 : l.length < 2 ^ 25) (h2 : pairsOf l < 2 ^ 57) (v : Slice shows.Show)
    (hv : v.val.length < 2 ^ 25) (hs : ∀ s ∈ v.val, Small s.pairs.val) : x.reserve v ⦃ x' => x' = x ⦄ := by
  have := Wide.max
  unfold check.Log.reserve check.Log.reserve_loop
  refine WP.spec_bind (index_loop _ (fun k (s : Usize) => s.val ≤ k * 2 ^ 32) (fun s => s.val < 2 ^ 60) _ _ _ (by simp) (by simp) ?_ ?_)
    fun s hs => widen_spec h h1 h2 _ _ _ (by simp; omega) hs (by simp)
  · intro i it it' s hi e g
    have hi : i.val < v.val.length := by simpa using hi
    simp only [check.Log.reserve_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, hu⟩
    have : u.pairs.val.length < 2 ^ 32 := hs u (hu ▸ List.getElem_mem _)
    step as ⟨t, ht⟩
    exact ⟨_, rfl, by simp at ht; omega⟩
  · intro it it' s e g
    simp only [check.Log.reserve_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, by simp at g; omega⟩
theorem record_spec {x l} (h : IsLog x l) (h1 : l.length < 2 ^ 25) (h2 : pairsOf l < 2 ^ 57) {s y} (r : U32) {p : Fq} (hs : IsShow s y)
    (hy : Small y.pairs) (hr : r.val = p.val) : x.record s r ⦃ x' => IsLog x' (l ++ [(y, p)]) ⦄ := by
  have := Wide.max
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  have ls : s.pairs.val.length < 2 ^ 32 := by have := hs.left.length; simp only [List.length_map] at this; rw [this]; exact hy
  unfold check.Log.record check.Log.record_loop
  step with widen_spec h h1 h2 1#usize s.pairs.len 2#usize (by simp) (by simp; omega) (by simp) as ⟨x', hx⟩
  subst hx
  step as ⟨st, hst⟩
  refine WP.spec_bind (index_loop _ (fun k (t : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    t.1.val = x'.xs.val ++ (s.pairs.val.take k).map (·.1) ∧ t.2.val = x'.ys.val ++ (s.pairs.val.take k).map (·.2))
    (fun t => t.1.val = x'.xs.val ++ s.pairs.val.map (·.1) ∧ t.2.val = x'.ys.val ++ s.pairs.val.map (·.2)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun t ht => ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨g1, g2⟩
    have hi : i.val < s.pairs.val.length := by simpa using hi
    dsimp only at g1 g2
    have la : a.val.length < Usize.max := by rw [g1]; simp; omega
    have lb : b.val.length < Usize.max := by rw [g2]; simp; omega
    simp only [check.Log.record_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step as ⟨u1, u2, hu⟩
    step as ⟨a', ha⟩
    step as ⟨w1, w2, hw⟩
    step as ⟨b', hb⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [ha, g1, List.take_succ_eq_append_getElem hi, ← hu, List.map_append, List.append_assoc, List.map_singleton]
    · simp only [hb, g2, List.take_succ_eq_append_getElem hi, ← hw, List.map_append, List.append_assoc, List.map_singleton]
  · rintro it it' ⟨a, b⟩ e g
    simp only [check.Log.record_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, by simpa using g⟩
  · obtain ⟨a, b⟩ := t
    simp only [Std.uncurry_apply_pair]
    step as ⟨v3, h3⟩
    step as ⟨v4, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [ht.1] using h.xs.append hs.left
    · simpa [ht.2] using h.ys.append hs.right
    · dsimp only
      rw [hst, nats_append, h.starts, List.length_append, List.length_singleton, List.range_succ, List.map_append]
      congr 1
      · exact List.map_congr_left fun t ht => by rw [List.take_append_of_le_length (List.mem_range.1 ht).le]
      · simp [nats, l1, pairsOf]
    · simpa [h3] using h.lin.push hs.lin
    · simpa [h4] using h.res.push hr
theorem logs : Logs := by
  refine ⟨?_, fun x l h h1 h2 => ⟨?_, reserve_spec h h1 h2, fun s y r p hs hy hr => record_spec h h1 h2 r hs hy hr⟩⟩
  · simp only [check.Log.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, WP.spec_ok]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simpa [check.Log.pairs] using h.lengths.1
end Refine.GyreHelpedBatch
