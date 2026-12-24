import Refine.GlazeSamples.Proof.Weigh.New
/-! # Ranges, tables and the loops of the weighted sum -/
noncomputable section
namespace Refine.GlazeSamples.Score.Weighing
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_from_i64 fp_reduce fp_value fp_zero fp_one)
open _root_.Refine.GlazeSamples.Tags (All all_replicate sec_new sec_deref sec_mut room)
set_option maxRecDepth 4000
set_option exponentiation.threshold 400
open GlazeJoined (Words)
open GlazeJoined.Prover (ints_get)
open Glaze (fourOf)

theorem first_le (x : ℤ) (r : ℕ) (hr : r < 11) : first x r + ((ranges x)[r]?.getD ⟨[], 0, 0⟩).weights.length ≤ count x := by
  have l : (ranges x).length = 11 := rfl
  have := List.Sublist.sum_le_sum (((List.take_sublist_take_left (l := ranges x) (show r + 1 ≤ 11 by omega))).map (·.weights.length)) fun _ _ => Nat.zero_le _
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem (by omega)] at this
  rw [List.getElem?_eq_getElem (by omega), count, first, first]; simp at this ⊢; omega
variable {W : relation.weigh.Weights} {s G z lim ρ} (hW : Has W s G z lim ρ)
include hW in
theorem range_at (r : Usize) (j : ℕ) (e : r.val = j) (hj : j < 11) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice relation.values.Range) W.ranges r ⦃ x =>
    x.first.val = first s.row.slack j ∧ (⟨ints x.weights.val, x.least.val, x.free.val⟩ : Range) = (ranges s.row.slack)[j]?.getD ⟨[], 0, 0⟩ ⦄ := by
  have l : (ranges s.row.slack).length = 11 := rfl
  have h := hW.ranges
  have lv : W.ranges.val.length = 11 := by simpa [l] using congrArg List.length h
  step as ⟨x, ex⟩
  have := List.getElem_of_eq h (i := j) (by simp; omega)
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add, Prod.mk.injEq] at this
  subst e; rw [ex, List.getElem?_eq_getElem (by omega)]; exact this
variable [Quintic.Laws] {k : Slice field.K} {K : ℕ → Kq} (hk : AreE k.val (count s.row.slack) K) {d D} (hd : IsE d D)
include hW hk hd in
theorem value_spec (r : Usize) (j : ℕ) (e : r.val = j) (hj : j < 11) : W.value r k d ⦃ x => IsE x (value s K D j) ⦄ := by
  have top := first_le s.row.slack j hj
  have big : count s.row.slack ≤ Usize.max := hk.1 ▸ k.property
  unfold relation.weigh.Weights.value
  refine spec_bind (range_at hW r j e hj) fun a ⟨a1, a2⟩ => spec_bind (range_at hW r j e hj) fun b ⟨_, b2⟩ => ?_
  unfold value; dsimp only
  generalize (ranges s.row.slack)[j]?.getD ⟨[], 0, 0⟩ = R at *
  have e1 : ints a.weights.val = R.weights := congrArg Range.weights a2
  have la : a.weights.val.length = R.weights.length := by rw [← e1]; simp [ints]
  refine spec_bind (e_times hd _ R.least (congrArg Range.least b2)) fun o ho => ?_
  unfold relation.weigh.Weights.value_loop
  refine index_loop _ (fun n o => IsE o (R.least * D + ∑ i ∈ range n, R.weights[i]! * K (first s.row.slack j + i))) _ _ _ _ (by simp) (ho.to (by simp [mul_comm])) ?_ ?_
  · intro i it it' o hi en ho
    have hi : i.val < R.weights.length := la ▸ hi
    simp only [relation.weigh.Weights.value_loop.body, en, bind_tc_ok]
    step as ⟨p, ep⟩
    refine spec_bind (idx hk p (first s.row.slack j + i.val) (by omega) (by omega)) fun x hx => ?_
    step as ⟨w, ew⟩
    exact spec_bind (e_times hx w R.weights[i.val]! (by rw [← e1, ints_get _ _ (by omega), ew])) fun y hy => spec_bind (e_add ho hy) fun q hq =>
      (spec_ok _).2 ⟨_, rfl, hq.to (by rw [sum_range_succ]; ring)⟩
  · intro it it' o en ho
    simp only [relation.weigh.Weights.value_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, la ▸ ho⟩
omit [Quintic.Laws] in
theorem pick_spec {x d} {K : ℕ → Kq} {D b} (hx : IsE x (K b)) (hd : IsE d D) (h i : Usize) (j : ℕ) (e : i.val = j) (hj : j < 3) :
    relation.weigh.pick h i x d ⦃ r => IsE r (one K D b j h.val) ⦄ := by
  have bits : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  unfold relation.weigh.pick one
  step as ⟨a, ea⟩
  have t : a &&& 1#usize = 1#usize ↔ h.val.testBit j := by
    rw [UScalar.eq_equiv, UScalar.val_and, ea, e, show (1#usize).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp
  simp only [Std.lift, bind_tc_ok, t]; split <;> exact (spec_ok _).2 ‹_›
omit [Quintic.Laws] in
theorem four_are {a b c d : field.K} {x y z w} (ha : IsE a x) (hb : IsE b y) (hc : IsE c z) (hd : IsE d w) : AreE [a, b, c, d] 4 ([x, y, z, w].getD · 0) :=
  ⟨rfl, fun i hi => by have : i < 4 := hi; interval_cases i <;> assumption⟩
omit [Quintic.Laws] in
theorem amid {N} {t : Std.Array field.K N} {n f} (h : AreE t.val n f) (a b : Usize) (x m : ℕ) (ea : a.val = x) (eb : b.val = x + m) (hn : x + m ≤ n) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice field.K)) t ⟨a, b⟩ ⦃ r => AreE r.val m fun i => f (x + i) ⦄ :=
  mid (s := t.to_slice) (by simpa using h) a b x m ea eb hn
/-- The four lists of the lookups, after n turns. -/
def Parts (p : Std.Array (Std.Array field.K 8#usize) 4#usize) (n : ℕ) (f : ℕ → ℕ → Kq) : Prop :=
  All p.val 4 fun i a => AreE a.val 8 fun h => if h < n then f i h else 0
omit [Quintic.Laws] in
theorem parts_next {p f} {h : Usize} (hp : Parts p h.val f) {r0 r1 r2 r3 : Std.Array field.K 8#usize} {y0 y1 y2 y3 b0 b1 b2 b3} (e0 : r0 = p.val[0]'b0)
    (e1 : r1 = (p.set 0#usize (r0.set h y0)).val[1]'b1) (e2 : r2 = ((p.set 0#usize (r0.set h y0)).set 1#usize (r1.set h y1)).val[2]'b2)
    (e3 : r3 = (((p.set 0#usize (r0.set h y0)).set 1#usize (r1.set h y1)).set 2#usize (r2.set h y2)).val[3]'b3)
    (z0 : IsE y0 (f 0 h.val)) (z1 : IsE y1 (f 1 h.val)) (z2 : IsE y2 (f 2 h.val)) (z3 : IsE y3 (f 3 h.val)) :
    Parts ((((p.set 0#usize (r0.set h y0)).set 1#usize (r1.set h y1)).set 2#usize (r2.set h y2)).set 3#usize (r3.set h y3)) (h.val + 1) f := by
  have nx {i a y} (ha : AreE a 8 fun q => if q < h.val then f i q else 0) (hy : IsE y (f i h.val)) :
      AreE (a.set h.val y) 8 fun q => if q < h.val + 1 then f i q else 0 := (ha.set h.val hy).congr fun q _ => by
    by_cases c : q = h.val
    · subst c; rw [Function.update_self, if_pos (Nat.lt_succ_self _)]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  have lp := hp.1
  refine ⟨Std.Array.property _, fun j hj => ?_⟩
  have : j < 4 := lt_of_lt_of_eq hj (Std.Array.property _)
  interval_cases j
  · simpa [e0] using nx (hp.2 0 (by omega)) z0
  · simpa [e1] using nx (hp.2 1 (by omega)) z1
  · simpa [e2] using nx (hp.2 2 (by omega)) z2
  · simpa [e3] using nx (hp.2 3 (by omega)) z3
omit [Quintic.Laws] in
theorem regroup (T A B : ℕ → Kq) : ∑ h ∈ range 8, A h * ∑ q ∈ range 4, T (4 * h + q) * B q = ∑ u ∈ range 32, T u * (B (u % 4) * A (u / 4)) := by
  simp only [sum_range_succ, sum_range_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.mul_one]; ring
omit [Quintic.Laws] in
theorem one_div (K : ℕ → Kq) (D b i u) : one K D b i (u / 4) = one K D b (2 + i) u := by
  unfold one; rw [show 4 = 2 ^ 2 from rfl, Nat.testBit_div_two_pow, add_comm]
attribute [local irreducible] stage Finset.sum in
include hW hk hd in
theorem lookups_spec (big : 472 ≤ count s.row.slack) : W.lookups k d ⦃ r => IsE r
    (∑ u ∈ range 32, stage (tableJ s ρ) 5 u * (two K D 385 467 u * one K D 387 2 u * one K D 388 3 u * one K D 389 4 u) +
      K 466 * ∑ u ∈ range 32, stage (tableJ' s ρ) 5 u * (two K D 390 468 u * two K D 392 469 (u / 4) * one K D 394 4 u)) ⦄ := by
  have := room
  obtain ⟨t0, t1, et, h0, h1⟩ := hW.tables
  let P (b p q : ℕ) : Kq := [D, K b, K (b + 1), K p].getD q 0
  let f (i h : ℕ) : Kq := match i with
    | 0 => one K D 387 0 h * one K D 388 1 h * one K D 389 2 h | 1 => ∑ q ∈ range 4, stage (tableJ s ρ) 5 (4 * h + q) * P 385 467 q
    | 2 => P 392 469 (h % 4) * one K D 394 2 h | _ => ∑ q ∈ range 4, stage (tableJ' s ρ) 5 (4 * h + q) * P 390 468 q
  unfold relation.weigh.Weights.lookups
  simp only [relation.values.at.BITS, relation.values.at.E, relation.values.at.JOINS, relation.values.at.RADIUS, relation.values.at.TOP, zn, zd, bind_tc_ok, Std.lift]
  refine spec_bind (mid hk _ _ 385 10 rfl rfl (by omega)) fun b hb => ?_
  refine spec_bind (mid hk _ _ 467 3 rfl rfl (by omega)) fun p hp => ?_
  refine spec_bind (idx hb _ 0 rfl (by omega)) fun k1 hk1 => ?_
  refine spec_bind (idx hb _ 1 rfl (by omega)) fun k2 hk2 => ?_
  refine spec_bind (idx hp _ 0 rfl (by omega)) fun k3 hk3 => ?_
  refine spec_bind (idx hb _ 5 rfl (by omega)) fun k4 hk4 => ?_
  refine spec_bind (idx hb _ 6 rfl (by omega)) fun k5 hk5 => ?_
  refine spec_bind (idx hp _ 1 rfl (by omega)) fun k6 hk6 => ?_
  refine spec_bind (idx hb _ 7 rfl (by omega)) fun k7 hk7 => ?_
  refine spec_bind (idx hb _ 8 rfl (by omega)) fun k8 hk8 => ?_
  refine spec_bind (idx hp _ 2 rfl (by omega)) fun k9 hk9 => ?_
  have p0 : AreE _ 4 (P 385 467) := four_are hd hk1 hk2 hk3
  have p1 : AreE _ 4 (P 390 468) := four_are hd hk4 hk5 hk6
  have p2 : AreE _ 4 (P 392 469) := four_are hd hk7 hk8 hk9
  refine spec_bind (?_ : _ ⦃ (p : zeroize.Zeroizing _) => Parts p.val 8 f ⦄) fun p hp => ?_
  · unfold relation.weigh.Weights.lookups_loop
    refine index_loop _ (fun n (p : zeroize.Zeroizing _) => Parts p.val n f) _ _ _ _ (by simp) ⟨by simp, fun i hi => ?_⟩ ?_ ?_
    · simpa [-List.reduceReplicate] using (zeros 8).congr (g := fun _ => 0) fun _ _ => rfl
    · intro h it it' p hh en hp
      have hh : h.val < 8 := hh
      have lp := hp.1
      simp only [relation.weigh.Weights.lookups_loop.body, en, bind_tc_ok, zm, zd, Std.lift, uncurry_apply_pair]
      refine spec_bind (idx hb _ 2 rfl (by omega)) fun a ha => spec_bind (pick_spec (K := K) (b := 387) ha hd h _ 0 rfl (by omega)) fun a1 g1 =>
        spec_bind (idx hb _ 3 rfl (by omega)) fun a ha => spec_bind (pick_spec (K := K) (b := 388) ha hd h _ 1 rfl (by omega)) fun a2 g2 => spec_bind (e_mul g1 g2) fun a3 g3 =>
        spec_bind (idx hb _ 4 rfl (by omega)) fun a ha => spec_bind (pick_spec (K := K) (b := 389) ha hd h _ 2 rfl (by omega)) fun a4 g4 => spec_bind (e_mul g3 g4) fun y0 z0 => ?_
      step as ⟨r0, back0, e0, f0⟩; step as ⟨w0, q0⟩; step as ⟨tt, ett⟩
      obtain rfl : tt = t0 := by simp [ett, et]
      step as ⟨i, ei⟩; step as ⟨i1, ei1⟩; step as ⟨i2, ei2⟩
      refine spec_bind (amid h0 i i2 (4 * h.val) 4 (by omega) (by omega) (by omega)) fun s0 hs0 => ?_
      step as ⟨pa, epa⟩
      refine spec_bind (e_dot hs0 (g := P 385 467) (m := 4) (by simpa [epa] using p0) le_rfl (by omega)) fun y1 z1 => ?_
      step as ⟨r1, back1, e1, f1⟩; step as ⟨w1, q1⟩; step as ⟨i3, ei3⟩; step as ⟨pc, epc⟩
      refine spec_bind (aidx (f := P 392 469) (n := 4) (by simpa [epc] using p2) i3 (h.val % 4) ei3 (by omega)) fun a5 g5 => spec_bind (idx hb _ 9 rfl (by omega)) fun a ha =>
        spec_bind (pick_spec (K := K) (b := 394) ha hd h _ 2 rfl (by omega)) fun a6 g6 => spec_bind (e_mul g5 g6) fun y2 z2 => ?_
      step as ⟨r2, back2, e2, f2⟩; step as ⟨w2, q2⟩; step as ⟨tu, etu⟩
      obtain rfl : tu = t1 := by simp [etu, et]
      step as ⟨i4, ei4⟩; step as ⟨i5, ei5⟩; step as ⟨i6, ei6⟩
      refine spec_bind (amid h1 i4 i6 (4 * h.val) 4 (by omega) (by omega) (by omega)) fun s1 hs1 => ?_
      step as ⟨pb, epb⟩
      refine spec_bind (e_dot hs1 (g := P 390 468) (m := 4) (by simpa [epb] using p1) le_rfl (by omega)) fun y3 z3 => ?_
      step as ⟨r3, back3, e3, f3⟩; step as ⟨w3, q3⟩
      subst f0 f1 f2 f3 q0 q1 q2 q3
      exact ⟨_, rfl, parts_next hp e0 e1 e2 e3 z0 z1 z2 z3⟩
    · intro it it' p en hp
      simp only [relation.weigh.Weights.lookups_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hp⟩
  have lp := hp.1
  have g (i : Usize) (hi : i.val < 4) : Array.index_usize p.val i ⦃ a => AreE a.to_slice.val 8 (f i.val) ⦄ := by
    step as ⟨a, ea⟩
    simpa [ea] using (hp.2 i.val (by omega)).congr fun q hq => if_pos hq
  refine spec_bind (g _ (by simp)) fun a0 g0 => spec_bind (g _ (by simp)) fun a1 g1 => spec_bind (e_dot g0 g1 le_rfl (by omega)) fun x hx =>
    spec_bind (idx hk _ 466 rfl (by omega)) fun t ht => spec_bind (g _ (by simp)) fun a2 g2 => spec_bind (g _ (by simp)) fun a3 g3 =>
    spec_bind (e_dot g2 g3 le_rfl (by omega)) fun y hy => spec_bind (e_mul ht hy) fun u hu => spec_mono (e_add hx hu) fun r hr => hr.to ?_
  show ∑ h ∈ range 8, f 0 h * f 1 h + K 466 * ∑ h ∈ range 8, f 2 h * f 3 h = _
  simp only [f]; rw [regroup, regroup]
  simp only [one_div, P, two, mul_assoc]

include hk hd
omit hd in
theorem limbs_loop (n : Usize) (hn : n.val = count s.row.slack - 472) (t : zeroize.Zeroizing (alloc.vec.Vec field.K)) (lt : t.val.val.length = n.val) {a b A B} (ha : IsE a A)
    (hb : IsE b B) : relation.weigh.Weights.weigh_loop0 ⟨0#usize, n⟩ k t a b ⦃ r => AreE r.val.val n.val fun i =>
      K (472 + i) * (K (472 + i) - A) * (K (472 + i) * (K (472 + i) - A) + B) ⦄ := by
  have big : count s.row.slack ≤ Usize.max := hk.1 ▸ k.property
  unfold relation.weigh.Weights.weigh_loop0
  refine index_loop _ (fun j (t : zeroize.Zeroizing (alloc.vec.Vec field.K)) => All t.val.val n.val fun i x => i < j →
    IsE x (K (472 + i) * (K (472 + i) - A) * (K (472 + i) * (K (472 + i) - A) + B))) _ _ _ _ (by simp) ⟨lt, fun _ _ h => by simp at h⟩ ?_ ?_
  · intro i it it' t hi en h
    have := h.1
    have : 472 + i.val ≤ Usize.max := by omega
    simp only [relation.weigh.Weights.weigh_loop0.body, en, bind_tc_ok, zm, relation.values.at.LIMBS, uncurry_apply_pair]
    step as ⟨p, ep⟩
    refine spec_bind (idx hk p (472 + i.val) ep (by omega)) fun x hx => ?_
    step as ⟨q, eq⟩
    refine spec_bind (idx hk q (472 + i.val) eq (by omega)) fun y hy => spec_bind (e_sub hy ha) fun u hu => spec_bind (e_mul hx hu) fun v hv =>
      spec_bind (e_add hv hb) fun w hw => spec_bind (e_mul hv hw) fun o ho => ?_
    step as ⟨_, back, _, eb⟩
    exact ⟨_, rfl, by simp only [eb, alloc.vec.Vec.set_val_eq]; exact h.set (fun _ => ho) fun j _ ne y hy lt => hy (by omega)⟩
  · intro it it' t en h
    simp only [relation.weigh.Weights.weigh_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, fun i hi => h.2 i hi (h.1 ▸ hi)⟩
theorem bits_loop (big : 472 ≤ count s.row.slack) (t : zeroize.Zeroizing (Std.Array field.K 23#usize)) (ht : AreE t.val.val 23 fun _ => 0) :
    relation.weigh.Weights.weigh_loop1 ⟨0#usize, 11#usize⟩ k d t ⦃ r => AreE r.val.val 23 fun i =>
      if i < 11 then K (if i < 10 then 385 + i else 471) * (K (if i < 10 then 385 + i else 471) - D) else 0 ⦄ := by
  have := room
  unfold relation.weigh.Weights.weigh_loop1
  refine index_loop _ (fun j (t : zeroize.Zeroizing (Std.Array field.K 23#usize)) => AreE t.val.val 23 fun i =>
    if i < j then K (if i < 10 then 385 + i else 471) * (K (if i < 10 then 385 + i else 471) - D) else 0) _ _ _ _ (by simp) (ht.congr (by simp)) ?_ ?_
  · intro i it it' t hi en h
    have hi : i.val < 11 := hi
    simp only [relation.weigh.Weights.weigh_loop1.body, en, bind_tc_ok, zm, relation.values.at.BITS, relation.values.at.BETA, relation.weigh.rule.BETA, uncurry_apply_pair]
    refine spec_bind (?_ : _ ⦃ x => IsE x (K (if i.val < 10 then 385 + i.val else 471)) ⦄) fun x hx => spec_bind (e_sub hx hd) fun u hu => spec_bind (e_mul hx hu) fun v hv =>
      spec_bind (upd h i _ rfl (by omega) hv) fun o ho => (spec_ok _).2 ⟨_, rfl, ho.congr fun q _ => ?_⟩
    · split
      · rw [if_pos (by scalar_tac)]; step as ⟨p, ep⟩; exact idx hk p _ ep (by scalar_tac)
      · rw [if_neg (by scalar_tac)]; exact idx hk _ _ rfl (by omega)
    · by_cases c : q = i.val
      · subst c; rw [Function.update_self, if_pos (Nat.lt_succ_self _)]
      · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' t en h
    simp only [relation.weigh.Weights.weigh_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem joins_loop (big : 472 ≤ count s.row.slack) (t : zeroize.Zeroizing (Std.Array field.K 23#usize)) {f} (ht : AreE t.val.val 23 f) :
    relation.weigh.Weights.weigh_loop2 ⟨0#usize, 3#usize⟩ k d t ⦃ r => AreE r.val.val 23 fun i =>
      if 12 ≤ i ∧ i < 15 then K (455 + i) * D - K (385 + [0, 5, 7][i - 12]!) * K (385 + [0, 5, 7][i - 12]! + 1) else f i ⦄ := by
  have := room
  unfold relation.weigh.Weights.weigh_loop2
  refine index_loop _ (fun j (t : zeroize.Zeroizing (Std.Array field.K 23#usize)) => AreE t.val.val 23 fun i =>
    if 12 ≤ i ∧ i < 12 + j then K (455 + i) * D - K (385 + [0, 5, 7][i - 12]!) * K (385 + [0, 5, 7][i - 12]! + 1) else f i) _ _ _ _ (by simp)
    (ht.congr fun i _ => (if_neg (by simp)).symm) ?_ ?_
  · intro p it it' t hp en h
    have hp : p.val < 3 := hp
    simp only [relation.weigh.Weights.weigh_loop2.body, en, bind_tc_ok, zm, relation.values.at.BITS, relation.values.at.JOINS, relation.weigh.rule.JOINS, uncurry_apply_pair]
    step as ⟨i, ei⟩
    have vi : i.val = [0, 5, 7][p.val]! ∧ i.val ≤ 7 := by
      obtain q | q | q : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 := by omega
      all_goals simp [ei, q]
    step as ⟨b, eb⟩; step as ⟨j, ej⟩
    refine spec_bind (idx hk j (455 + (12 + p.val)) (by scalar_tac) (by omega)) fun a ha => spec_bind (e_mul ha hd) fun a1 h1 =>
      spec_bind (idx hk b (385 + [0, 5, 7][p.val]!) (by scalar_tac) (by omega)) fun c hc => ?_
    step as ⟨b1, eb1⟩
    refine spec_bind (idx hk b1 (385 + [0, 5, 7][p.val]! + 1) (by scalar_tac) (by omega)) fun e he => spec_bind (e_mul hc he) fun a2 h2 => spec_bind (e_sub h1 h2) fun a3 h3 => ?_
    step as ⟨q, eq⟩
    refine spec_bind (upd h q (12 + p.val) eq (by omega) h3) fun o ho => (spec_ok _).2 ⟨_, rfl, ho.congr fun x _ => ?_⟩
    by_cases c : x = 12 + p.val
    · subst c; rw [Function.update_self, if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' t en h
    simp only [relation.weigh.Weights.weigh_loop2.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
omit hd in
theorem link_loop (big : 472 ≤ count s.row.slack) (a : Std.Array glaze_proof.field.Fp 4#usize) (wa : Words a.val) (c : alloc.vec.Vec field.K) (hc : AreE c.val 87 ρ) {x X} (hx : IsE x X) :
    relation.weigh.Weights.weigh_loop3 ⟨0#usize, 4#usize⟩ a k c x ⦃ r => IsE r (X + ∑ j : Fin 4, ρ (24 + j) * (K (396 + j) + K 395 * inK (fourOf a j))) ⦄ := by
  have := room
  unfold relation.weigh.Weights.weigh_loop3
  refine index_loop _ (fun n x => IsE x (X + ∑ j : Fin 4, if j.val < n then ρ (24 + j) * (K (396 + j) + K 395 * inK (fourOf a j)) else 0)) _ _ _ _ (by simp) (hx.to (by simp)) ?_ ?_
  · intro j it it' x hj en hx
    have hj : j.val < 4 := hj
    simp only [relation.weigh.Weights.weigh_loop3.body, en, bind_tc_ok, relation.values.at.MU, relation.values.at.E, relation.weigh.rule.LINK]
    refine four_at a wa j hj fun f hf => ?_
    step as ⟨p, ep⟩
    refine spec_bind (vidx hc p (24 + j.val) ep (by omega)) fun u hu => ?_
    step as ⟨q, eq⟩
    refine spec_bind (idx hk q (396 + j.val) eq (by omega)) fun v hv => spec_bind (idx hk _ 395 rfl (by omega)) fun w hw => spec_bind (e_scale hw hf) fun y hy =>
      spec_bind (e_add hv hy) fun y1 h1 => spec_bind (e_mul hu h1) fun y2 h2 => spec_bind (e_add hx h2) fun y3 h3 => (spec_ok _).2 ⟨_, rfl, h3.to ?_⟩
    generalize j.val = n at hj ⊢
    interval_cases n <;> simp [Fin.sum_univ_four] <;> ring
  · intro it it' x en hx
    simp only [relation.weigh.Weights.weigh_loop3.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.to (by simp)⟩

end Refine.GlazeSamples.Score.Weighing
