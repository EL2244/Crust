import Aggregate.Inner.Statement.Count
import Rust.Registry.Funs.Code
import Rust.Std.Spec
open Aggregate.Iop.Inner

/-! # Arithmetic modulo a prime below 2^32, and the points of a coset -/

namespace Refine.Registry.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow aggregate_registry Rust

@[step] theorem u64_of_u32_spec (x : U32) : lift (core.convert.num.FromU64U32.from x) ⦃ y => y.val = x.val ⦄ := by
  refine (spec_ok _).2 ?_
  simp only [core.convert.num.FromU64U32.from]
  show (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.bv.isLt.trans_le (by decide))]

@[step] theorem mul_spec (Q : U64) (a b : U32) (hQ : 0 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) :
    code.mul Q a b ⦃ r => r.val = a.val * b.val % Q.val ⦄ := by
  unfold code.mul
  have ha := a.hBounds; have hb := b.hBounds
  step as ⟨i, vi⟩
  step as ⟨i1, vi1⟩
  have hab : a.val * b.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  step as ⟨i2, ei2⟩
  step as ⟨i3, ei3⟩
  try simp only [spec_ok]
  rw [UScalar.cast_val_eq, ei3, ei2, vi, vi1]
  have : a.val * b.val % Q.val < Q.val := Nat.mod_lt _ hQ
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem val_of_cast {n : ℕ} [NeZero n] {r x : ℕ} (hr : r < n) (h : (r : ZMod n) = x) : r = x % n := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at this

@[step] theorem power_spec (Q : U64) (a : U32) (e : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) :
    code.power Q a e ⦃ r => r.val = a.val ^ e.val % Q.val ⦄ := by
  have : NeZero Q.val := ⟨by omega⟩
  unfold code.power code.power_loop
  refine loop.spec_decr_nat (fun x => x.2.2.val)
    (fun x => x.1.val < Q.val ∧ (x.1.val : ZMod Q.val) * (x.2.1.val : ZMod Q.val) ^ x.2.2.val = (a.val : ZMod Q.val) ^ e.val)
    _ _ _ ?_ ⟨by simp; omega, by simp⟩
  rintro ⟨out, sq, rest⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold code.power_loop.body
  split_ifs with c
  · have hc : 0 < rest.val := by scalar_tac
    step as ⟨i, ei⟩
    have hr : rest.val = 2 * (rest.val / 2) + rest.val % 2 := by omega
    split_ifs with c2
    · step as ⟨o, eo⟩
      step as ⟨s, es⟩
      step as ⟨r, er⟩
      have c2' : rest.val % 2 = 1 := by rw [← ei, c2]; rfl
      refine ⟨by rw [eo]; exact Nat.mod_lt _ (by omega), ?_, by rw [er]; omega⟩
      rw [← h2, eo, es, er, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
      conv_rhs => rw [hr, c2', pow_succ, pow_mul]
      ring
    · step as ⟨s, es⟩
      step as ⟨r, er⟩
      have c2' : rest.val % 2 = 0 := by
        have : i.val ≠ 1 := fun h => c2 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      refine ⟨h1, ?_, by rw [er]; omega⟩
      rw [← h2, es, er, ZMod.natCast_mod, Nat.cast_mul]
      conv_rhs => rw [hr, c2', add_zero, pow_mul]
      ring
  · simp only [spec_ok]
    have : rest.val = 0 := by scalar_tac
    rw [this, pow_zero, mul_one, ← Nat.cast_pow] at h2
    exact val_of_cast h1 h2

theorem brv13_lt (y : ℕ) : brv13 y < 8192 := by
  unfold brv13
  calc ∑ i ∈ Finset.range 13, (if y.testBit i then 2 ^ (12 - i) else 0) ≤ ∑ i ∈ Finset.range 13, 2 ^ (12 - i) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ < 8192 := by decide

theorem next_i32_some (r : core.ops.range.Range I32) (h : r.start.val < r.end.val) :
    ∃ s : I32, s.val = r.start.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepI32 r = ok (some r.start, ⟨s, r.end⟩) := by
  have h2 : r.start.val + (1#usize : Usize).val ≤ IScalar.max .I32 := by
    have := r.end.hBounds; simp only [IScalar.max, IScalarTy.numBits] at *; scalar_tac
  refine ⟨IScalar.ofIntCore (r.start.val + (1#usize : Usize).val) (by scalar_tac), by simp, ?_⟩
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt,
    core.clone.impls.CloneI32.clone, core.iter.range.IScalarStep.forward_checked, dif_pos h2]
  simp [h]

theorem next_i32_none (r : core.ops.range.Range I32) (h : ¬ r.start.val < r.end.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 r = ok (none, r) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt]
  simp [h]

/-- The first k terms of brv13. -/
def brvPart (y k : ℕ) : ℕ := ∑ i ∈ Finset.range k, (if y.testBit i then 2 ^ (12 - i) else 0)

theorem testBit_div (y k : ℕ) : y.testBit k = decide (y / 2 ^ k % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ k) with h | h <;> simp [h]

theorem brvPart_le (y k : ℕ) (hk : k ≤ 13) : brvPart y k ≤ 8191 :=
  calc brvPart y k ≤ ∑ i ∈ Finset.range 13, (if y.testBit i then 2 ^ (12 - i) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    _ ≤ ∑ i ∈ Finset.range 13, 2 ^ (12 - i) := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = 8191 := by decide

@[step] theorem reversed_spec (y : Usize) (hy : y.val < 8192) :
    code.reversed y ⦃ r => r.val = brv13 y.val ⦄ := by
  unfold code.reversed code.reversed_loop
  refine loop.spec_decr_nat (fun x => (13 - x.1.start.val).toNat)
    (fun x => x.1.end.val = 13 ∧ 0 ≤ x.1.start.val ∧ x.1.start.val ≤ 13 ∧ x.2.val = brvPart y.val x.1.start.val.toNat)
    _ _ _ ?_ ⟨by simp, by simp, by simp, by simp [brvPart]⟩
  rintro ⟨it, out⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  unfold code.reversed_loop.body
  by_cases c : it.start.val < it.end.val
  · obtain ⟨s, es, e⟩ := next_i32_some it c
    simp only [e, bind_tc_ok]
    have hs : it.start.val < 13 := by omega
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    step as ⟨i4, ei4⟩
    step as ⟨i5, ei5⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, it.start.val = k := ⟨it.start.val.toNat, by omega⟩
    have hk13 : k < 13 := by omega
    have v1 : i1.val = y.val := by rw [ei1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have v3 : i3.val = y.val / 2 ^ k % 2 := by
      rw [ei3, UScalar.val_and, ei2, v1, hk, Int.toNat_natCast, Nat.shiftRight_eq_div_pow]; simp [Nat.and_one_is_mod]
    have v4 : (i4.val).toNat = 12 - k := by rw [ei4, hk]; omega
    have bit : (if y.val.testBit k then 2 ^ (12 - k) else 0) = i5.val := by
      rw [ei5, v4, v3, testBit_div, Nat.shiftLeft_eq]
      have : y.val / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have p : 2 ^ (12 - k) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have p2 : 2 ^ (12 - k) < 2 ^ 64 := lt_of_le_of_lt p (by norm_num)
      interval_cases h : y.val / 2 ^ k % 2 <;> simp [U64.size, U64.numBits, UScalarTy.numBits] <;>
        exact (Nat.mod_eq_of_lt (p2.trans_eq (by norm_num))).symm
    have hb : out.val + i5.val ≤ 8191 + 4096 := by
      have := brvPart_le y.val (it.start.val.toNat) (by omega)
      have p : 2 ^ (12 - k) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [h4, ← bit]; split_ifs <;> omega
    step as ⟨o, eo⟩
    refine ⟨h1, by omega, by omega, ?_, by omega⟩
    rw [eo, h4, es, hk, show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast, brvPart, brvPart,
      Finset.sum_range_succ, bit]
  · simp only [next_i32_none it c, bind_tc_ok]
    refine (spec_ok _).2 ?_
    have : it.start.val = 13 := by omega
    show out.val = _
    rw [h4, this]; rfl

/-- Point y of coset k, as a number below Q. -/
def pointAt (Q g k y : ℕ) : ℕ := g ^ (k + brv13 y * ((Q - 1) / 8192)) % Q

theorem coset_points_spec (Q : U64) (g : U32) (k : Usize) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32)
    (hk : k.val < 2 ^ 32) (p : alloc.vec.Vec U32) (hp : p.val = []) :
    code.coset_loop0 Q ⟨0#usize, code.POINTS⟩ g k p ⦃ r =>
      r.val.map (·.val) = (List.range 8192).map (pointAt Q.val g.val k.val) ⦄ := by
  unfold code.coset_loop0
  have hP : code.POINTS.val = 8192 := by simp [code.POINTS]
  refine index_loop _ (fun y (v : alloc.vec.Vec U32) => v.val.map (·.val) = (List.range y).map (pointAt Q.val g.val k.val))
    _ _ _ _ (by simp) (by simp [hp]) ?_ ?_
  · rintro y it it' v hy e h1
    rw [hP] at hy
    unfold code.coset_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i, ei⟩
    have vi : i.val = k.val := by rw [ei, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    have b3 : i3.val ≤ 2 ^ 32 / 8192 := by rw [ei3, ei2]; exact Nat.div_le_div_right (by omega)
    have b1 : i1.val < 8192 := by rw [ei1]; exact brv13_lt _
    have b4 := Nat.mul_le_mul (le_of_lt b1) b3
    step as ⟨i4, ei4⟩
    step as ⟨i5, ei5⟩
    step as ⟨i6, ei6⟩
    have hl : v.val.length < 8192 := by have := congrArg List.length h1; simp at this; omega
    step as ⟨v', ev'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev', List.map_append, h1, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil]
    rw [ei6, ei5, ei4, ei3, ei2, ei1, vi, pointAt]
  · rintro it it' v e h1
    unfold code.coset_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [h1, hP]⟩

/-- The values at which the transform splits, for points P. -/
def splitsOf (Q : ℕ) (P : ℕ → ℕ) (levels : ℕ) : List ℕ :=
  0 :: (List.range levels).flatMap fun s => (List.range (2 ^ s)).map fun j => P (j * 2 ^ (13 - s)) ^ 2 ^ (12 - s) % Q

theorem splitsOf_length (Q : ℕ) (P : ℕ → ℕ) : ∀ L, (splitsOf Q P L).length = 2 ^ L
  | 0 => rfl
  | L + 1 => by
    have := splitsOf_length Q P L
    simp only [splitsOf, List.length_cons, List.range_succ, List.flatMap_append, List.length_append] at this ⊢
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
    rw [pow_succ]; omega

theorem push_splits_spec (Q : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (splits : alloc.vec.Vec U32)
    (points : Slice U32) (level : Usize) (hl : level.val < 13) (hp : points.val.length = 8192)
    (hs : splits.val.length ≤ 8192) :
    code.push_splits Q splits points level ⦃ r => r.val.map (·.val) = splits.val.map (·.val) ++
      (List.range (2 ^ level.val)).map fun j => points.val[j * 2 ^ (13 - level.val)]!.val ^ 2 ^ (12 - level.val) % Q.val ⦄ := by
  unfold code.push_splits code.push_splits_loop
  have hP : code.POINTS.val = 8192 := by simp [code.POINTS]
  have hb : level.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
  step as ⟨size, es⟩
  have vs : size.val = 2 ^ (13 - level.val) := by
    rw [es, hP, Nat.shiftRight_eq_div_pow, show 8192 = 2 ^ 13 by rfl, Nat.pow_div (by omega) (by norm_num)]
  step as ⟨n, en⟩
  have vn : n.val = 2 ^ level.val := by rw [en, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by
    have : 2 ^ level.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    scalar_tac)
  have p12 : 2 ^ level.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine index_loop _ (fun j (v : alloc.vec.Vec U32) => v.val.map (·.val) = splits.val.map (·.val) ++
      (List.range j).map fun j => points.val[j * 2 ^ (13 - level.val)]!.val ^ 2 ^ (12 - level.val) % Q.val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' v hj e h1
    rw [vn] at hj
    unfold code.push_splits_loop.body
    simp only [e, bind_tc_ok]
    have hjs : j.val * size.val < 8192 := by
      rw [vs]
      calc j.val * 2 ^ (13 - level.val) < 2 ^ level.val * 2 ^ (13 - level.val) := Nat.mul_lt_mul_of_pos_right hj (by positivity)
        _ = 8192 := by rw [← pow_add, show level.val + (13 - level.val) = 13 by omega]; rfl
    step as ⟨i, ei⟩
    step as ⟨x, ex⟩
    step as ⟨h, eh⟩
    step as ⟨c, ec⟩
    step as ⟨y, ey⟩
    have hl : v.val.length ≤ 8192 + 2 ^ 12 := by
      have := congrArg List.length h1; simp at this; omega
    step as ⟨v', ev'⟩
    refine ⟨_, rfl, ?_⟩
    have vh : c.val = 2 ^ (12 - level.val) := by
      rw [ec, UScalar.cast_val_eq, eh, vs, Nat.mod_eq_of_lt (by
        have : 2 ^ (13 - level.val) / 2 ≤ 2 ^ 13 := le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
        simp [UScalarTy.numBits]; omega)]
      rw [show 13 - level.val = 12 - level.val + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have hx : x.val = points.val[j.val * 2 ^ (13 - level.val)]!.val := by
      rw [ex, getElem!_pos points.val _ (by rw [hp, ← vs]; exact hjs)]; simp only [ei, vs]
    rw [ev', List.map_append, h1, List.range_succ, List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    rw [ey, vh, hx]
  · rintro it it' v e h1
    unfold code.push_splits_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [h1, vn]⟩

theorem coset_gen (Q : U64) (g : U32) (k : Usize) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (hk : k.val < 2 ^ 32) :
    code.coset Q g k ⦃ c => c.points.val.map (·.val) = (List.range 8192).map (pointAt Q.val g.val k.val) ∧
      c.splits.val.map (·.val) = splitsOf Q.val (pointAt Q.val g.val k.val) 13 ⦄ := by
  unfold code.coset
  step with coset_points_spec Q g k hQ hQ' hk (alloc.vec.Vec.with_capacity U32 code.POINTS)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) as ⟨p, ep⟩
  have plen : p.val.length = 8192 := by have := congrArg List.length ep; simpa using this
  have pget : ∀ y < 8192, p.val[y]!.val = pointAt Q.val g.val k.val y := fun y hy => by
    have := congrArg (·[y]!) ep
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)] at this
    simpa [getElem!_pos p.val y (by omega)] using this
  step as ⟨y, ey⟩
  have hL : code.coset_loop1 Q ⟨0#usize, 13#usize⟩ p (alloc.slice.Slice.into_vec y) ⦃ v =>
      v.val.map (·.val) = splitsOf Q.val (pointAt Q.val g.val k.val) 13 ⦄ := by
   unfold code.coset_loop1
   refine index_loop _ (fun L (v : alloc.vec.Vec U32) => v.val.map (·.val) = splitsOf Q.val (pointAt Q.val g.val k.val) L)
     _ _ _ _ ?_ ?_ ?_ ?_
   · simp
   · simp [splitsOf, alloc.slice.Slice.into_vec, ey]
   · rintro L it it' v hL e h1
     unfold code.coset_loop1.body
     simp only [e, bind_tc_ok]
     have hL' : L.val < 13 := by simpa using hL
     have hl : v.val.length ≤ 8192 := by
       have := congrArg List.length h1
       rw [List.length_map, splitsOf_length] at this
       have : 2 ^ L.val ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
       omega
     step with push_splits_spec Q hQ hQ' v (alloc.vec.Vec.deref p) L hL' (by simp [alloc.vec.Vec.deref, plen]) hl as ⟨w, ew⟩
     refine ⟨_, rfl, ?_⟩
     rw [ew, h1, splitsOf, splitsOf, List.range_succ, List.flatMap_append, List.cons_append]
     simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, alloc.vec.Vec.deref]
     congr 2
     refine List.map_congr_left fun j hj => ?_
     simp only [Slice.from_val]
     rw [pget _ ?_]
     have hj := List.mem_range.1 hj
     calc j * 2 ^ (13 - L.val) < 2 ^ L.val * 2 ^ (13 - L.val) := Nat.mul_lt_mul_of_pos_right hj (by positivity)
       _ = 8192 := by rw [← pow_add, show L.val + (13 - L.val) = 13 by omega]; rfl
   · rintro it it' v e h1
     unfold code.coset_loop1.body
     simp only [e, bind_tc_ok]
     exact (spec_ok _).2 ⟨_, rfl, h1⟩
  step with hL as ⟨s, es⟩
  exact ⟨ep, es⟩

end Refine.Registry.Code
