import NistP.Small.Aeneas.F521.Lib
/-! # Multiplication and squaring -/
namespace NistP.Small.Aeneas.F521
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.Limbs fastp.p521.ElementP5219
attribute [local step] index_z slice_z

def bias (i : Nat) : ℤ :=
  let m := 2 ^ 58 - 1
  [17 * m + 15, 17 * m, 17 * m, 9 * m - 8, 9 * m, 9 * m, m - 8, m, m].getD i 0

@[step]
theorem bias_spec : mul.BIAS ⦃ r => ∀ i < 9, z r.val i = bias i ⦄ := by
  unfold mul.BIAS mul.M
  step*
  intro i hi
  interval_cases i <;> simp [z, bias, *]

@[step]
theorem third_spec (x : Std.Array U64 9#usize) (i : Usize) (h : i.val < 3) :
    mul.closure_1.Insts.CoreOpsFunctionFnTupleUsizeArrayU643.call x i ⦃ r => ∀ k < 3, z r.val k = z x.val (3 * i.val + k) ⦄ := by
  apply array64 _ _ _ (fun k v => v = z x.val (3 * i.val + k))
  intro k hk
  simp only [mul.closure_1.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
  step*

@[step]
theorem less_spec (x : Std.Array U64 9#usize) (i j : Usize) (hi : i.val < 3) (hj : j.val < 3)
    (h : ∀ k < 3, z x.val (3 * j.val + k) ≤ z x.val (3 * i.val + k)) :
    mul.closure_2.Insts.CoreOpsFunctionFnPairUsizeUsizeArrayU643.call x (i, j)
      ⦃ r => ∀ k < 3, z r.val k = z x.val (3 * i.val + k) - z x.val (3 * j.val + k) ⦄ := by
  apply array64 _ _ _ (fun k v => v = z x.val (3 * i.val + k) - z x.val (3 * j.val + k))
  intro k hk
  have := h k.val hk
  simp only [mul.closure_2.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
  step as ⟨a, ha⟩; step as ⟨a', ha'⟩; step as ⟨u, hu⟩; step as ⟨b, hb⟩; step as ⟨b', hb'⟩; step as ⟨v, hv⟩
  rw [ha', ha] at hu; rw [hb', hb] at hv
  step as ⟨t, ht, ht'⟩
  omega

@[step]
theorem neg_spec (x : U128) : core.num.U128.wrapping_neg x ⦃ r => ((r.val : ℤ) : V) = -((x.val : ℤ) : V) ⦄ :=
  (spec_ok _).2 ((cast_sub 0#u128 x).trans (by simp))

theorem from_spec {n : Usize} (d : Std.Array U64 n) (k : Usize) (h : k.val ≤ n.val) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := k } d.to_slice
      ⦃ s => s.length = n.val - k.val ∧ ∀ j, z s.val j = z d.val (k.val + j) ⦄ := by
  step as ⟨s, hs, hl⟩
  exact ⟨by simp [*], fun j => by simp [z, hs]⟩

/-- The columns of the product fit, and carrying them gives the product with limbs of weight 1. -/
theorem columns {a x c : ℕ → ℤ} (ha : ∀ i < 9, 0 ≤ a i ∧ a i ≤ 7 * (if i < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13))
    (hx : ∀ i < 9, 0 ≤ x i ∧ x i ≤ 7 * (if i < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13) + bias i)
    (hc : ∀ i < 9, 0 ≤ c i ∧ c i < 2 ^ 128) (e : ∀ i < 9, (c i : V) = (wrapMul 2 9 a x i : ℤ)) :
    (∀ i < 9, c i + rippleIn wd c 0 i < 2 ^ 128) ∧
    (∀ i < 9, closeCarry 1 9 wd c i ≤ 1 * (if i < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13)) ∧
    valAt 9 (fun i => 58 * i) (closeCarry 1 9 wd c) ≡ valAt 9 (fun i => 58 * i) a * valAt 9 (fun i => 58 * i) x [ZMOD params521.p] := by
  let A : ℕ → ℤ := fun i => 7 * (if i < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13)
  let B := wrapMul 2 9 A fun i => A i + bias i
  have hB : ∀ i < 9, B i + rippleIn wd B 0 i < 2 ^ 128 ∧ 0 ≤ rippleIn wd B 0 i ∧
      closeCarryHi 1 9 wd B i ≤ 1 * (if i < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13) := by decide +kernel
  have hle : ∀ i < 9, |wrapMul 2 9 a x i| ≤ B i := fun i hi => abs_wrapMul_le (by norm_num)
    (fun j hj => by rw [abs_of_nonneg (ha j hj).1]; exact (ha j hj).2) (fun j hj => by rw [abs_of_nonneg (hx j hj).1]; exact (hx j hj).2) hi
  have h0 : ∀ i < 9, 0 ≤ wrapMul 2 9 a x i := fun i hi => by
    rw [wrapMul, sumTo_eq]
    refine Finset.sum_nonneg fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    split
    · exact mul_nonneg (ha j hj).1 (hx _ (by omega)).1
    · exact mul_nonneg (by norm_num) (mul_nonneg (ha j hj).1 (hx _ (by omega)).1)
  have eq : ∀ i < 9, c i = wrapMul 2 9 a x i := fun i hi => by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).1 (e i hi)
    have h1 := hc i hi; have h2 := h0 i hi; have h3 := (le_abs_self _).trans (hle i hi); have h4 := hB i hi
    unfold Int.ModEq at this
    rwa [Int.emod_eq_of_lt h1.1 (by exact_mod_cast h1.2), Int.emod_eq_of_lt h2 (by push_cast; omega)] at this
  have hcB : ∀ i < 9, 0 ≤ c i ∧ c i ≤ B i := fun i hi => ⟨(hc i hi).1, (eq i hi).le.trans ((le_abs_self _).trans (hle i hi))⟩
  refine ⟨fun i hi => ((closeCarry_bound (c := 1) (w := wd) zero_le_one hcB i).2.1 hi).trans_lt (hB i hi).1,
    fun i hi => (closeCarry_bound (c := 1) (w := wd) zero_le_one hcB i).1.2.trans (hB i hi).2.2, ?_⟩
  have same : ∀ y, valAt 9 (fun i => if i ≤ 8 then 58 * i else 464 + ∑ j ∈ Finset.Ico 8 i, wd j) y = valAt 9 (fun i => 58 * i) y :=
    fun y => rfl
  have h1 := closeCarry_modEq (L := 9) layout (by norm_num) (c := 1) (m := params521.p) (by decide +kernel) c
  rw [same, same] at h1
  refine h1.trans (Int.ModEq.trans ?_ (valAt_wrapMul (w := 58) (c := 2) (by decide +kernel) a x))
  simp only [valAt_eq]
  rw [Finset.sum_congr rfl fun i hi => by rw [eq i (Finset.mem_range.1 hi)]]

set_option maxHeartbeats 2000000 in
theorem mul_spec (a b : Nine) (u v) (ha : format521.rep 7 (wl a.val) u) (hb : format521.rep 7 (wl b.val) v) :
    p521.P521.Insts.FastpWordsElement9.mul a b ⦃ r => format521.rep 1 (wl r.val) (u * v) ⦄ := by
  rw [rep_iff] at ha hb
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  replace ha : ∀ i < 9, z a.val i ≤ 7 * (if i < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13) := ha
  replace hb : ∀ i < 9, z b.val i ≤ 7 * (if i < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13) := hb
  unfold p521.P521.Insts.FastpWordsElement9.mul
  have hbias : ∀ i < 9, 0 ≤ bias i ∧ bias i ≤ 17 * 2 ^ 58 := by decide +kernel
  have ha' : ∀ i < 9, z a.val i ≤ 7 * (2 ^ 58 + 2 ^ 14) := fun i hi => by have := ha i hi; split at this <;> omega
  have hb' : ∀ i < 9, z b.val i ≤ 7 * (2 ^ 58 + 2 ^ 14) := fun i hi => by have := hb i hi; split at this <;> omega
  apply spec_bind (array64 _ _ _ (fun j v => v = z b.val j + bias j) ?_)
  swap
  · intro i hi
    simp only [mul.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    step as ⟨u, hu⟩; step as ⟨t, ht⟩; step as ⟨v, hv⟩
    have := hb' _ hi; have := hbias _ hi; rw [ht _ hi] at hv
    step as ⟨s, hs⟩
    omega
  intro x hx
  replace hx : ∀ j < 9, z x.val j = z b.val j + bias j := hx
  apply spec_bind (array64 _ _ _ (fun j v => v = if j < 8 then 2 * z a.val (j + 1) else z a.val (j - 8)) ?_)
  swap
  · intro i hi
    simp only [mul.closure_3.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    split
    · step as ⟨k, hk⟩; step as ⟨u, hu⟩
      have := ha' k.val (by scalar_tac)
      step as ⟨s, hs⟩
      rw [if_pos (by scalar_tac), ← hk]; omega
    · step as ⟨k, hk⟩; step as ⟨u, hu⟩
      rw [if_neg (by scalar_tac), ← hk]; omega
  intro d hd
  replace hd : ∀ j < 17, z d.val j = if j < 8 then 2 * z a.val (j + 1) else z a.val (j - 8) := hd
  have hd' : ∀ j < 17, z d.val j ≤ 14 * (2 ^ 58 + 2 ^ 14) := fun j hj => by
    rw [hd j hj]; split
    · have := ha' (j + 1) (by omega); omega
    · have := ha' (j - 8) (by omega); omega
  apply spec_bind (array64 _ _ _ (fun j v => v = z d.val j + z d.val (j + 3) + z d.val (j + 6)) ?_)
  swap
  · intro i hi
    simp only [mul.closure_4.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    have := hd' i.val (by scalar_tac); have := hd' (i.val + 3) (by scalar_tac); have := hd' (i.val + 6) (by scalar_tac)
    step as ⟨u, hu⟩; step as ⟨k, hk⟩; step as ⟨v, hv⟩; rw [hk] at hv
    step as ⟨t, ht⟩; step as ⟨l, hl⟩; step as ⟨y, hy⟩; rw [hl] at hy
    step as ⟨q, hq⟩
    omega
  intro s hs
  replace hs : ∀ j < 11, z s.val j = z d.val j + z d.val (j + 3) + z d.val (j + 6) := hs
  have down : ∀ i < 3, ∀ j < 3, i < j → ∀ k < 3, z x.val (3 * j + k) ≤ z x.val (3 * i + k) := fun i hi j hj hij k hk => by
    rw [hx _ (by omega), hx _ (by omega)]
    have h1 := hb _ (show 3 * j + k < 9 by omega); have h2 := z_nonneg b.val (3 * i + k)
    have : ∀ i < 3, ∀ j < 3, i < j → ∀ k < 3,
      7 * (if 3 * j + k < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13) + bias (3 * j + k) ≤ bias (3 * i + k) := by decide +kernel
    have := this i hi j hj hij k hk
    omega
  have zero : ∀ j, z (Std.Array.repeat 3#usize 0#u128).val j = 0 := fun j => by
    rcases j with _ | _ | _ | j <;> simp [z, Std.Array.repeat] <;> rfl
  step with from_spec as ⟨d3, l3, e3⟩
  step with less_spec as ⟨x12, e12⟩
  · exact down 1 (by omega) 2 (by omega) (by omega)
  step as ⟨p, hp⟩
  step with from_spec as ⟨d6, l6, e6⟩
  step with less_spec as ⟨x02, e02⟩
  · exact down 0 (by omega) 2 (by omega) (by omega)
  step as ⟨q, hq⟩
  apply spec_bind (array128 _ _ _ (fun j v => (v : V) = z p.val j + z q.val j) ?_)
  swap
  · intro i hi
    simp only [mul.closure_5.Insts.CoreOpsFunctionFnTupleUsizeU128.call]
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    rw [cast_add, hu, hv]
  intro pq hpq
  replace hpq : ∀ j < 3, (z pq.val j : V) = z p.val j + z q.val j := hpq
  step as ⟨s0, e0⟩
  step as ⟨x2, ex2⟩
  step as ⟨lo, hlo⟩
  step as ⟨c0, h0⟩; step as ⟨c1, h1⟩; step as ⟨c2, h2⟩
  step with from_spec as ⟨d9, l9, e9⟩
  step with less_spec as ⟨x01, e01⟩
  · exact down 0 (by omega) 1 (by omega) (by omega)
  step as ⟨r, hr⟩
  apply spec_bind (array128 _ _ _ (fun j v => (v : V) = z r.val j - z p.val j) ?_)
  swap
  · intro i hi
    simp only [mul.closure_6.Insts.CoreOpsFunctionFnTupleUsizeU128.call]
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    rw [cast_sub, hu, hv]
  intro rp hrp
  replace hrp : ∀ j < 3, (z rp.val j : V) = z r.val j - z p.val j := hrp
  step with from_spec as ⟨s3, m3, f3⟩
  step as ⟨x1, ex1⟩
  step as ⟨mi, hmi⟩
  step as ⟨c3, h3⟩; step as ⟨c4, h4⟩; step as ⟨c5, h5⟩
  apply spec_bind (array128 _ _ _ (fun j v => (v : V) = -(z r.val j + z q.val j)) ?_)
  swap
  · intro i hi
    simp only [mul.closure_7.Insts.CoreOpsFunctionFnTupleUsizeU128.call]
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨t, ht⟩; step as ⟨n, hn⟩
    rw [hn, ht, cast_add, hu, hv]
  intro rq hrq
  replace hrq : ∀ j < 3, (z rq.val j : V) = -(z r.val j + z q.val j) := hrq
  step with from_spec as ⟨s6, m6, f6⟩
  step as ⟨x0, ex0⟩
  step as ⟨hi, hhi⟩
  step as ⟨c6, h6⟩; step as ⟨c7, h7⟩; step as ⟨c8, h8⟩
  have key := columns (a := z a.val) (x := z x.val) (c := z (Std.Array.make 9#usize [c0, c1, c2, c3, c4, c5, c6, c7, c8]).val)
    (fun i h => ⟨z_nonneg _ _, ha i h⟩) (fun i h => ⟨z_nonneg _ _, by rw [hx i h]; have := hb i h; omega⟩)
    (fun i h => ⟨z_nonneg _ _, by unfold z; scalar_tac⟩) (fun i h => by
      have es : ∀ j, z s0.val j = z s.val j := fun j => by simp [e0]
      have ec : ∀ l : List U128, z l = fun j => ((l[j]!).val : ℤ) := fun _ => rfl
      simp only [zero, Int.cast_zero] at hp hq hr
      interval_cases i <;>
        simp [ec [c0, c1, c2, c3, c4, c5, c6, c7, c8], -Int.cast_natCast, h0, h1, h2, h3, h4, h5, h6, h7, h8, hlo, hmi, hhi, hpq, hrp, hrq, hp, hq, hr,
          es, e3, e6, e9, f3, f6, e12, e02, e01, ex0, ex1, ex2, hs, hd, wrapMul, sumTo] <;> ring)
  apply spec_mono (carry_spec _ key.1)
  intro o ho
  refine rep_iff.2 ⟨fun i h => by rw [ho i h]; exact key.2.1 i h, ?_⟩
  have split : val9 (z x.val) = val9 (z b.val) + params521.p * 2 := by
    rw [val9_congr hx, show (params521.p : ℤ) * 2 = val9 bias by decide +kernel]
    simp only [val9, valAt_eq, add_mul, Finset.sum_add_distrib]
  rw [val9_congr ho, ← Int.cast_mul]
  refine (ZMod.intCast_eq_intCast_iff _ _ _).2 (key.2.2.trans (Int.ModEq.mul_left _ ?_))
  show val9 _ ≡ _ [ZMOD _]
  rw [split]; exact Int.add_mul_emod_self_left ..

set_option maxHeartbeats 2000000 in
theorem sqr_spec (a : Nine) (u) (ha : format521.rep 7 (wl a.val) u) :
    p521.P521.Insts.FastpWordsElement9.sqr a ⦃ r => format521.rep 1 (wl r.val) (u * u) ⦄ := by
  rw [rep_iff] at ha
  obtain ⟨ha, rfl⟩ := ha
  replace ha : ∀ i < 9, z a.val i ≤ 7 * (if i < 8 then 2 ^ 58 + 2 ^ 14 else 2 ^ 57 + 2 ^ 13) := ha
  have ha' : ∀ i < 9, z a.val i ≤ 7 * (2 ^ 58 + 2 ^ 14) := fun i hi => by have := ha i hi; split at this <;> omega
  have hbias : ∀ i < 9, 0 ≤ bias i := by decide +kernel
  unfold p521.P521.Insts.FastpWordsElement9.sqr
  step as ⟨a0, h0⟩; step as ⟨a1, h1⟩; step as ⟨a2, h2⟩; step as ⟨a3, h3⟩; step as ⟨a4, h4⟩; step as ⟨a5, h5⟩; step as ⟨a6, h6⟩; step as ⟨a7, h7⟩; step as ⟨a8, h8⟩
  have b1 := ha' 1 (by omega); have b2 := ha' 2 (by omega); have b3 := ha' 3 (by omega); have b4 := ha' 4 (by omega)
  have b5 := ha' 5 (by omega); have b6 := ha' 6 (by omega); have b7 := ha' 7 (by omega); have b8 := ha' 8 (by omega)
  step as ⟨f8, e8⟩; step as ⟨f7, e7⟩; step as ⟨f6, e6⟩; step as ⟨f5, e5⟩; step as ⟨c0, k0⟩
  step as ⟨t1, d1⟩; step as ⟨t5, d5⟩; step as ⟨c1, k1⟩; step as ⟨t2, d2⟩; step as ⟨c2, k2⟩; step as ⟨t3, d3⟩; step as ⟨t6, d6⟩; step as ⟨c3, k3⟩
  step as ⟨t4, d4⟩; step as ⟨c4, k4⟩; step as ⟨t7, d7⟩; step as ⟨c5, k5⟩; step as ⟨c6, k6⟩; step as ⟨t8, d8⟩; step as ⟨c7, k7⟩; step as ⟨c8, k8⟩
  have key := columns (a := z a.val) (x := z a.val) (c := z (Std.Array.make 9#usize [c0, c1, c2, c3, c4, c5, c6, c7, c8]).val)
    (fun i h => ⟨z_nonneg _ _, ha i h⟩) (fun i h => ⟨z_nonneg _ _, by have := ha i h; have := hbias i h; omega⟩)
    (fun i h => ⟨z_nonneg _ _, by unfold z; scalar_tac⟩) (fun i h => by
      simp only [Finset.sum_range_succ, z, Std.Array.make_val] at k0 k1 k2 k3 k4 k5 k6 k7 k8
      simp only [wrapMul, sumTo, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]
      interval_cases i <;> simp [z, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8] at * <;> simp [*] <;> ring)
  apply spec_mono (carry_spec _ key.1)
  intro o ho
  refine rep_iff.2 ⟨fun i h => by rw [ho i h]; exact key.2.1 i h, ?_⟩
  rw [val9_congr ho, ← Int.cast_mul]
  exact (ZMod.intCast_eq_intCast_iff _ _ _).2 key.2.2

end NistP.Small.Aeneas.F521
