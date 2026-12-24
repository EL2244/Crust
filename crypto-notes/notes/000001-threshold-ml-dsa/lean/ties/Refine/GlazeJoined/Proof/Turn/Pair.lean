import Refine.Glaze.Proof.Rotation
import Rust.GlazeJoinedKeys.Funs.Rotation
/-! # The pair of normal values in words of 64 bits -/
noncomputable section
namespace Refine.GlazeJoined.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze Glaze.Rotation
variable {σ β : Type}

theorem next64 (it : core.ops.range.Range I64) : core.iter.range.IteratorRange.next core.iter.range.StepI64 it
    ⦃ (o : Option I64) (it' : core.ops.range.Range I64) => (if it.start.val < it.end.val then
      o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄ := by
  have e1 : core.iter.range.StepI64.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have e2 : core.iter.range.StepI64.cloneInst.clone it.start = ok it.start := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max .I64 := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]
theorem loop64 (body : core.ops.range.Range I64 × σ → Result (ControlFlow (core.ops.range.Range I64 × σ) β))
    (I : ℕ → σ → Prop) (post : β → Prop) (a b : I64) (m n : ℕ) (s : σ) (ha : a.val = m) (hb : b.val = n) (hab : m ≤ n) (h0 : I m s)
    (hs : ∀ (i : I64) (k : ℕ) it it' s, i.val = k → m ≤ k → k < n →
      core.iter.range.IteratorRange.next core.iter.range.StepI64 it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next core.iter.range.StepI64 it = ok (none, it') → I n s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => ((n : ℤ) - x.1.start.val).toNat)
    (fun x => x.1.end = b ∧ ∃ k : ℕ, x.1.start.val = (k : ℤ) ∧ m ≤ k ∧ k ≤ n ∧ I k x.2) _ _ _ ?_ ⟨rfl, m, ha, le_rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, k, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h5
  obtain ⟨⟨o, it'⟩, e, c, c'⟩ := spec_imp_exists (next64 it)
  rw [h1, hb, h2] at c
  split at c
  · rename_i lt
    obtain ⟨rfl, c⟩ := c
    refine spec_mono (hs _ k it it' s h2 h3 (by omega) e h5) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨c'.trans h1, k + 1, by dsimp only; push_cast; omega, by omega, by omega, h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, c⟩ := c
    obtain rfl : k = n := by omega
    refine spec_mono (hd it it' s e h5) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem small64 {x : ℤ} (h : |x| < 2 ^ 63) : x.bmod (2 ^ 64) = x := bmod_small h
theorem wadd (a b : I64) (h : |a.val + b.val| < 2 ^ 63) : (core.num.I64.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact small64 h
theorem wsub (a b : I64) (h : |a.val - b.val| < 2 ^ 63) : (core.num.I64.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact small64 h
theorem wmul (a b : I64) (h : |a.val * b.val| < 2 ^ 63) : (core.num.I64.wrapping_mul a b).val = a.val * b.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact small64 h
theorem wneg (a : I64) (h : |a.val| < 2 ^ 63) : core.num.I64.wrapping_neg a ⦃ r => r.val = -a.val ⦄ := by
  refine (spec_ok _).2 ?_
  show (-a.bv).toInt = _
  rw [BitVec.toInt_neg]; exact small64 (by rwa [abs_neg])
theorem one64 : glaze_joined.rotation.ONE ⦃ r => r.val = 2 ^ 48 ⦄ := by
  unfold glaze_joined.rotation.ONE
  step as ⟨r, e⟩
  rw [e, shl64 (by norm_num)]; norm_num
theorem mul64 (a b : I64) (ha : |a.val| ≤ 2 ^ 52) (hb : |b.val| ≤ 2 ^ 52) : glaze_joined.rotation.mul a b ⦃ r => r.val = mul a.val b.val ⦄ := by
  have p : |a.val * b.val| ≤ 2 ^ 56 * 2 ^ 48 := by rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have q := abs_le.1 p
  have m := roundedUp_abs (s := 48) (by norm_num) p
  unfold glaze_joined.rotation.mul
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  rw [shl128 (by norm_num)] at hi
  step as ⟨r, e⟩
  rw [core.num.I128.wrapping_add_val_eq, core.num.I128.wrapping_mul_val_eq, wide, wide, hi, show (a.val * b.val).bmod _ = _ from small128 (by rw [abs_lt]; omega),
    show Int.bmod _ _ = _ from small128 (by rw [abs_lt]; omega), shr_eq] at e
  rw [IScalar.cast_val_eq, e]
  exact small64 (m.trans_lt (by norm_num))

theorem ln_loop (t t2 : I64) (h0 : 0 ≤ t.val) (h : t.val ≤ 2 ^ 48) (e : t2.val = mul t.val t.val) :
    glaze_joined.rotation.pair_loop0 ⟨0#i64, 16#i64⟩ t2 t 0#i64 ⦃ r => r.val = (series t.val 16).1 ⦄ := by
  unfold glaze_joined.rotation.pair_loop0
  have sq := square_range h0 h
  refine loop64 _ (fun k s => s.1.val = (series t.val k).2 ∧ s.2.val = (series t.val k).1) _ _ _ 0 16 _ rfl rfl (by omega) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i k it it' ⟨u, s⟩ hi - hk e' ⟨h1, h2⟩
    dsimp only at h1 h2
    obtain ⟨a, -, c, -⟩ := series_mono h0 le_rfl k
    obtain ⟨b, d⟩ := series_small h0 h k
    obtain ⟨a', -⟩ := series_mono h0 le_rfl (k + 1)
    obtain ⟨b', -⟩ := series_small h0 h (k + 1)
    rw [series_succ] at a' b'
    simp only [glaze_joined.rotation.pair_loop0.body, e', bind_tc_ok, lift]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2' : i2.val = (series t.val k).2.tdiv (2 * k + 1) := by rw [e2, h1, e1, e0, hi]
    dsimp only at a' b'
    push_cast at b'
    step with mul64 u t2 (by rw [h1, abs_of_nonneg c]; omega) (by rw [e, abs_of_nonneg sq.1]; omega) as ⟨u1, e4⟩
    exact ⟨_, rfl, by rw [series_succ, e4, h1, e], by rw [series_succ, wadd _ _ (by rw [abs_lt]; omega), h2, e2']⟩
  · rintro it it' ⟨u, s⟩ e' ⟨-, h2⟩
    simp only [glaze_joined.rotation.pair_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩

theorem cos_loop (a a2 c tc : I64) (h0 : 0 ≤ a.val) (h : a.val ≤ 2 ^ 48) (e : a2.val = mul a.val a.val)
    (hc : c.val = 2 ^ 48) (ht : tc.val = 2 ^ 48) : glaze_joined.rotation.pair_loop1 ⟨1#i64, 9#i64⟩ a2 c a tc a ⦃ x y =>
      x.val = (waves a.val 8).1 ∧ y.val = (waves a.val 8).2.1 ⦄ := by
  unfold glaze_joined.rotation.pair_loop1
  have sq := square_range h0 h
  refine loop64 _ (fun k s => (s.1.val, s.2.1.val, s.2.2.1.val, s.2.2.2.val) = waves a.val (k - 1)) _ _ _ 1 9 _ rfl rfl
    (by omega) (by simp [waves, hc, ht]) ?_ ?_
  · rintro i k it it' ⟨c, s, tc, ts⟩ hi k1 hk e' h1
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have w := waves_within h0 h k
    have w' := waves_within h0 h (k + 1)
    rw [waves_succ] at w'
    rw [Nat.add_sub_cancel] at h1 ⊢
    rw [waves_succ]
    dsimp only at h1
    rw [← h1] at w w' ⊢
    rw [← e] at w' ⊢
    simp only [Within, terms] at w w'
    obtain ⟨w1, w2, w3, w4⟩ := w
    obtain ⟨v1, v2, v3, v4⟩ := w'
    have a2' : |a2.val| ≤ 2 ^ 52 := by rw [e, abs_of_nonneg sq.1]; omega
    have m1 := mul_abs w3 sq.1 sq.2
    have m2 := mul_abs w4 sq.1 sq.2
    rw [← e] at m1 m2
    push_cast at hi v1 v2 v3 v4 ⊢
    have k0 : (0 : ℤ) ≤ k := by positivity
    have k8 : (k : ℤ) < 8 := by omega
    simp only [glaze_joined.rotation.pair_loop1.body, e', bind_tc_ok, lift]
    step with mul64 tc a2 (by omega) a2' as ⟨i0, e0⟩
    step with wneg i0 (by rw [e0]; omega) as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have p1 : 0 < i3.val * i4.val ∧ i3.val * i4.val < 1000 := by
      rw [e3, e2, e4, hi]; clear * - k0 k8; constructor <;> nlinarith
    step as ⟨i5, e5⟩
    step as ⟨tc1, e6⟩
    step with mul64 ts a2 (by omega) a2' as ⟨i6, f0⟩
    step with wneg i6 (by rw [f0]; omega) as ⟨i7, f1⟩
    step as ⟨i8, f2⟩
    step as ⟨i9, f3⟩
    step as ⟨i10, f4⟩
    have p2 : 0 < i8.val * i10.val ∧ i8.val * i10.val < 1000 := by
      rw [f2, f4, f3, hi]; clear * - k0 k8; constructor <;> nlinarith
    step as ⟨i11, f5⟩
    step as ⟨ts1, f6⟩
    rw [e1, e0, e5, e3, e2, e4, hi] at e6
    rw [f1, f0, f5, f2, f4, f3, hi] at f6
    rw [← e6] at v1 v3
    rw [← f6] at v2 v4
    refine ⟨_, rfl, ?_⟩
    simp only [terms]
    push_cast
    rw [← e6, ← f6, wadd _ _ (by have := abs_nonneg tc1.val; omega), wadd _ _ (by have := abs_nonneg ts1.val; omega)]
  · rintro it it' ⟨c, s, tc, ts⟩ e' h1
    simp only [glaze_joined.rotation.pair_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, congrArg (·.1) h1, congrArg (·.2.1) h1⟩

theorem leading' (x : U128) (h1 : 0 < x.val) : (core.num.U128.leading_zeros x).val = 127 - Nat.log 2 x.val := by
  have z : x.bv ≠ 0 := fun z => by have : x.val = 0 := by show x.bv.toNat = 0; rw [z]; rfl
                                   omega
  rw [core.num.U128.leading_zeros, BitVec.leadingZeros, if_neg z]
  show (BitVec.ofNat 32 (128 - Nat.log 2 x.val - 1)).toNat = _
  rw [BitVec.toNat_ofNat]; omega
theorem to64 {ty} (x : UScalar ty) (h : x.val < 2 ^ 63) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact small64 (by rw [abs_lt]; omega)
theorem to128 (x : I64) (h : 0 ≤ x.val) : ((IScalar.hcast .U128 x).val : ℤ) = x.val := by
  rw [IScalar.hcast_val_eq]
  show ((_ % 2 ^ 128 : ℤ).toNat : ℤ) = _
  have : x.val < 2 ^ 63 := by scalar_tac
  omega
theorem shl48 (x r : U128) (h : x.val < 2 ^ 70) (e : r.val = x.val <<< 48 % U128.size) : r.val = x.val * 2 ^ 48 := by
  rw [e, Nat.shiftLeft_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits]]; omega

set_option maxHeartbeats 1000000 in
theorem pair_spec (w64 : Words64) (x y : U64) (c : 2 ^ 28 ≤ x.val) :
    glaze_joined.rotation.pair x y ⦃ g => (g.val[0]!.val, g.val[1]!.val) = box x.val y.val ⦄ := by
  have x64 : x.val < 2 ^ 64 := x.hBounds
  have y64 : y.val < 2 ^ 64 := y.hBounds
  obtain ⟨l1, l2⟩ := log_range (x := x.val + 1) (by omega) (by omega)
  have l3 : Nat.log 2 (x.val + 1) ≤ 64 := by
    rcases l2 with l2 | l2
    · omega
    · rw [l2, Nat.log_pow (by norm_num)]
  obtain ⟨m1, m2⟩ := mant_range (x := x.val + 1) (by omega)
  obtain ⟨a1, a2⟩ := arg_range (x := x.val + 1) (by omega)
  obtain ⟨n1, n2⟩ := lnf_range (x := x.val + 1) (by omega) (by omega)
  obtain ⟨r1, r2⟩ := radius_le c x64
  obtain ⟨s0, -⟩ := series_mono a1 le_rfl 16
  obtain ⟨s1, -⟩ := series_small a1 (by omega) 16
  obtain ⟨c1, c2⟩ := cossin_le (y.val / 2 ^ 16)
  obtain ⟨b0, b1⟩ := angle_range (y.val / 2 ^ 16)
  obtain ⟨w1, w2, -⟩ := waves_within b0 b1 8
  have := abs_nonneg (waves (angle (y.val / 2 ^ 16)) 8).2.2.1
  have := abs_nonneg (waves (angle (y.val / 2 ^ 16)) 8).2.2.2
  have v1 := abs_le.1 (show |(waves (angle (y.val / 2 ^ 16)) 8).1| ≤ 2 ^ 49 by omega)
  have v2 := abs_le.1 (show |(waves (angle (y.val / 2 ^ 16)) 8).2.1| ≤ 2 ^ 49 by omega)
  have ln2 : glaze_joined.rotation.LN2.val = 195103586505167 := by simp [glaze_joined.rotation.LN2]
  have tp : glaze_joined.rotation.TWO_PI.val = 1768559438007110 := by simp [glaze_joined.rotation.TWO_PI]
  unfold glaze_joined.rotation.pair
  simp only [lift, bind_tc_ok]
  step as ⟨n, en⟩
  replace en : n.val = x.val + 1 := by simpa using en
  have ld := leading' n (by omega)
  step as ⟨lead, el⟩
  have el' : lead.val = Nat.log 2 (x.val + 1) := by rw [el, ld, en]; omega
  step as ⟨i2, e2, _⟩
  replace e2 := shl48 _ _ (by omega) e2
  step as ⟨i3, e3, _⟩
  have e3' : (i3.val : ℤ) = mant (x.val + 1) := by rw [e3, e2, el', en, Nat.shiftRight_eq_div_pow, mant]; push_cast; rfl
  have em := (to64 i3 (by omega)).trans e3'
  generalize UScalar.hcast .I64 i3 = m at em ⊢
  step with one64 as ⟨o1, f1⟩
  step as ⟨i5, e5⟩
  have e6 := to128 i5 (by omega)
  step as ⟨i7, e7, _⟩
  replace e7 := shl48 _ _ (by omega) e7
  step with one64 as ⟨o2, f2⟩
  step as ⟨i9, e9⟩
  have e10 := to128 i9 (by omega)
  step as ⟨i11, e11⟩
  · omega
  have e11' : (i11.val : ℤ) = arg (x.val + 1) := by rw [e11, e7, arg, ← em]; push_cast; rw [e6, e10, e5, e9, f1, f2]; norm_num
  have et := (to64 i11 (by omega)).trans e11'
  generalize UScalar.hcast .I64 i11 = t at et ⊢
  have tt : |t.val| ≤ 2 ^ 52 := by rw [abs_le]; omega
  step with mul64 t t tt tt as ⟨t2, e8⟩
  step with ln_loop t t2 (by omega) (by omega) e8 as ⟨s, es⟩
  rw [et] at es
  step as ⟨i12, e12⟩
  have e13 := to64 lead (by omega)
  step as ⟨i14, e14⟩
  have p : i14.val * glaze_joined.rotation.LN2.val = (Nat.log 2 (x.val + 1) - 64) * 195103586505167 := by rw [e14, e13, el', ln2]
  step as ⟨i15, e15⟩
  step as ⟨i16, e16⟩
  have e16' : i16.val = lnf (x.val + 1) := by rw [e16, e12, es, e15, p, lnf_eq]
  step as ⟨q, eq⟩
  have e17 := to128 q (by omega)
  step as ⟨i18, e18, _⟩
  replace e18 := shl48 _ _ (by omega) e18
  step with isqrt_val i18 as ⟨i19, e19⟩
  have e19' : (i19.val : ℤ) = radius x.val := by rw [e19, e18, radius, ← e16', ← eq, ← e17, Int.toNat_natCast]
  have er := (to64 i19 (by omega)).trans e19'
  generalize UScalar.hcast .I64 i19 = r at er ⊢
  step as ⟨o, eo, _⟩
  step as ⟨i20, e20, _⟩
  rw [Nat.shiftRight_eq_div_pow] at eo e20
  have e21 := to64 i20 (by omega)
  step with one64 as ⟨o3, f3⟩
  step as ⟨i23, e23⟩
  replace e23 : i23.val = 2 ^ 45 := by rw [e23, f3]; decide
  step as ⟨low, ew⟩
  replace ew : low.val = ((y.val / 2 ^ 16 : ℕ) : ℤ) % 2 ^ 45 := by rw [ew, e21, e23, e20, Int.tmod_eq_emod_of_nonneg (by positivity)]
  step as ⟨i24, e24⟩
  have oo : y.val / 2 ^ 16 / 2 ^ 45 = o.val := by omega
  refine spec_bind (Pₘ := fun w : I64 => w.val = if o.val % 2 = 1 then 2 ^ 45 - low.val else low.val) ?_ fun w hw => ?_
  · split
    · rename_i odd
      step with one64 as ⟨o4, f4⟩
      step as ⟨i26, e26⟩
      replace e26 : i26.val = 2 ^ 45 := by rw [e26, f4]; decide
      step as ⟨w, hw⟩
      rw [if_pos (by rw [← e24, odd]; rfl), hw, e26]
    · rename_i odd
      rw [spec_ok, if_neg fun z => odd (UScalar.eq_of_val_eq (by rw [e24, z]; rfl))]
  step with mul64 w _ (by rw [abs_le, hw]; split <;> omega) (by rw [tp]; norm_num) as ⟨a, ea⟩
  replace ea : a.val = angle (y.val / 2 ^ 16) := by rw [ea, tp, hw, angle, oo, ew]
  have aa : |a.val| ≤ 2 ^ 52 := by rw [abs_le]; omega
  step with mul64 a a aa aa as ⟨a2', ea2⟩
  step with one64 as ⟨u, eu⟩
  step with one64 as ⟨tc, etc⟩
  step with cos_loop a a2' u tc (by omega) (by omega) ea2 eu etc as ⟨u1, s1', g1, g2⟩
  rw [ea] at g1 g2
  step as ⟨i25, e25⟩
  have ec : cossin (y.val / 2 ^ 16) = (let (c, s) := if o.val % 2 = 1 then (s1'.val, u1.val) else (u1.val, s1'.val)
    match o.val / 2 with | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)) := by rw [g1, g2, ← oo]; rfl
  refine spec_bind (Pₘ := fun z : I64 × I64 => (z.1.val, z.2.val) = if o.val % 2 = 1 then (s1'.val, u1.val) else (u1.val, s1'.val)) ?_ ?_
  · split
    · rename_i odd; rw [spec_ok, if_pos (by rw [← e25, odd]; rfl)]
    · rename_i odd; rw [spec_ok, if_neg fun z => odd (UScalar.eq_of_val_eq (by rw [e25, z]; rfl))]
  rintro ⟨c2', s2⟩ hz
  have bz : |c2'.val| ≤ 2 ^ 49 ∧ |s2.val| ≤ 2 ^ 49 := by
    split at hz <;> (obtain ⟨z1, z2⟩ := Prod.mk.inj hz; rw [z1, z2, abs_le, abs_le]; omega)
  have bz1 := abs_le.1 bz.1
  have bz2 := abs_le.1 bz.2
  rw [← hz] at ec
  simp only [uncurry_apply_pair]
  step as ⟨j1, k1⟩
  step as ⟨j2, k2⟩
  step as ⟨j3, k3⟩
  step as ⟨j4, k4⟩
  step as ⟨j, k⟩
  replace k : j.val = o.val / 2 := by rw [k, UScalar.cast_val_eq, show UScalarTy.Usize.numBits = 64 from w64]; omega
  have pick : Array.index_usize (Array.make 4#usize [(c2', s2), (j1, c2'), (j2, j3), (s2, j4)]) j ⦃ z => (z.1.val, z.2.val) = cossin (y.val / 2 ^ 16) ⦄ := by
    step as ⟨z, hz⟩
    have : j.val < 4 := by omega
    rw [← getElem!_pos] at hz
    rw [ec, ← k, hz]
    clear * - this k1 k2 k3 k4
    generalize j.val = v at *
    interval_cases v <;> simp [Array.make, k1, k2, k3, k4]
  obtain ⟨⟨z1, z2⟩, ez, hz⟩ := spec_imp_exists pick
  simp only [ez, bind_tc_ok, uncurry_apply_pair]
  rw [← hz] at c1 c2
  have rr : |r.val| ≤ 2 ^ 52 := by rw [er, abs_le]; omega
  step with mul64 r z1 rr (c1.trans (by norm_num)) as ⟨i32, e32⟩
  step with mul64 r z2 rr (c2.trans (by norm_num)) as ⟨i33, e33⟩
  show (i32.val, i33.val) = (mul (radius x.val) (cossin (y.val / 2 ^ 16)).1, mul (radius x.val) (cossin (y.val / 2 ^ 16)).2)
  rw [e32, e33, er, ← hz]

end Refine.GlazeJoined.Turn
