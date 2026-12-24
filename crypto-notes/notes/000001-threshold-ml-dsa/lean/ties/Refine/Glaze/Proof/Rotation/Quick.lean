import Refine.Glaze.Proof.Rotation.QuickMath
/-! # quick.rs computes the normal values of the rotation -/
noncomputable section
namespace Refine.Glaze.Rotation
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze Classical Finset
open Common (Bytes)
open Mldsa (Gives read)

theorem bits_val : quick.BITS.val = 48 := by simp [quick.BITS]
theorem small128 {x : ℤ} (h : |x| < 2 ^ 127) : x.bmod (2 ^ 128) = x := bmod_small h
@[step] theorem one_spec : quick.ONE ⦃ r => r.val = 2 ^ 48 ⦄ := by
  have := bits_val
  unfold quick.ONE
  step as ⟨r, e⟩
  rw [e, this, shl128 (by norm_num)]; norm_num
theorem qmul_spec (a b : I128) (h : |a.val * b.val| < 2 ^ 126) : quick.mul a b ⦃ r => r.val = mul a.val b.val ⦄ := by
  have := bits_val
  have h' := abs_lt.1 h
  unfold quick.mul
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e2 : i2.val = 2 ^ 47 := by rw [h2, h1, this, shl128 (by norm_num)]; norm_num
  step as ⟨i3, h3⟩
  step as ⟨r, e⟩
  rw [e, this, shr_eq, h3, hi, e2]; rfl
theorem prod_lt {a b : ℤ} (ha : |a| ≤ 2 ^ 52) (hb : |b| ≤ 2 ^ 52) : |a * b| < 2 ^ 126 := by
  rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg b) (by norm_num)).trans_lt (by norm_num)

theorem ln_loop_spec (t t2 : I128) (h0 : 0 ≤ t.val) (h : t.val ≤ 2 ^ 48) (e : t2.val = mul t.val t.val) :
    quick.ln_fraction_loop ⟨0#i128, 16#i128⟩ t2 t 0#i128 ⦃ r => r.val = (series t.val 16).1 ⦄ := by
  unfold quick.ln_fraction_loop
  have sq := square_range h0 h
  refine loop128 _ (fun k s => s.1.val = (series t.val k).2 ∧ s.2.val = (series t.val k).1) _ _ _ 0 16 _ rfl rfl (by omega)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro i k it it' ⟨u, s⟩ hi - hk e' ⟨h1, h2⟩
    dsimp only at h1 h2
    obtain ⟨a, -, c, -⟩ := series_mono h0 le_rfl k
    obtain ⟨b, d⟩ := series_small h0 h k
    obtain ⟨a', -⟩ := series_mono h0 le_rfl (k + 1)
    obtain ⟨b', -⟩ := series_small h0 h (k + 1)
    rw [series_succ] at a' b'
    simp only [quick.ln_fraction_loop.body, e', bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2' : i2.val = (series t.val k).2.tdiv (2 * k + 1) := by rw [e2, h1, e1, e0, hi]
    dsimp only at a' b'
    step as ⟨s1, e3⟩
    step with qmul_spec u t2 (prod_lt (by rw [h1, abs_of_nonneg c]; omega) (by rw [e, abs_of_nonneg sq.1]; omega)) as ⟨u1, e4⟩
    exact ⟨_, rfl, by rw [series_succ, e4, h1, e], by rw [series_succ, e3, h2, e2']⟩
  · rintro it it' ⟨u, s⟩ e' ⟨-, h2⟩
    simp only [quick.ln_fraction_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩

theorem leading (x : I128) (n : ℕ) (hx : x.val = n) (h1 : 0 < n) : (core.num.I128.leading_zeros x).val = 127 - Nat.log 2 n := by
  have e : x.bv.toNat = n := by
    have h : x.bv.toInt = n := hx
    have := x.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h
    split at h <;> omega
  have z : x.bv ≠ 0 := fun z => by rw [z] at e; simp at e; omega
  rw [core.num.I128.leading_zeros, BitVec.leadingZeros, if_neg z, e]
  show (BitVec.ofNat 32 (128 - Nat.log 2 n - 1)).toNat = _
  rw [BitVec.toNat_ofNat]; omega
theorem ln_spec (x : I128) (n : ℕ) (hx : x.val = n) (h1 : 2 ^ 28 ≤ n) (h2 : n ≤ 2 ^ 64) :
    quick.ln_fraction x ⦃ r => r.val = lnf n ⦄ := by
  have := bits_val
  obtain ⟨l1, l2⟩ := log_range h1 h2
  have l3 : Nat.log 2 n ≤ 64 := by
    rcases l2 with l2 | rfl
    · omega
    · rw [Nat.log_pow (by norm_num)]
  obtain ⟨m1, m2⟩ := mant_range (x := n) (by omega)
  obtain ⟨a1, a2⟩ := arg_range (x := n) (by omega)
  have ld := leading x n hx (by omega)
  unfold quick.ln_fraction
  step as ⟨i, hi⟩
  step as ⟨i1, e1⟩
  have e1' : i1.val = 127 - (Nat.log 2 n : ℤ) := by
    rw [e1, UScalar.hcast_val_eq, hi, ld]
    exact (bmod_small (k := 31) (by rw [abs_of_nonneg (by positivity)]; omega)).trans (by omega)
  step as ⟨lead, el⟩
  have el' : lead.val = Nat.log 2 n := by omega
  step as ⟨i2, e2⟩
  have e2' : i2.val = n * 2 ^ 48 := by
    rw [e2, this, hx]; exact shl128 (by rw [abs_of_nonneg (by omega)]; omega)
  step as ⟨m, em⟩
  have em' : m.val = mant n := by rw [em, shr_eq, e2', el', Int.toNat_natCast]; rfl
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have e5' : i5.val = (mant n - 2 ^ 48) * 2 ^ 48 := by
    rw [e5, this, e4, em', e3]; exact shl128 (by rw [abs_lt]; omega)
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨t, et⟩
  have et' : t.val = arg n := by rw [et, e5', e7, em', e6, Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
  step with qmul_spec t t (prod_lt (by rw [et', abs_of_nonneg a1]; omega) (by rw [et', abs_of_nonneg a1]; omega)) as ⟨t2, e8⟩
  step with ln_loop_spec t t2 (by omega) (by omega) e8 as ⟨s, es⟩
  obtain ⟨s0, -⟩ := series_mono a1 le_rfl 16
  obtain ⟨s1, -⟩ := series_small a1 (by omega) 16
  rw [et'] at es
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  have e9' : i9.val = Nat.log 2 n := by
    rw [e9, IScalar.cast_val_eq, el']; exact bmod_small (k := 31) (by rw [abs_of_nonneg (by positivity)]; omega)
  step as ⟨i10, e10⟩
  have ln2 : quick.LN2.val = 195103586505167 := by simp [quick.LN2]
  step as ⟨i11, e11⟩
  step as ⟨r, er⟩
  rw [er, e8, es, e11, e10, e9', ln2, lnf_eq]

theorem cos_loop_spec (a a2 c tc : I128) (h0 : 0 ≤ a.val) (h : a.val ≤ 2 ^ 48) (e : a2.val = mul a.val a.val)
    (hc : c.val = 2 ^ 48) (ht : tc.val = 2 ^ 48) : quick.cos_sin_loop ⟨1#i128, 9#i128⟩ a2 c a tc a ⦃ x y =>
      x.val = (waves a.val 8).1 ∧ y.val = (waves a.val 8).2.1 ⦄ := by
  unfold quick.cos_sin_loop
  have sq := square_range h0 h
  refine loop128 _ (fun k s => (s.1.val, s.2.1.val, s.2.2.1.val, s.2.2.2.val) = waves a.val (k - 1)) _ _ _ 1 9 _ rfl rfl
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
    have m1 := abs_le.1 (mul_abs w3 sq.1 sq.2)
    have m2 := abs_le.1 (mul_abs w4 sq.1 sq.2)
    rw [← e] at m1 m2
    push_cast at hi v1 v2 v3 v4 ⊢
    have k0 : (0 : ℤ) ≤ k := by positivity
    have k8 : (k : ℤ) < 8 := by omega
    simp only [quick.cos_sin_loop.body, e', bind_tc_ok]
    step with qmul_spec tc a2 (prod_lt (by omega) a2') as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have p1 : 0 < i3.val * i4.val ∧ i3.val * i4.val < 1000 := by
      rw [e3, e2, e4, hi]; clear * - k0 k8; constructor <;> nlinarith
    step as ⟨i5, e5⟩
    step as ⟨tc1, e6⟩
    step with qmul_spec ts a2 (prod_lt (by omega) a2') as ⟨i6, f0⟩
    step as ⟨i7, f1⟩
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
    have := abs_le.1 (show |c.val + tc1.val| ≤ 2 ^ 49 by have := abs_nonneg tc1.val; omega)
    have := abs_le.1 (show |s.val + ts1.val| ≤ 2 ^ 49 by have := abs_nonneg ts1.val; omega)
    step as ⟨c1, g1⟩
    step as ⟨s1, g2⟩
    refine ⟨_, rfl, ?_⟩
    simp only [terms]
    push_cast
    rw [← e6, ← f6, g1, g2]
  · rintro it it' ⟨c, s, tc, ts⟩ e' h1
    simp only [quick.cos_sin_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, congrArg (·.1) h1, congrArg (·.2.1) h1⟩

theorem cos_sin_spec (v : I128) (n : ℕ) (hv : v.val = n) (h : n < 2 ^ 48) :
    quick.cos_sin v ⦃ c s => (c.val, s.val) = cossin n ⦄ := by
  obtain ⟨a0, a1⟩ := angle_range n
  obtain ⟨w1, w2, -⟩ := waves_within a0 a1 8
  have := abs_nonneg (waves (angle n) 8).2.2.1
  have := abs_nonneg (waves (angle n) 8).2.2.2
  have b1 := abs_le.1 (show |(waves (angle n) 8).1| ≤ 2 ^ 49 by omega)
  have b2 := abs_le.1 (show |(waves (angle n) 8).2.1| ≤ 2 ^ 49 by omega)
  have e : cossin n = (let (c, s) := if n / 2 ^ 45 % 2 = 1 then ((waves (angle n) 8).2.1, (waves (angle n) 8).1)
      else ((waves (angle n) 8).1, (waves (angle n) 8).2.1)
    match n / 2 ^ 45 / 2 with | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)) := rfl
  have tp : quick.TWO_PI.val = 1768559438007110 := by simp [quick.TWO_PI]
  unfold quick.cos_sin
  step as ⟨i, hi⟩
  step as ⟨eighth, he⟩
  have he' : eighth.val = 2 ^ 45 := by rw [he, hi]; decide
  step as ⟨i1, e1⟩
  have e1' : i1.val = (n / 2 ^ 45 : ℕ) := by rw [e1, he', hv, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; push_cast; rfl
  step as ⟨o, eo⟩
  have eo' : o.val = n / 2 ^ 45 := by
    rw [eo, IScalar.hcast_val_eq, e1']
    have : (8 : ℤ) ≤ 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    rw [Int.emod_eq_of_lt (by positivity) (by omega), Int.toNat_natCast]
  step as ⟨i2, e2⟩
  have e2' : i2.val = (n / 2 ^ 45 : ℕ) := by
    rw [e2, UScalar.hcast_val_eq, eo']; exact small128 (by rw [abs_of_nonneg (by positivity)]; omega)
  have p : i2.val * eighth.val = (n / 2 ^ 45 : ℕ) * 2 ^ 45 := by rw [e2', he']
  step as ⟨i3, e3⟩
  step as ⟨w, ew⟩
  have ew' : w.val = (n : ℤ) % 2 ^ 45 := by omega
  step as ⟨i4, e4⟩
  have tail : ∀ (w1 : I128) (odd : Bool), mul w1.val 1768559438007110 = angle n → 0 ≤ w1.val → w1.val ≤ 2 ^ 45 →
      (odd = true ↔ n / 2 ^ 45 % 2 = 1) → (do
      let a ← quick.mul w1 quick.TWO_PI
      let a2 ← quick.mul a a
      let c ← quick.ONE
      let tc ← quick.ONE
      let (c1, s) ← quick.cos_sin_loop { start := 1#i128, «end» := 9#i128 } a2 c a tc a
      let (c2, s1) ← if odd then ok (s, c1) else ok (c1, s)
      let i5 ← o / 2#usize
      match i5.val with
      | 0 => ok (c2, s1)
      | 1 => let i6 ← -. s1
             ok (i6, c2)
      | 2 => let i6 ← -. c2
             let i7 ← -. s1
             ok (i6, i7)
      | _ => let i6 ← -. c2
             ok (s1, i6)) ⦃ c s => (c.val, s.val) = cossin n ⦄ := by
    intro w1 odd hw p0 p1 ho
    step with qmul_spec w1 _ (prod_lt (by rw [abs_of_nonneg p0]; omega) (by rw [tp]; norm_num)) as ⟨a, ea⟩
    rw [tp, hw] at ea
    step with qmul_spec a a (prod_lt (by rw [ea, abs_of_nonneg a0]; omega) (by rw [ea, abs_of_nonneg a0]; omega)) as ⟨a2, ea2⟩
    step as ⟨c, ec⟩
    step as ⟨tc, etc⟩
    step with cos_loop_spec a a2 c tc (by omega) (by omega) ea2 ec etc as ⟨c1, s, g1, g2⟩
    rw [ea] at g1 g2
    rw [e, ← g1, ← g2]
    rw [← g1] at b1
    rw [← g2] at b2
    cases odd
    all_goals
      simp only [Bool.false_eq_true, false_iff, true_iff] at ho
      simp only [ho, if_true, if_false, Bool.false_eq_true, bind_tc_ok]
      step as ⟨i5, e5⟩
      rw [eo'] at e5
      rw [← e5]
      split <;> step*
  split
  · rename_i c
    have c' : n / 2 ^ 45 % 2 = 1 := by rw [← eo', ← e4, c]; rfl
    step as ⟨w2, e5⟩
    exact tail w2 true (by rw [angle, if_pos c', e5, he', ew']) (by omega) (by omega) (iff_of_true rfl c')
  · rename_i c
    have c' : ¬ n / 2 ^ 45 % 2 = 1 := fun h => c (UScalar.eq_of_val_eq (by rw [e4, eo', h]; rfl))
    simp only [bind_tc_ok]
    exact tail w false (by rw [angle, if_neg c', ew']) (by omega) (by omega) (iff_of_false nofun c')

theorem read_take (f : Flow) (j : ℕ) : (read f j 16).take 8 = read f j 8 ∧ (read f j 16).drop 8 = read f (j + 8) 8 := by
  constructor <;> (apply List.ext_getElem <;> simp [Mldsa.read, Nat.add_assoc])
end Refine.Glaze.Rotation
