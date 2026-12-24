import Refine.Pingo.Proof.Steering.Norm
import Rust.Pingo.Funs
/-! # pair is the method of Box and Muller -/
noncomputable section
namespace Refine.Pingo.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical pingo Finset
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow Runs retry roundedUp draws firstKept two)
open Refine.Glaze.Rotation

open latent.rotation

theorem one_eq : latent.rotation.pair.ONE = ok 281474976710656#i128 := by
  have : latent.rotation.pair.ONE ⦃ r => r.val = 2 ^ 48 ⦄ := by
    unfold latent.rotation.pair.ONE
    step as ⟨r, e⟩
    rw [e]; exact (shl128 (k := 48) (by norm_num)).trans (by norm_num)
  obtain ⟨r, e, h⟩ := spec_imp_exists this
  rw [e, (IScalar.eq_of_val_eq (by rw [h]; rfl) : r = 281474976710656#i128)]
theorem pmul_spec (a b : I128) (h : |a.val * b.val| < 2 ^ 126) : latent.rotation.pair.mul a b ⦃ r => r.val = mul a.val b.val ⦄ := by
  have h' := abs_lt.1 h
  unfold latent.rotation.pair.mul
  simp only [one_eq, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i2, h2⟩
  have e2 : i2.val = 2 ^ 47 := by rw [h2]; rfl
  step as ⟨i3, h3⟩
  step as ⟨r, e⟩
  rw [e, shr_eq, h3, hi, e2]; rfl

theorem ln_loop (t : I128) (h0 : 0 ≤ t.val) (h : t.val ≤ 2 ^ 48) :
    pair_loop0 ⟨0#i128, 16#i128⟩ t t 0#i128 ⦃ r => r.val = (series t.val 16).1 ⦄ := by
  unfold pair_loop0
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
    simp only [pair_loop0.body, e', bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2' : i2.val = (series t.val k).2.tdiv (2 * k + 1) := by rw [e2, h1, e1, e0, hi]
    dsimp only at a' b'
    step as ⟨s1, e3⟩
    step with pmul_spec t t (prod_lt (by rw [abs_of_nonneg h0]; omega) (by rw [abs_of_nonneg h0]; omega)) as ⟨t2, e⟩
    step with pmul_spec u t2 (prod_lt (by rw [h1, abs_of_nonneg c]; omega) (by rw [e, abs_of_nonneg sq.1]; omega)) as ⟨u1, e4⟩
    exact ⟨_, rfl, by rw [series_succ, e4, h1, e], by rw [series_succ, e3, h2, e2']⟩
  · rintro it it' ⟨u, s⟩ e' ⟨-, h2⟩
    simp only [pair_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩

theorem cos_loop (a c : I128) (h0 : 0 ≤ a.val) (h : a.val ≤ 2 ^ 48) (hc : c.val = 2 ^ 48) :
    pair_loop1 ⟨1#i128, 9#i128⟩ a c a c a ⦃ x y => x.val = (waves a.val 8).1 ∧ y.val = (waves a.val 8).2.1 ⦄ := by
  unfold pair_loop1
  have sq := square_range h0 h
  obtain ⟨a2, ea, e⟩ := spec_imp_exists (pmul_spec a a (prod_lt (by rw [abs_of_nonneg h0]; omega) (by rw [abs_of_nonneg h0]; omega)))
  refine loop128 _ (fun k s => (s.1.val, s.2.1.val, s.2.2.1.val, s.2.2.2.val) = waves a.val (k - 1)) _ _ _ 1 9 _ rfl rfl
    (by omega) (by simp [waves, hc]) ?_ ?_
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
    simp only [pair_loop1.body, e', ea, bind_tc_ok]
    step with pmul_spec tc a2 (prod_lt (by omega) a2') as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have p1 : 0 < i3.val * i4.val ∧ i3.val * i4.val < 1000 := by
      rw [e3, e2, e4, hi]; clear * - k0 k8; constructor <;> nlinarith
    step as ⟨i5, e5⟩
    step as ⟨tc1, e6⟩
    step with pmul_spec ts a2 (prod_lt (by omega) a2') as ⟨i6, f0⟩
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
    simp only [pair_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, congrArg (·.1) h1, congrArg (·.2.1) h1⟩

theorem radius_all {x : ℕ} (h : x < 2 ^ 64) : 0 ≤ radius x ∧ radius x ≤ 2 ^ 52 := by
  obtain ⟨a, b, -⟩ := lnf_all (x := x + 1) (by omega) (by omega)
  refine ⟨by unfold radius; positivity, ?_⟩
  have : Nat.sqrt ((-2 * lnf (x + 1)).toNat * 2 ^ 48) < 2 ^ 52 := by rw [Nat.sqrt_lt']; omega
  unfold radius; omega
theorem box_all {x : ℕ} (y : ℕ) (h : x < 2 ^ 64) : |(box x y).1| ≤ 2 ^ 53 ∧ |(box x y).2| ≤ 2 ^ 53 := by
  obtain ⟨a, b⟩ := radius_all h
  have key : ∀ c : ℤ, |c| ≤ 2 ^ 49 → |mul (radius x) c| ≤ 2 ^ 53 := fun c hc => by
    refine roundedUp_abs (by norm_num) ?_
    rw [abs_mul, abs_of_nonneg a]
    exact (mul_le_mul b hc (abs_nonneg c) (by norm_num)).trans (by norm_num)
  exact ⟨key _ (cossin_le _).1, key _ (cossin_le _).2⟩

theorem cast_u128 (z : I128) (h : 0 ≤ z.val) : (IScalar.hcast .U128 z).val = z.val.toNat := by
  have : z.val < 2 ^ 127 := by scalar_tac
  rw [IScalar.hcast_val_eq]
  show (z.val % 2 ^ 128 : ℤ).toNat = _
  omega
theorem root_val (u : U128) (L : ℕ) (hL : L < 2 ^ 60) (h : u.val = L) : (do
    let a ← (u <<< 48#i32 : Result U128); core.num.U128.isqrt a) ⦃ r => (UScalar.hcast .I128 r).val = Nat.sqrt (L * 2 ^ 48) ⦄ := by
  step as ⟨a, ea⟩
  have ea' : a.val = L * 2 ^ 48 := by
    rw [ea, h, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)
  refine spec_mono (isqrt_val a) fun r hr => ?_
  have : Nat.sqrt (L * 2 ^ 48) < 2 ^ 54 := by rw [Nat.sqrt_lt']; omega
  rw [UScalar.hcast_val_eq, hr, ea']; exact small128 (by rw [abs_lt]; omega)

theorem pair_spec (x y : U64) : latent.rotation.pair x y ⦃ a b => (a.val, b.val) = box x.val y.val ⦄ := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  have hy : y.val < 2 ^ 64 := by scalar_tac
  obtain ⟨n, hn⟩ : ∃ n, n = x.val + 1 := ⟨_, rfl⟩
  obtain ⟨z0, z1, l3⟩ := lnf_all (x := n) (by omega) (by omega)
  obtain ⟨m1, m2⟩ := mant_range (x := n) (by omega)
  obtain ⟨a1, a2⟩ := arg_range (x := n) (by omega)
  have cx : (UScalar.hcast .I128 x).val = x.val := by rw [UScalar.hcast_val_eq]; exact small128 (by rw [abs_lt]; omega)
  unfold latent.rotation.pair
  simp only [one_eq, lift, bind_tc_ok]
  step as ⟨x1, e0⟩
  have e0' : x1.val = n := by rw [e0, cx, hn]; push_cast; rfl
  have e1' : (UScalar.hcast .I128 (core.num.I128.leading_zeros x1)).val = 127 - (Nat.log 2 n : ℤ) := by
    rw [UScalar.hcast_val_eq, leading x1 n e0' (by omega)]
    exact (small128 (by rw [abs_of_nonneg (by positivity)]; omega)).trans (by omega)
  step as ⟨lead, el⟩
  have el' : lead.val = Nat.log 2 n := by omega
  step as ⟨i2, e2⟩
  have e2' : i2.val = n * 2 ^ 48 := by
    rw [e2, e0']; exact shl128 (k := 48) (by rw [abs_of_nonneg (by omega)]; omega)
  step as ⟨m, em⟩
  have em' : m.val = mant n := by rw [em, shr_eq, e2', el', Int.toNat_natCast]; rfl
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have e5' : i5.val = (mant n - 2 ^ 48) * 2 ^ 48 := by
    rw [e5, e4, em']; exact shl128 (k := 48) (by rw [abs_lt]; constructor <;> simp <;> omega)
  step as ⟨i7, e7⟩
  step as ⟨t, et⟩
  have et' : t.val = arg n := by rw [et, e5', e7, em', Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
  step with ln_loop t (by omega) (by omega) as ⟨s, es⟩
  obtain ⟨s0, -⟩ := series_mono a1 le_rfl 16
  obtain ⟨s1, -⟩ := series_small a1 (by omega) 16
  rw [et'] at es
  step as ⟨i8, e8⟩
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  have e12' : i12.val = lnf n := by rw [e12, e8, es, e11, e10, el', lnf_eq]
  have rad : radius x.val = Nat.sqrt ((-2 * i12.val).toNat * 2 ^ 48) := by rw [e12', hn]; rfl
  obtain ⟨r0, r1⟩ := radius_all hx
  rw [← e12'] at z0 z1
  clear e12' e12 e11 e10 e8 s0 s1 es et' et e7 e5' e5 e4 em' em e2' e2 el' el e1' e0' a1 a2 m1 m2 l3
  step as ⟨i13, e13⟩
  have e13' : i13.val = -2 * i12.val := e13
  have e14 : (IScalar.hcast .U128 i13).val = (-2 * i12.val).toNat := by rw [cast_u128 _ (by omega), e13']
  rw [← bind_assoc]
  refine spec_bind (root_val _ _ (by omega) e14) fun i16 er => ?_
  rw [← rad] at er
  generalize UScalar.hcast .I128 i16 = r at er
  step as ⟨i17, e17⟩
  obtain ⟨k, hk⟩ : ∃ k, k = y.val / 2 ^ 16 := ⟨_, rfl⟩
  have k48 : k < 2 ^ 48 := by omega
  have ev : (UScalar.hcast .I128 i17).val = k := by
    rw [UScalar.hcast_val_eq, e17, Nat.shiftRight_eq_div_pow, hk]; exact small128 (by rw [abs_lt]; simp; omega)
  generalize UScalar.hcast .I128 i17 = v at ev
  obtain ⟨eighth, he, he'⟩ : ∃ u : I128, 281474976710656#i128 / 8#i128 = ok u ∧ u.val = 2 ^ 45 := by
    obtain ⟨u, e, h⟩ := IScalar.div_spec (x := 281474976710656#i128) (y := 8#i128) (by simp) (by simp)
    exact ⟨u, e, h.trans (by decide)⟩
  simp only [he, bind_tc_ok]
  step as ⟨o, eo⟩
  have eo' : o.val = (k / 2 ^ 45 : ℕ) := by rw [eo, he', ev, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; push_cast; rfl
  step as ⟨w, ew⟩
  have ew' : w.val = (k : ℤ) % 2 ^ 45 := by rw [ew, he', ev, Int.tmod_eq_emod_of_nonneg (by positivity)]
  obtain ⟨odd, ho, ho'⟩ : ∃ u : I128, o % 2#i128 = ok u ∧ (u = 1#i128 ↔ k / 2 ^ 45 % 2 = 1) := by
    obtain ⟨u, e, h⟩ := spec_imp_exists (IScalar.rem_spec o (y := 2#i128) (by simp))
    refine ⟨u, e, ?_⟩
    rw [eo', Int.tmod_eq_emod_of_nonneg (by positivity)] at h
    rw [IScalar.eq_equiv]; simp at h ⊢; omega
  simp only [ho, bind_tc_ok]
  obtain ⟨g0, g1⟩ := angle_range k
  have hw : (if odd = 1#i128 then eighth - w else ok w) ⦃ w1 => mul w1.val 1768559438007110 = angle k ∧ 0 ≤ w1.val ∧ w1.val ≤ 2 ^ 45 ⦄ := by
    split
    · rename_i c
      step as ⟨w2, e5⟩
      exact ⟨by rw [angle, if_pos (ho'.1 c), e5, he', ew'], by omega, by omega⟩
    · rename_i c
      exact (spec_ok _).2 ⟨by rw [angle, if_neg (mt ho'.2 c), ew'], by omega, by omega⟩
  refine spec_bind hw fun w1 ⟨q1, q2, q3⟩ => ?_
  step with pmul_spec w1 1768559438007110#i128 (prod_lt (by rw [abs_of_nonneg q2]; omega) (by simp)) as ⟨a, ea⟩
  replace ea : a.val = angle k := ea.trans q1
  step with cos_loop a 281474976710656#i128 (by omega) (by omega) rfl as ⟨c1, sn, p1, p2⟩
  rw [ea] at p1 p2
  obtain ⟨w1', w2', -⟩ := waves_within g0 g1 8
  have := abs_nonneg (waves (angle k) 8).2.2.1
  have := abs_nonneg (waves (angle k) 8).2.2.2
  have hs : (if odd = 1#i128 then ok (sn, c1) else ok (c1, sn) : Result (I128 × I128)) ⦃ c s => |c.val| ≤ 2 ^ 49 ∧ |s.val| ≤ 2 ^ 49 ∧
      cossin k = match k / 2 ^ 45 / 2 with | 0 => (c.val, s.val) | 1 => (-s.val, c.val) | 2 => (-c.val, -s.val) | _ => (s.val, -c.val) ⦄ := by
    rw [cossin_eq, ← p1, ← p2]
    rw [← p1] at w1'
    rw [← p2] at w2'
    split
    · rename_i c; rw [if_pos (ho'.1 c)]; exact (spec_ok _).2 ⟨by omega, by omega, rfl⟩
    · rename_i c; rw [if_neg (mt ho'.2 c)]; exact (spec_ok _).2 ⟨by omega, by omega, rfl⟩
  refine spec_bind hs ?_
  rintro ⟨c2, s2⟩ ⟨b1, b2, b3⟩
  have := abs_le.1 b1; have := abs_le.1 b2
  simp only [uncurry_apply_pair]
  step as ⟨n1, f1⟩
  step as ⟨n2, f2⟩
  step as ⟨n3, f3⟩
  step as ⟨n4, f4⟩
  have eu : (IScalar.hcast .Usize o).val = k / 2 ^ 45 := by
    rw [IScalar.hcast_val_eq, eo']
    have : (8 : ℤ) ≤ 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    rw [Int.emod_eq_of_lt (by positivity) (by omega), Int.toNat_natCast]
  step as ⟨j, ej⟩
  rw [eu] at ej
  obtain ⟨⟨u1, u2⟩, eu0, eu1⟩ := spec_imp_exists (Array.index_usize_spec (Array.make 4#usize [(c2, s2), (n1, c2), (n2, n3), (s2, n4)]) j (by simp; omega))
  simp only [eu0, bind_tc_ok]
  have cs : (u1.val, u2.val) = cossin k := by
    rw [b3, ← ej]
    have : j.val < 4 := by omega
    have eu2 : (u1, u2) = [(c2, s2), (n1, c2), (n2, n3), (s2, n4)][j.val]! := by rw [eu1, getElem!_pos _ _ (by simpa using this)]; rfl
    clear eu1 eu0
    generalize j.val = j' at *
    interval_cases j' <;> simp at eu2 <;> simp [eu2, f1, f2, f3, f4]
  obtain ⟨c49, s49⟩ := cossin_le k
  rw [← cs] at c49 s49
  have pr (z : I128) (hz : |z.val| ≤ 2 ^ 49) : |r.val * z.val| < 2 ^ 126 := prod_lt (by rw [er, abs_of_nonneg r0]; exact r1) (by omega)
  simp only [uncurry_apply_pair]
  step with pmul_spec r u1 (pr _ c49) as ⟨g1, hg1⟩
  step with pmul_spec r u2 (pr _ s49) as ⟨g2, hg2⟩
  rw [hg1, hg2, er, Glaze.Rotation.box, ← hk, ← cs]; rfl

end Refine.Pingo.Turn
