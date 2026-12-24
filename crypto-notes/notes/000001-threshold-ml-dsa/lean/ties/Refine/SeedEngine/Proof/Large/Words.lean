import Refine.SeedEngine.Proof.Large.Field
import Refine.Mldsa.Proof.Scalar
import Refine.SeedEngine.Proof.Fq.Residues
import Refine.SeedEngine.Proof.K.Signed
/-! # Residues modulo P -/
noncomputable section
namespace Refine.SeedEngine.Large
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset Rust.Scalar Refine.SeedEngine.Proof

theorem size64' : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem size128' : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem prime_spec : large.P ⦃ r => r.val = 506115506930881 ⦄ := by
  unfold large.P
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  omega
@[step] theorem room_spec : large.ROOM ⦃ r => r.val = room P ⦄ := by
  unfold large.ROOM
  have m : U64.rMax = 2 ^ 64 - 1 := by simp [U64.rMax]
  step with prime_spec as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  rw [m, hi] at h1
  step with prime_spec as ⟨i2, h2⟩
  have h1 : i1.val = 36447 := by omega
  step as ⟨i3, h3⟩
  rw [h3, h1, h2, room_eq]
theorem prime_once (x : U64) (h : x.val < 2 ^ 63) :
    large.once x ⦃ r => r.val = if x.val < 506115506930881 then x.val else x.val - 506115506930881 ⦄ := by
  unfold large.once
  step with prime_spec as ⟨p, hp⟩
  step as ⟨y, hy⟩
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step with prime_spec as ⟨p', hp'⟩
  step as ⟨i2, h2⟩
  have e : i.val = if x.val < p.val then 1 else 0 := by
    rw [hi, hy]; exact top_of_sub (ty := .U64) (k := 63) rfl h (by omega)
  have m : Mask i1 (x.val < p.val) := Mask.of_val (by rw [h1, e]; split <;> rfl)
  have e2 : i2.val = if x.val < p.val then p'.val else 0 := by rw [h2]; exact m.and_right _
  simp only [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, hy, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq,
    Refine.Mldsa.size64, e2, hp, hp']
  split <;> omega
theorem prime_add (a b : U64) (ha : a.val < P) (hb : b.val < P) : large.add a b ⦃ r => r.val = (a.val + b.val) % P ⦄ := by
  rw [P_eq] at *
  unfold large.add
  step as ⟨x, hx⟩
  have e : x.val = a.val + b.val := by
    simp only [hx, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64]; omega
  exact spec_mono (prime_once x (by omega)) fun r hr => by rw [hr, e]; split <;> omega
theorem prime_sub (a b : U64) (ha : a.val < P) (hb : b.val < P) :
    large.sub a b ⦃ r => r.val = (a.val + (P - b.val)) % P ⦄ := by
  rw [P_eq] at *
  unfold large.sub
  step with prime_spec as ⟨p, hp⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have e : y.val = a.val + (506115506930881 - b.val) := by
    simp only [hx, hy, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq,
      Refine.Mldsa.size64, hp]; omega
  exact spec_mono (prime_once y (by omega)) fun r hr => by rw [hr, e]; split <;> omega
theorem over_spec : large.OVER ⦃ r => r.val = 10259114347278688208 ⦄ := by
  unfold large.OVER
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ 112 := by rw [hi, size128']; decide
  step with prime_spec as ⟨p, hp⟩
  step as ⟨i2, h2⟩
  have h2 : i2.val = 506115506930881 := by rw [h2, U64.cast_U128_val_eq, hp]
  step as ⟨r, hr⟩
  rw [hr, hi, h2]; norm_num
@[step] theorem primeP_spec : large.P ⦃ r => r.val = P ⦄ := P_eq ▸ prime_spec
theorem size128'' : UScalar.size .U128 = 2 ^ 128 := by rw [size_eq]; rfl

/-- The guess of the quotient is short by two at most. -/
@[step] theorem reduceP_spec (x : U128) (h : x.val < 2 ^ 110) : large.reduce x ⦃ r => r.val = x.val % P ⦄ := by
  rw [P_eq]
  unfold large.reduce
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step with over_spec as ⟨o, ho⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨g, hg⟩
  step as ⟨i6, h6⟩
  step with prime_spec as ⟨p, hp⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  rw [Nat.shiftRight_eq_div_pow] at hi h5
  have e1 : i1.val = x.val / 2 ^ 47 := by rw [h1, UScalar.cast_val_eq, hi]; show _ % 2 ^ 64 = _; omega
  have e2 : i2.val = x.val / 2 ^ 47 := by rw [h2, U64.cast_U128_val_eq, e1]
  have e4 : i4.val = x.val / 2 ^ 47 * 10259114347278688208 := by
    rw [h4, core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, size128'', e2, ho]; omega
  have eg : g.val = x.val / 2 ^ 47 * 10259114347278688208 / 2 ^ 65 := by
    rw [hg, UScalar.cast_val_eq, h5, e4]; show _ % 2 ^ 64 = _; omega
  have e6 : i6.val = x.val % 2 ^ 64 := by rw [h6, UScalar.cast_val_eq]; rfl
  have lo : g.val * 506115506930881 ≤ x.val := by omega
  have up : x.val < (g.val + 3) * 506115506930881 := by omega
  clear eg e4 e2 e1 hi h5
  have e9 : i9.val = x.val - g.val * 506115506930881 := by
    simp only [h9, h8, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq,
      Refine.Mldsa.size64, hp, e6]; omega
  step with prime_once i9 (by omega) as ⟨y, hy⟩
  refine spec_mono (prime_once y (by rw [hy]; split <;> omega)) fun r hr => ?_
  split at hr <;> split at hy <;> omega
theorem reduceP (x : U128) (h : x.val < 2 ^ 110) : large.reduce x ⦃ r => IsP r (x.val : Fp) ⦄ :=
  spec_mono (reduceP_spec x h) fun _ => isP_mod

@[step] theorem addP_spec (a b : U64) (ha : a.val < P) (hb : b.val < P) : large.add a b ⦃ r => IsP r (resP a + resP b) ⦄ :=
  spec_mono (prime_add a b ha hb) fun _ h => by simpa [resP] using isP_mod h
@[step] theorem subP_spec (a b : U64) (ha : a.val < P) (hb : b.val < P) : large.sub a b ⦃ r => IsP r (resP a - resP b) ⦄ :=
  spec_mono (prime_sub a b ha hb) fun _ h => by
    have := isP_mod h
    rwa [Nat.cast_add, Nat.cast_sub hb.le, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg] at this
theorem mul_words (a b : U64) (h : a.val * b.val < 2 ^ 128) :
    (core.num.U128.wrapping_mul (UScalar.cast .U128 a) (UScalar.cast .U128 b)).val = a.val * b.val := by
  rw [core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, size128'', U64.cast_U128_val_eq, U64.cast_U128_val_eq, Nat.mod_eq_of_lt h]
@[step] theorem mulP_spec (a b : U64) (h : a.val * b.val < 2 ^ 110) : large.mul a b ⦃ r => IsP r (resP a * resP b) ⦄ := by
  unfold large.mul
  simp only [lift, bind_tc_ok]
  have e := mul_words a b (by omega)
  refine spec_mono (reduceP _ (e ▸ h)) fun r hr => ?_
  rwa [e, Nat.cast_mul] at hr
theorem mul_lt_P {a b : ℕ} (ha : a < P) (hb : b < P) : a * b < 2 ^ 98 :=
  (Nat.mul_lt_mul'' ha hb).trans (by decide)
theorem addP {x y} (a b : U64) (ha : IsP a x) (hb : IsP b y) : large.add a b ⦃ r => IsP r (x + y) ⦄ := ha.2 ▸ hb.2 ▸ addP_spec a b ha.1 hb.1
theorem subP {x y} (a b : U64) (ha : IsP a x) (hb : IsP b y) : large.sub a b ⦃ r => IsP r (x - y) ⦄ := ha.2 ▸ hb.2 ▸ subP_spec a b ha.1 hb.1
theorem mulP {x y} (a b : U64) (ha : IsP a x) (hb : IsP b y) : large.mul a b ⦃ r => IsP r (x * y) ⦄ :=
  ha.2 ▸ hb.2 ▸ mulP_spec a b ((mul_lt_P ha.1 hb.1).trans (by norm_num))
theorem isP_one : IsP 1#u64 1 := ⟨by decide, by simp [resP]⟩
theorem isP_zero : IsP 0#u64 0 := ⟨by decide, by simp [resP]⟩

@[step] theorem powerP_spec (a e : U64) (ha : a.val < P) (he : e.val < 2 ^ 49) : large.power a e ⦃ r => IsP r (resP a ^ e.val) ⦄ := by
  unfold large.power large.power_loop
  refine signed_loop _ 49 (fun k (s : U64 × U64) => IsP s.1 (resP a ^ (e.val % 2 ^ k)) ∧ IsP s.2 (resP a ^ 2 ^ k)) _ _ _ _ rfl rfl
    ⟨by simpa [Nat.mod_one] using isP_one, by simpa using isP_self ha⟩ ?_ ?_
  · rintro k u it it' ⟨out, base⟩ hu hk nx ⟨ho, hb⟩
    simp only [large.power_loop.body, nx, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have hbit : i2 = 1#u64 ↔ e.val.testBit k := by
      rw [UScalar.eq_equiv, e2, UScalar.val_and, e1, Nat.testBit, Nat.and_comm, hu, Int.toNat_natCast]
      simp [Nat.one_and_eq_mod_two]
    have h1 : (if i2 = 1#u64 then large.mul out base else ok out) ⦃ r => IsP r (resP a ^ (e.val % 2 ^ (k + 1))) ⦄ := by
      rw [Residue.mod_succ_bit]
      split <;> rename_i c
      · rw [if_pos (hbit.1 c), pow_add]; exact mulP _ _ ho hb
      · rw [if_neg (mt hbit.2 c)]; simpa using ho
    refine spec_bind h1 fun o ho' => spec_bind (mulP _ _ hb hb) fun b hb' => ?_
    refine (spec_ok _).2 ⟨_, rfl, ho', ?_⟩
    rwa [pow_succ, pow_mul, pow_two]
  · rintro it it' ⟨out, base⟩ nx ⟨ho, -⟩
    simp only [large.power_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [Nat.mod_eq_of_lt he] at ho⟩
@[step] theorem inverseP_spec (a : U64) (ha : a.val < P) : large.inverse a ⦃ r => IsP r (Ring.inverse (resP a)) ⦄ := by
  unfold large.inverse
  step with prime_spec as ⟨p, hp⟩
  step as ⟨i, ei⟩
  refine spec_mono (powerP_spec a i ha (by omega)) fun r hr => ?_
  rwa [show i.val = P - 2 by rw [ei, hp, P_eq], Residue.pow_sub_two (by decide)] at hr
theorem inverseP {y} (x : U64) (h : IsP x y) : large.inverse x ⦃ r => IsP r y⁻¹ ⦄ :=
  spec_mono (inverseP_spec x h.1) fun r hr => by rwa [h.2, Ring.inverse_eq_inv'] at hr

@[step] theorem reduce_long_spec (x : U128) : large.reduce_long x ⦃ r => r.val = x.val % P ⦄ := by
  unfold large.reduce_long
  have hx : x.val < 2 ^ 128 := x.hBounds
  step as ⟨i, hi⟩
  rw [Nat.shiftRight_eq_div_pow] at hi
  step with reduceP_spec i (by omega) as ⟨a, ha⟩
  have la : a.val < 2 ^ 49 := by rw [ha, P_eq]; omega
  step as ⟨b, hb⟩
  have hb : b.val = a.val := by rw [hb, U64.cast_U128_val_eq]
  step as ⟨c, hc⟩
  have hc : c.val = 2 ^ 60 * a.val := by rw [hc, Nat.shiftLeft_eq, size128', hb, Nat.mod_eq_of_lt (by omega), mul_comm]
  step as ⟨d, hd⟩
  have hd : d.val = 2 ^ 60 := by rw [hd, size128']; decide
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  have hf : f.val = x.val % 2 ^ 60 := by rw [hf, UScalar.val_and, show e.val = 2 ^ 60 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨g, hg⟩
  have hg : g.val = 2 ^ 60 * a.val + x.val % 2 ^ 60 := by
    rw [hg, UScalar.val_or, hc, hf, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num))]
  refine spec_mono (reduceP_spec g (by omega)) fun r hr => ?_
  rw [hr, hg, ha, hi]
  conv_rhs => rw [← Nat.div_add_mod x.val (2 ^ 60)]
  exact (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)).add_right _
theorem reduce_longP (x : U128) : large.reduce_long x ⦃ r => IsP r (x.val : Fp) ⦄ := spec_mono (reduce_long_spec x) fun _ => isP_mod

@[step] theorem phiP_spec (U : U32) (j : Usize) (hj : j.val < 32) : large.phi U j ⦃ r => IsP r (phi pointP 0 U.val j.val) ⦄ := by
  unfold large.phi
  have big : 40 < P := by decide
  have h : large.phi_loop { start := 0#u64, «end» := 32#u64 } U j 1#u64 1#u64 ⦃ r =>
      IsP r.1 (∏ u ∈ members U.val, (pointP u - pointP j.val)) ∧ IsP r.2 (∏ u ∈ members U.val, pointP u) ⦄ := by
    unfold large.phi_loop
    refine span_loop (inst := core.iter.range.StepU64) core.iter.range.IteratorRange.next_U64_spec _
      (fun k r => IsP r.1 (∏ u ∈ (range k).filter (U.val.testBit ·), (pointP u - pointP j.val)) ∧
      IsP r.2 (∏ u ∈ (range k).filter (U.val.testBit ·), pointP u)) _ _ _ _
      ⟨by simpa using isP_one, by simpa using isP_one⟩ ?_ ?_
    · rintro u it it' ⟨a, b⟩ - hu en ⟨ha, hb⟩
      have hu : u.val < 32 := hu
      simp only [large.phi_loop.body, en, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have hbit : i2 = 1#u32 ↔ U.val.testBit u.val := by
        rw [UScalar.eq_equiv, e2, UScalar.val_and, e1, Nat.testBit, Nat.and_comm]
        simp [Nat.one_and_eq_mod_two]
      rw [Residue.prod_filter_succ, Residue.prod_filter_succ]
      split <;> rename_i c
      · rw [if_pos (hbit.1 c), if_pos (hbit.1 c)]
        step as ⟨x, ex⟩
        step as ⟨y, ey⟩
        have ey' : y.val = j.val := by rw [ey, UScalar.cast_val_eq]; simp; omega
        step as ⟨z, ez⟩
        refine spec_bind (subP x z (isP_of_val ex (by omega)) (isP_of_val (n := j.val + 1) (by omega) (by omega))) fun d hd => ?_
        refine spec_bind (mulP _ _ ha hd) fun a' ha' => ?_
        step as ⟨x', ex'⟩
        refine spec_bind (mulP _ _ hb (isP_of_val ex' (by omega))) fun b' hb' => ?_
        exact (spec_ok _).2 (.inl ⟨_, rfl, ha', hb'⟩)
      · rw [if_neg (mt hbit.2 c), if_neg (mt hbit.2 c), mul_one, mul_one]
        exact (spec_ok _).2 (.inl ⟨_, rfl, ha, hb⟩)
    · rintro it it' ⟨a, b⟩ en h
      simp only [large.phi_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind h ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine spec_bind (inverseP b hb) fun i hi => spec_mono (mulP _ _ ha hi) fun r hr => ?_
  convert hr using 1
  rw [phi, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun u _ => ?_
  rw [Ring.inverse_eq_inv', ← neg_mul_neg, ← inv_neg]; congr 2 <;> ring
@[step] theorem lagrangeP_spec (U : U32) (j : Usize) (hj : j.val < 32) :
    large.lagrange U j ⦃ r => IsP r (weight pointP 0 U.val j.val) ⦄ := by
  unfold large.lagrange
  step as ⟨i, ei, _⟩
  have ei' : i.val = 2 ^ j.val := by
    rw [ei, Nat.shiftLeft_eq, U32.size, U32.numBits]
    simpa using Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two hj)
  simp only [lift, bind_tc_ok]
  refine spec_bind (phiP_spec _ j hj) fun p hp => spec_mono (inverseP p hp) fun r hr => ?_
  convert hr using 1
  rw [phi, weight, Residue.members_without U hj ei', ← prod_inv_distrib]
  refine prod_congr rfl fun u _ => ?_
  rw [Ring.inverse_eq_inv', mul_inv, inv_inv, mul_comm]

end Refine.SeedEngine.Large
