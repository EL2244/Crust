import Refine.SeedEngine.Statement.PrimeCalls
import Refine.SeedEngine.Proof.Prime.Field
import Refine.SeedEngine.Proof.PadsPrimes
import Refine.SeedEngine.Proof.Fq.Residues
import Refine.SeedEngine.Proof.K.Signed
/-! # Residues modulo P -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset Pads Rust.Scalar

theorem primeP_spec : prime.P ⦃ r => r.val = wideP ⦄ := wideP_eq ▸ prime_spec
theorem size128'' : UScalar.size .U128 = 2 ^ 128 := by rw [size_eq]; rfl

/-- The guess of the quotient is short by two at most. -/
@[step] theorem reduceP_spec (x : U128) (h : x.val < 2 ^ 110) : prime.reduce x ⦃ r => r.val = x.val % wideP ⦄ := by
  rw [wideP_eq]
  unfold prime.reduce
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
  have e4 : i4.val = x.val / 2 ^ 47 * 14324188220724309553 := by
    rw [h4, core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, size128'', e2, ho]; omega
  have eg : g.val = x.val / 2 ^ 47 * 14324188220724309553 / 2 ^ 65 := by
    rw [hg, UScalar.cast_val_eq, h5, e4]; show _ % 2 ^ 64 = _; omega
  have e6 : i6.val = x.val % 2 ^ 64 := by rw [h6, UScalar.cast_val_eq]; rfl
  have lo : g.val * 362484545617921 ≤ x.val := by omega
  have up : x.val < (g.val + 3) * 362484545617921 := by omega
  clear eg e4 e2 e1 hi h5
  have e9 : i9.val = x.val - g.val * 362484545617921 := by
    simp only [h9, h8, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq,
      Refine.Mldsa.size64, hp, e6]; omega
  step with prime_once i9 (by omega) as ⟨y, hy⟩
  refine spec_mono (prime_once y (by rw [hy]; split <;> omega)) fun r hr => ?_
  split at hr <;> split at hy <;> omega
theorem reduceP (x : U128) (h : x.val < 2 ^ 110) : prime.reduce x ⦃ r => IsP r (x.val : Fp) ⦄ :=
  spec_mono (reduceP_spec x h) fun _ => isP_mod

@[step] theorem addP_spec (a b : U64) (ha : a.val < wideP) (hb : b.val < wideP) : prime.add a b ⦃ r => IsP r (resP a + resP b) ⦄ :=
  spec_mono (prime_add a b ha hb) fun _ h => by simpa [resP] using isP_mod h
@[step] theorem subP_spec (a b : U64) (ha : a.val < wideP) (hb : b.val < wideP) : prime.sub a b ⦃ r => IsP r (resP a - resP b) ⦄ :=
  spec_mono (prime_sub a b ha hb) fun _ h => by
    have := isP_mod h
    rwa [Nat.cast_add, Nat.cast_sub hb.le, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg] at this
theorem mul_words (a b : U64) (h : a.val * b.val < 2 ^ 128) :
    (core.num.U128.wrapping_mul (UScalar.cast .U128 a) (UScalar.cast .U128 b)).val = a.val * b.val := by
  rw [core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, size128'', U64.cast_U128_val_eq, U64.cast_U128_val_eq, Nat.mod_eq_of_lt h]
@[step] theorem mulP_spec (a b : U64) (h : a.val * b.val < 2 ^ 110) : prime.mul a b ⦃ r => IsP r (resP a * resP b) ⦄ := by
  unfold prime.mul
  simp only [lift, bind_tc_ok]
  have e := mul_words a b (by omega)
  refine spec_mono (reduceP _ (e ▸ h)) fun r hr => ?_
  rwa [e, Nat.cast_mul] at hr
theorem mul_lt_P {a b : ℕ} (ha : a < wideP) (hb : b < wideP) : a * b < 2 ^ 98 :=
  (Nat.mul_lt_mul'' ha hb).trans (by decide)
theorem addP {x y} (a b : U64) (ha : IsP a x) (hb : IsP b y) : prime.add a b ⦃ r => IsP r (x + y) ⦄ := ha.2 ▸ hb.2 ▸ addP_spec a b ha.1 hb.1
theorem subP {x y} (a b : U64) (ha : IsP a x) (hb : IsP b y) : prime.sub a b ⦃ r => IsP r (x - y) ⦄ := ha.2 ▸ hb.2 ▸ subP_spec a b ha.1 hb.1
theorem mulP {x y} (a b : U64) (ha : IsP a x) (hb : IsP b y) : prime.mul a b ⦃ r => IsP r (x * y) ⦄ :=
  ha.2 ▸ hb.2 ▸ mulP_spec a b ((mul_lt_P ha.1 hb.1).trans (by norm_num))
theorem isP_one : IsP 1#u64 1 := ⟨by decide, by simp [resP]⟩
theorem isP_zero : IsP 0#u64 0 := ⟨by decide, by simp [resP]⟩

@[step] theorem powerP_spec (a e : U64) (ha : a.val < wideP) (he : e.val < 2 ^ 49) : prime.power a e ⦃ r => IsP r (resP a ^ e.val) ⦄ := by
  unfold prime.power prime.power_loop
  refine signed_loop _ 49 (fun k (s : U64 × U64) => IsP s.1 (resP a ^ (e.val % 2 ^ k)) ∧ IsP s.2 (resP a ^ 2 ^ k)) _ _ _ _ rfl rfl
    ⟨by simpa [Nat.mod_one] using isP_one, by simpa using isP_self ha⟩ ?_ ?_
  · rintro k u it it' ⟨out, base⟩ hu hk nx ⟨ho, hb⟩
    simp only [prime.power_loop.body, nx, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have hbit : i2 = 1#u64 ↔ e.val.testBit k := by
      rw [UScalar.eq_equiv, e2, UScalar.val_and, e1, Nat.testBit, Nat.and_comm, hu, Int.toNat_natCast]
      simp [Nat.one_and_eq_mod_two]
    have h1 : (if i2 = 1#u64 then prime.mul out base else ok out) ⦃ r => IsP r (resP a ^ (e.val % 2 ^ (k + 1))) ⦄ := by
      rw [Residue.mod_succ_bit]
      split <;> rename_i c
      · rw [if_pos (hbit.1 c), pow_add]; exact mulP _ _ ho hb
      · rw [if_neg (mt hbit.2 c)]; simpa using ho
    refine spec_bind h1 fun o ho' => spec_bind (mulP _ _ hb hb) fun b hb' => ?_
    refine (spec_ok _).2 ⟨_, rfl, ho', ?_⟩
    rwa [pow_succ, pow_mul, pow_two]
  · rintro it it' ⟨out, base⟩ nx ⟨ho, -⟩
    simp only [prime.power_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [Nat.mod_eq_of_lt he] at ho⟩
@[step] theorem inverseP_spec (a : U64) (ha : a.val < wideP) : prime.inverse a ⦃ r => IsP r (Ring.inverse (resP a)) ⦄ := by
  unfold prime.inverse
  step with prime_spec as ⟨p, hp⟩
  step as ⟨i, ei⟩
  refine spec_mono (powerP_spec a i ha (by omega)) fun r hr => ?_
  rwa [show i.val = wideP - 2 by rw [ei, hp, wideP_eq], Residue.pow_sub_two (by decide)] at hr
theorem inverseP {y} (x : U64) (h : IsP x y) : prime.inverse x ⦃ r => IsP r y⁻¹ ⦄ :=
  spec_mono (inverseP_spec x h.1) fun r hr => by rwa [h.2, Ring.inverse_eq_inv'] at hr

@[step] theorem upP_spec (a : U64) (h : a.val < 2 ^ 17) :
    prime.up a ⦃ r => r.val = 330 * q * a.val + a.val / 2 ^ 16 ∧ r.val < wideP ⦄ := by
  unfold prime.up
  step with prime_spec as ⟨p, hp⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  rw [Nat.shiftRight_eq_div_pow] at h1 h3
  have h1 : i1.val = 2765537610 := by omega
  have e2 : i2.val = 2765537610 * a.val := by
    rw [h2, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, h1, Refine.Mldsa.size64]; exact Nat.mod_eq_of_lt (by omega)
  rw [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64, e2, h3, Nat.mod_eq_of_lt (by omega), wideP_eq]
  exact ⟨rfl, by omega⟩
@[step] theorem downP_spec (a : U64) (h : a.val < wideP) : prime.down a ⦃ r => r.val = 2 ^ 41 * a.val / wideP ⦄ := by
  rw [wideP_eq] at h ⊢
  unfold prime.down
  step as ⟨i, hi⟩
  step with over_spec as ⟨o, ho⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨g, hg⟩
  step as ⟨i4, h4⟩
  step with prime_spec as ⟨p, hp⟩
  step as ⟨i6, h6⟩
  step as ⟨rest, hr⟩
  step with prime_spec as ⟨p', hp'⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  rw [Nat.shiftRight_eq_div_pow] at h3
  have e2 : i2.val = a.val * 14324188220724309553 := by
    rw [h2, core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, size128'', hi, U64.cast_U128_val_eq, ho]; omega
  have eg : g.val = a.val * 14324188220724309553 / 2 ^ 71 := by
    rw [hg, UScalar.cast_val_eq, h3, e2]; show _ % 2 ^ 64 = _; omega
  have lo : g.val * 362484545617921 ≤ 2 ^ 41 * a.val := by omega
  have up : 2 ^ 41 * a.val < (g.val + 2) * 362484545617921 := by omega
  clear eg e2 h3
  have e4 : i4.val = 2 ^ 41 * a.val % 2 ^ 64 := by rw [h4, Nat.shiftLeft_eq, size64', mul_comm]
  have er : rest.val = 2 ^ 41 * a.val - g.val * 362484545617921 := by
    simp only [hr, h6, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq,
      Refine.Mldsa.size64, hp, e4]; omega
  have e9 : i9.val = if rest.val < p'.val then 1 else 0 := by
    rw [h9, h8]; exact top_of_sub (ty := .U64) (k := 63) rfl (by omega) (by omega)
  have e10 : i10.val = if rest.val < p'.val then 0 else 1 := by
    rw [h10, UScalar.val_xor, e9]; split <;> rfl
  have small : g.val < 2 ^ 42 := by omega
  have e10' : i10.val ≤ 1 := by rw [e10]; split <;> omega
  rw [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64, Nat.mod_eq_of_lt (by omega), e10, hp']
  split <;> omega

@[step] theorem phiP_spec (U : U32) (j : Usize) (hj : j.val < 32) : prime.phi U j ⦃ r => IsP r (phi pointP 0 U.val j.val) ⦄ := by
  unfold prime.phi
  have big : 40 < wideP := by decide
  have h : prime.phi_loop { start := 0#u64, «end» := 32#u64 } U j 1#u64 1#u64 ⦃ r =>
      IsP r.1 (∏ u ∈ members U.val, (pointP u - pointP j.val)) ∧ IsP r.2 (∏ u ∈ members U.val, pointP u) ⦄ := by
    unfold prime.phi_loop
    refine span_loop (inst := core.iter.range.StepU64) core.iter.range.IteratorRange.next_U64_spec _
      (fun k r => IsP r.1 (∏ u ∈ (range k).filter (U.val.testBit ·), (pointP u - pointP j.val)) ∧
      IsP r.2 (∏ u ∈ (range k).filter (U.val.testBit ·), pointP u)) _ _ _ _
      ⟨by simpa using isP_one, by simpa using isP_one⟩ ?_ ?_
    · rintro u it it' ⟨a, b⟩ - hu en ⟨ha, hb⟩
      have hu : u.val < 32 := hu
      simp only [prime.phi_loop.body, en, bind_tc_ok]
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
      simp only [prime.phi_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind h ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine spec_bind (inverseP b hb) fun i hi => spec_mono (mulP _ _ ha hi) fun r hr => ?_
  convert hr using 1
  rw [phi, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun u _ => ?_
  rw [Ring.inverse_eq_inv', ← neg_mul_neg, ← inv_neg]; congr 2 <;> ring
@[step] theorem lagrangeP_spec (U : U32) (j : Usize) (hj : j.val < 32) :
    prime.lagrange U j ⦃ r => IsP r (weight pointP 0 U.val j.val) ⦄ := by
  unfold prime.lagrange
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

end Refine.SeedEngine.Proof
