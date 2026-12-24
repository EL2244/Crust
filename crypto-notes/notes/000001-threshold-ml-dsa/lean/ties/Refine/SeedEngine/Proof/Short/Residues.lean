import Refine.SeedEngine.Statement.Short
import Refine.SeedEngine.Proof.Short.Field
import Refine.SeedEngine.Proof.Fq.Base
import Refine.SeedEngine.Proof.Fq.Residues
import Refine.SeedEngine.Proof.Pads.Short
import Refine.SeedEngine.Proof.K.Signed
/-! # Residues modulo p, their points and weights -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset Residue

theorem isS_of_val {a : U32} {n : ℕ} (h : a.val = n) (hn : n < 1021) : IsS a (n : Fs) := ⟨h ▸ hn, by rw [resS, h]⟩
theorem isS_mod {a : U32} {n : ℕ} (h : a.val = n % 1021) : IsS a (n : Fs) :=
  ⟨h ▸ Nat.mod_lt _ (by decide), by rw [resS, h, ZMod.natCast_mod]⟩
theorem isS_self {a : U32} (h : a.val < 1021) : IsS a (resS a) := ⟨h, rfl⟩
theorem isS_one : IsS 1#u32 1 := ⟨by decide, by simp [resS]⟩
theorem isS_zero : IsS 0#u32 0 := ⟨by decide, by simp [resS]⟩

theorem fp.reduce_spec (x : U32) : fp.reduce x ⦃ r => r.val = x.val % 1021 ⦄ := by
  unfold fp.reduce
  have hx : x.val < 2 ^ 32 := x.hBounds
  have hm := Pads.mod_val
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2, _⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have ei' : i.val = x.val := by rw [ei]; simp
  have e1' : i1.val = x.val * 2153793590 := by
    rw [e1, core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64, ei']
    exact Nat.mod_eq_of_lt (by show _ * 2153793590 < _; omega)
  have e2' : i2.val = x.val * 2153793590 / 2 ^ 41 := by rw [e2, e1', Nat.shiftRight_eq_div_pow]
  have e3' : i3.val = i2.val := by rw [e3, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  have e4' : i4.val = i2.val * 1021 := by
    rw [e4, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32, e3', hm]; omega
  have e5' : i5.val = x.val - i2.val * 1021 := by
    rw [e5, core.num.U32.wrapping_sub_val_eq, Refine.Mldsa.size32, e4']; omega
  exact spec_mono (Pads.once_spec i5 (by omega)) fun r hr => by omega
theorem fp.reduce_word_spec (x : U64) : fp.reduce_word x ⦃ r => r.val = x.val % 1021 ⦄ := by
  unfold fp.reduce_word
  have hx : x.val < 2 ^ 64 := x.hBounds
  step as ⟨i, ei, _⟩
  step as ⟨i1, e1⟩
  step with fp.reduce_spec as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step with fp.reduce_spec as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  have ei' : i.val = x.val / 2 ^ 32 := by rw [ei, Nat.shiftRight_eq_div_pow]
  have e1' : i1.val = x.val / 2 ^ 32 := by rw [e1, UScalar.cast_val_eq, ei']; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  have e3' : i3.val = i2.val * 108 := by
    rw [e3, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32]; exact Nat.mod_eq_of_lt (by show _ * 108 < _; omega)
  have e4' : i4.val = x.val % 2 ^ 32 := by rw [e4, UScalar.cast_val_eq]; rfl
  have e6' : i6.val = i3.val + i5.val := by rw [e6, core.num.U32.wrapping_add_val_eq, Refine.Mldsa.size32]; omega
  exact spec_mono (fp.reduce_spec i6) fun r hr => by omega
theorem fp.add_spec {x y} (a b : U32) (ha : IsS a x) (hb : IsS b y) : fp.add a b ⦃ r => IsS r (x + y) ⦄ :=
  spec_mono (Pads.fp_add a b ha.1 hb.1) fun r hr => by
    have := isS_mod (n := a.val + b.val) hr
    rwa [Nat.cast_add, ← resS, ← resS, ha.2, hb.2] at this
theorem fp.sub_spec {x y} (a b : U32) (ha : IsS a x) (hb : IsS b y) : fp.sub a b ⦃ r => IsS r (x - y) ⦄ :=
  spec_mono (Pads.fp_sub a b ha.1 hb.1) fun r hr => by
    have := isS_mod (n := a.val + (1021 - b.val)) hr
    rwa [Nat.cast_add, Nat.cast_sub hb.1.le, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg, ← resS, ← resS, ha.2, hb.2] at this
theorem fp.mul_spec {x y} (a b : U32) (ha : IsS a x) (hb : IsS b y) : fp.mul a b ⦃ r => IsS r (x * y) ⦄ := by
  unfold fp.mul
  step as ⟨i, ei⟩
  have p : a.val * b.val ≤ 1021 * 1021 := Nat.mul_le_mul ha.1.le hb.1.le
  have e : i.val = a.val * b.val := by rw [ei, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32]; omega
  refine spec_mono (fp.reduce_spec i) fun r hr => ?_
  have := isS_mod hr
  rwa [e, Nat.cast_mul, ← resS, ← resS, ha.2, hb.2] at this
theorem fp.inverse_spec {x} (a : U32) (ha : IsS a x) : fp.inverse a ⦃ r => IsS r (Ring.inverse x) ⦄ := by
  unfold fp.inverse fp.inverse_loop
  have hm := Pads.mod_val
  refine signed_loop _ 10 (fun k (s : U32 × U32) => IsS s.1 (x ^ (1019 % 2 ^ k)) ∧ IsS s.2 (x ^ 2 ^ k)) _ _ _ _ rfl rfl
    ⟨by simpa using isS_one, by simpa using ha⟩ ?_ ?_
  · rintro k u it it' ⟨out, base⟩ hu hk nx ⟨ho, hb⟩
    simp only [fp.inverse_loop.body, nx, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2, _⟩
    step as ⟨i3, e3, _⟩
    have hbit : i3 = 1#u32 ↔ Nat.testBit 1019 k := by
      rw [UScalar.eq_equiv, e3, UScalar.val_and, e2, e1, hm, hu, Nat.testBit, Nat.and_comm]
      simp [Nat.one_and_eq_mod_two]
    have h1 : (if i3 = 1#u32 then fp.mul out base else ok out) ⦃ r => IsS r (x ^ (1019 % 2 ^ (k + 1))) ⦄ := by
      rw [mod_succ_bit]
      split <;> rename_i c
      · rw [if_pos (hbit.1 c), pow_add]; exact fp.mul_spec _ _ ho hb
      · rw [if_neg (mt hbit.2 c)]; simpa using ho
    refine spec_bind h1 fun o ho' => spec_bind (fp.mul_spec _ _ hb hb) fun b hb' => (spec_ok _).2 ⟨_, rfl, ho', ?_⟩
    rwa [pow_succ, pow_mul, pow_two]
  · rintro it it' ⟨out, base⟩ nx ⟨ho, -⟩
    simp only [fp.inverse_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [← pow_sub_two (p := 1021) (by decide)]
theorem fp.inverse_spec' {x} (a : U32) (ha : IsS a x) : fp.inverse a ⦃ r => IsS r x⁻¹ ⦄ :=
  spec_mono (fp.inverse_spec a ha) fun r hr => by rwa [Ring.inverse_eq_inv'] at hr

theorem fp.phi_at_spec (U : U32) (j s : Usize) (hj : j.val < 32) (hs : s.val ≤ 32) :
    fp.phi_at U j s ⦃ r => IsS r (phi pointS (-s.val) U.val j.val) ⦄ := by
  unfold fp.phi_at
  have h : fp.phi_at_loop { start := 0#u32, «end» := 32#u32 } U j s 1#u32 1#u32 ⦃ r =>
      IsS r.1 (∏ u ∈ members U.val, (pointS u - pointS j.val)) ∧ IsS r.2 (∏ u ∈ members U.val, (pointS u + s.val)) ⦄ := by
    unfold fp.phi_at_loop
    refine span_loop steps32 _ (fun k r => IsS r.1 (∏ u ∈ (range k).filter (U.val.testBit ·), (pointS u - pointS j.val)) ∧
      IsS r.2 (∏ u ∈ (range k).filter (U.val.testBit ·), (pointS u + s.val))) _ _ _ _
      ⟨by simpa using isS_one, by simpa using isS_one⟩ ?_ ?_
    · rintro u it it' ⟨a, b⟩ - hu en ⟨ha, hb⟩
      have hu : u.val < 32 := hu
      simp only [fp.phi_at_loop.body, en, bind_tc_ok]
      step as ⟨i1, e1, _⟩
      step as ⟨i2, e2, _⟩
      have hbit := low_bit e1 e2
      rw [prod_filter_succ, prod_filter_succ]
      split <;> rename_i c
      · rw [if_pos (hbit.1 c), if_pos (hbit.1 c)]
        step as ⟨x, ex⟩
        step as ⟨y, ey⟩
        have ey' : y.val = j.val := by rw [ey, UScalar.cast_val_eq]; simp; omega
        step as ⟨z, ez⟩
        refine spec_bind (fp.sub_spec x z (isS_of_val ex (by omega)) (isS_of_val (n := j.val + 1) (by omega) (by omega))) fun d hd => ?_
        refine spec_bind (fp.mul_spec _ _ ha hd) fun a' ha' => ?_
        step as ⟨x', ex'⟩
        step as ⟨t, et⟩
        have et' : t.val = s.val := by rw [et, UScalar.cast_val_eq]; simp; omega
        step as ⟨v, ev⟩
        refine spec_bind (fp.mul_spec _ _ hb (isS_of_val (a := v) (n := u.val + 1 + s.val) (by omega) (by omega))) fun b' hb' => ?_
        exact (spec_ok _).2 (.inl ⟨_, rfl, ha', by rwa [Nat.cast_add] at hb'⟩)
      · rw [if_neg (mt hbit.2 c), if_neg (mt hbit.2 c), mul_one, mul_one]
        exact (spec_ok _).2 (.inl ⟨_, rfl, ha, hb⟩)
    · rintro it it' ⟨a, b⟩ en h
      simp only [fp.phi_at_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind h ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine spec_bind (fp.inverse_spec' b hb) fun i hi => spec_mono (fp.mul_spec _ _ ha hi) fun r hr => ?_
  convert hr using 1
  rw [phi, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun u _ => ?_
  rw [Ring.inverse_eq_inv', ← neg_mul_neg, ← inv_neg]; congr 2 <;> ring
theorem fp.lagrange_at_spec (U : U32) (j s : Usize) (hj : j.val < 32) (hs : s.val ≤ 32) :
    fp.lagrange_at U j s ⦃ r => IsS r (weight pointS (-s.val) U.val j.val) ⦄ := by
  unfold fp.lagrange_at
  step as ⟨i, ei, _⟩
  have ei' : i.val = 2 ^ j.val := by
    rw [ei, Nat.shiftLeft_eq, U32.size, U32.numBits]
    simpa using Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two hj)
  simp only [lift, bind_tc_ok]
  refine spec_bind (fp.phi_at_spec _ j s hj hs) fun p hp => spec_mono (fp.inverse_spec' p hp) fun r hr => ?_
  convert hr using 1
  rw [phi, weight, members_without U hj ei', ← prod_inv_distrib]
  refine prod_congr rfl fun u _ => ?_
  rw [Ring.inverse_eq_inv', mul_inv, inv_inv, mul_comm]

end Refine.SeedEngine.Proof
