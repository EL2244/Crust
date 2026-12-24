import Refine.SeedEngine.Proof.Small.Field
/-! # Points and weights in E -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine
variable {m : ℕ} {x y : K}

theorem inverse_prod {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → R) :
    Ring.inverse (∏ i ∈ s, f i) = ∏ i ∈ s, Ring.inverse (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, Ring.mul_inverse_rev, ih, mul_comm]
theorem inverse_inverse {R : Type} [CommRing R] (hf : IsField R) (y : R) : Ring.inverse (Ring.inverse y) = y := by
  let _ := hf.toField
  rw [Ring.inverse_eq_inv', inv_inv]
/-- One inversion serves all denominators. -/
theorem phi_eq {R : Type} [CommRing R] (p : ℕ → R) (a : R) (U j : ℕ) :
    phi p a U j = (∏ u ∈ members U, (p j - p u)) * Ring.inverse (∏ u ∈ members U, (a - p u)) := by
  rw [phi, Finset.prod_mul_distrib, inverse_prod]
/-- In a field, a weight is the inverse of the value of phi on the other members. -/
theorem weight_eq {R : Type} [CommRing R] (hf : IsField R) (p : ℕ → R) (a : R) {P U j : ℕ} (h : members U = (members P).erase j) :
    weight p a P j = Ring.inverse (phi p a U j) := by
  rw [weight, phi, inverse_prod, h]
  exact Finset.prod_congr rfl fun u _ => by rw [Ring.mul_inverse_rev, inverse_inverse hf]
theorem prod_bits {R : Type} [CommRing R] (f : ℕ → R) (U k : ℕ) :
    ∏ u ∈ Finset.range (k + 1) with U.testBit u, f u = (∏ u ∈ Finset.range k with U.testBit u, f u) * if U.testBit k then f k else 1 := by
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_range_succ]
theorem isE_point {n u : ℕ} {b : U8} (hn : n < 2 ^ m) (hu : u < n) (e : b.val = u + 1) : IsE m b (pointE m u) :=
  ⟨by omega, by rw [e]; rfl⟩
theorem cast_small (u : I32) (k : ℕ) (hu : u.val = k) (hk : k < 32) : lift (IScalar.hcast .U8 u) ⦃ r => r.val = k ⦄ := by
  simp only [lift, spec_ok]
  have := IScalar.hcast_val_eq .U8 u
  simp only [UScalarTy.numBits] at this
  omega
theorem phiE_spec (n : ℕ) (e : small.Small) (U : U32) (j : Usize) (a : U8) (h : IsSmall e m) (ha : IsE m a x) (hn : n < 2 ^ m)
    (hU : U.val < 2 ^ n) (hj : j.val < n) (hj' : j.val < 32) :
    small.Small.phi_at e U j a ⦃ r => IsE m r (phi (pointE m) x U.val j.val) ⦄ := by
  unfold small.Small.phi_at small.Small.phi_at_loop
  refine spec_bind (signed_loop _ 32 (fun k (s : U8 × U8) =>
      IsE m s.1 (∏ u ∈ Finset.range k with U.val.testBit u, (pointE m j.val - pointE m u)) ∧
      IsE m s.2 (∏ u ∈ Finset.range k with U.val.testBit u, (x - pointE m u)))
    (fun s => IsE m s.1 (∏ u ∈ members U.val, (pointE m j.val - pointE m u)) ∧ IsE m s.2 (∏ u ∈ members U.val, (x - pointE m u)))
    _ _ _ rfl rfl ⟨by simpa using isE_one h.1, by simpa using isE_one h.1⟩ ?_ ?_) ?_
  · rintro k u it it' ⟨above, below⟩ hu hk nx ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [small.Small.phi_at_loop.body, nx, bind_tc_ok, prod_bits]
    step as ⟨i, hi⟩
    step as ⟨i1, e1⟩
    have hb : i1 = 1#u32 ↔ U.val.testBit k := by
      rw [UScalar.eq_equiv, e1, UScalar.val_and, hi, show (1#u32 : U32).val = 1 from rfl, shr_and_one]
      simp [hu]
    split
    · have hk' := hb.1 ‹_›
      have hkn : k < n := by
        by_contra c
        rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at hk'
        exact absurd hk' (by simp)
      step with cast_small u k hu hk as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      have e4' : i4.val = j.val := by rw [e4, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
      step as ⟨i5, e5⟩
      have p3 : IsE m i3 (pointE m k) := isE_point hn hkn (by omega)
      have p5 : IsE m i5 (pointE m j.val) := isE_point hn hj (by omega)
      simp only [lift, bind_tc_ok]
      refine spec_bind (mulE_spec e _ _ h h1 (p3.xor p5)) fun s hs => ?_
      have c := cast_small u k hu hk
      simp only [lift, spec_ok] at c
      step as ⟨i8, e8⟩
      have p8 : IsE m i8 (pointE m k) := isE_point hn hkn (by omega)
      refine spec_bind (mulE_spec e _ _ h h2 (p8.xor ha)) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rwa [if_pos hk', CharTwo.sub_eq_add (pointE m j.val) (pointE m k), add_comm (pointE m j.val)]
      · rwa [if_pos hk', CharTwo.sub_eq_add x (pointE m k), add_comm x]
    · have : U.val.testBit k = false := by simpa [hb] using ‹¬ i1 = 1#u32›
      exact (spec_ok _).2 ⟨_, rfl, by simpa [this] using h1, by simpa [this] using h2⟩
  · rintro it it' ⟨above, below⟩ nx hI
    simp only [small.Small.phi_at_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · rintro ⟨above, below⟩ ⟨h1, h2⟩
    rw [phi_eq]
    exact spec_bind (inverseE_spec e below h h2) fun i hi => mulE_spec e above i h h1 hi
theorem lagrange_atE_spec (n : ℕ) (e : small.Small) (U : U32) (j : Usize) (a : U8) (h : IsSmall e m) (ha : IsE m a x) (hn : n < 2 ^ m)
    (hU : U.val < 2 ^ n) (hj : j.val < n) (hj' : j.val < 32) :
    small.Small.lagrange_at e U j a ⦃ r => IsE m r (weight (pointE m) x U.val j.val) ⦄ := by
  unfold small.Small.lagrange_at
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have lt : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right one_lt_two hj'
  have e1 : i1.val = 2 ^ 32 - (2 ^ j.val + 1) := by
    have : i1.val = 2 ^ 32 - 1 - i.val := h1 ▸ BitVec.toNat_not
    rw [this, hi, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by simpa only [U32.size, U32.numBits, UScalarTy.numBits] using lt)]
    omega
  have hm : members i2.val = (members U.val).erase j.val := by
    ext u
    rw [Finset.mem_erase, mem_members, mem_members]
    refine ⟨fun ⟨c, d⟩ => ?_, fun ⟨d, c, d'⟩ => ⟨c, ?_⟩⟩ <;>
      have : i2.val.testBit u = (U.val.testBit u && !decide (u = j.val)) := by
        rw [h2, UScalar.val_and, Nat.testBit_and, e1, Nat.testBit_two_pow_sub_succ lt, Nat.testBit_two_pow]
        simp [c, eq_comm]
    · simp_all
    · simp_all
  rw [weight_eq isField_K _ _ hm]
  exact spec_bind (phiE_spec n e i2 j a h ha hn (by rw [h2, UScalar.val_and]; exact Nat.and_le_left.trans_lt hU) hj hj')
    fun p hp => inverseE_spec e p h hp
theorem lagrangeE_spec (n : ℕ) (e : small.Small) (U : U32) (j : Usize) (h : IsSmall e m) (hn : n < 2 ^ m)
    (hU : U.val < 2 ^ n) (hj : j.val < n) (hj' : j.val < 32) :
    small.Small.lagrange e U j ⦃ r => IsE m r (weight (pointE m) 0 U.val j.val) ⦄ :=
  lagrange_atE_spec n e U j 0#u8 h isE_zero hn hU hj hj'

end Refine.SeedEngine.Proof
