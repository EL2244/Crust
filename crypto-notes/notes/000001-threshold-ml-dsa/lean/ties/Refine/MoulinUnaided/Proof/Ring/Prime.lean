import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # src/ring/prime.rs: one prime -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset
open ring.prime
set_option maxRecDepth 4000
set_option exponentiation.threshold 400

/-- p holds the number m with the constants of Montgomery's reduction. -/
structure PrimeIs (p : Prime) (m : ℕ) : Prop where
  value : p.value.val = m
  four : m % 4 = 1
  range : 2 ^ 33 < m ∧ m < 2 ^ 50
  bits : p.bits.val = Nat.size m
  inverse : p.inverse.val * m % 2 ^ 64 = 1
  digits : ∀ i < 4, signed p.digits.val[i]! = Int.bmod (2 ^ (64 + 48 * i)) m
  square : signed p.square = Int.bmod (2 ^ 128) m
theorem mul_lt128 (a b : U64) : a.val * b.val < 2 ^ 128 :=
  calc a.val * b.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by have := lt64 a; omega) (by have := lt64 b; omega)
    _ < 2 ^ 128 := by norm_num
theorem cast64 {ty} {x : UScalar ty} (h : x.val < 2 ^ 64) : (UScalar.cast .U64 x).val = x.val :=
  (UScalar.cast_val_eq _ _).trans (Nat.mod_eq_of_lt h)
theorem narrow64 (x : I128) : (IScalar.cast .I64 x).val = Int.bmod x.val (2 ^ 64) := IScalar.cast_val_eq _ _
theorem mulmod_spec (a b p : U64) (h : 0 < p.val) : (do
    let i3 ← UScalar.cast .U128 a * UScalar.cast .U128 b
    let i5 ← i3 % UScalar.cast .U128 p
    ok (UScalar.cast .U64 i5)) ⦃ r => r.val = a.val * b.val % p.val ⦄ := by
  have c (u : U64) : (UScalar.cast .U128 u).val = u.val := by simp
  have := mul_lt128 a b
  step; step
  have : i5.val < 2 ^ 64 := by rw [i5_post, c]; exact (Nat.mod_lt _ h).trans (lt64 p)
  rw [cast64 this, i5_post, i3_post, c, c, c]
theorem power_spec (x e p : U64) (h : 1 < p.val) : power x e p ⦃ r => r.val = x.val ^ e.val % p.val ⦄ := by
  unfold power power_loop
  step
  refine loop.spec_decr_nat (fun s => s.2.1.val)
    (fun s => s.2.2.val < p.val ∧ s.2.2.val * s.1.val ^ s.2.1.val ≡ x.val ^ e.val [MOD p.val]) _ _ _ ?_
    ⟨h, by simp only [x1_post]; simpa using (Nat.mod_modEq _ _).pow _⟩
  rintro ⟨y, f, r⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold power_loop.body
  split
  · have f0 : 0 < f.val := by scalar_tac
    simp only [lift, bind_tc_ok]
    have odd : (f &&& 1#u64).val = f.val % 2 := Scalar.and_low (k := 1) rfl
    refine spec_bind (Pₘ := fun r1 : U64 => r1.val < p.val ∧ r1.val ≡ r.val * y.val ^ (f.val % 2) [MOD p.val]) ?_ fun r1 hr => ?_
    · split
      · have : f.val % 2 = 1 := by rw [← odd]; scalar_tac
        exact spec_mono (mulmod_spec r y p (by omega)) fun _ e =>
          ⟨e ▸ Nat.mod_lt _ (by omega), by rw [e, this, pow_one]; exact Nat.mod_modEq _ _⟩
      · have : f.val % 2 = 0 := by have : (f &&& 1#u64).val ≠ 1 := by scalar_tac
                                   omega
        simp [h1, this, Nat.ModEq.refl]
    have c (u : U64) : (UScalar.cast .U128 u).val = u.val := by simp
    have := mul_lt128 y y
    step; step; step
    have e5 : (UScalar.cast .U64 i5).val = y.val * y.val % p.val := by
      have : i5.val < 2 ^ 64 := by rw [i5_post, c]; exact (Nat.mod_lt _ (by omega)).trans (lt64 p)
      rw [cast64 this, i5_post, i3_post, c, c]
    rw [Nat.shiftRight_eq_div_pow, pow_one] at e1_post
    refine ⟨hr.1, ?_, by omega⟩
    rw [e5, e1_post]
    refine .trans (hr.2.mul ((Nat.mod_modEq _ _).pow _)) ?_
    rwa [mul_assoc, ← sq, ← pow_mul, ← pow_add, Nat.mod_add_div]
  · have : f.val = 0 := by scalar_tac
    rw [this, pow_zero, mul_one] at h2
    simp only [spec_ok]; rw [← h2, Nat.mod_eq_of_lt h1]
theorem product_spec (x : I64) (w : U64) : product x w ⦃ r => r.val = x.val * signed w ⦄ := by
  unfold product
  simp only [lift, bind_tc_ok, spec_ok, core.num.I128.wrapping_mul_val_eq]
  have c (u : I64) : (IScalar.cast .I128 u).val = u.val := by simp
  rw [c, c, UScalar.hcast_val_eq]
  have : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := by scalar_tac
  have hs := signed_def w; have := lt64 w
  have : -2 ^ 63 ≤ signed w ∧ signed w < 2 ^ 63 := by split at hs <;> omega
  show Int.bmod (x.val * signed w) _ = _
  apply Int.bmod_eq_of_le <;> push_cast <;> nlinarith
theorem negative_spec (x : U64) (v : U64) (four : v.val % 4 = 1) (h : x.val < 2 ^ 62 ∨ 3 * 2 ^ 62 ≤ x.val) :
    moulin_core.field.if_negative x v ⦃ r => r.val = if x.val < 2 ^ 62 then 0 else v.val ⦄ := by
  unfold moulin_core.field.if_negative
  step*
  have := lt64 x
  rw [Nat.shiftRight_eq_div_pow] at i_post
  rw [UScalar.val_and, i1_post, core.num.U64.wrapping_sub_val_eq]
  split
  · have : i.val = 0 := by omega
    simp [this]
  · have : i.val = 3 := by omega
    have e : (0 + (UScalar.size .U64 - 3)) % UScalar.size .U64 = 2 ^ 64 - 3 := by rw [Scalar.size_eq]; rfl
    simp only [this, UScalar.ofNatCore_val_eq, e]
    apply Nat.eq_of_testBit_eq; intro j
    have hv := lt64 v
    rw [Nat.testBit_and, show 2 ^ 64 - 3 = 2 ^ 64 - (2 + 1) from rfl, Nat.testBit_two_pow_sub_succ (by norm_num)]
    by_cases hj : j < 64
    · by_cases h1 : j = 1
      · subst h1; have : v.val.testBit 1 = false := by simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
        simp [this]
      · have : Nat.testBit 2 j = false := by rw [show 2 = 2 ^ 1 from rfl, Nat.testBit_two_pow_of_ne (Ne.symm h1)]
        simp [hj, this]
    · simp [Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : 64 ≤ j)))]
theorem least_power_spec (e v : U64) (h : 1 < v.val ∧ v.val < 2 ^ 62) (odd : v.val % 2 = 1) :
    least_power e v ⦃ r => signed r = Int.bmod (2 ^ e.val) v.val ⦄ := by
  unfold least_power
  refine spec_bind (power_spec _ _ _ h.1) fun x hx => ?_
  step
  have lt : x.val < v.val := hx ▸ Nat.mod_lt _ (by omega)
  have e : (2 : ℤ) ^ e.val % v.val = x.val := by rw [hx]; simp
  rw [Int.bmod_def, e]
  split <;> simp only [spec_ok, signed_def, core.num.U64.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits] <;>
    split <;> split <;> scalar_tac
theorem newton {v x : ℕ} {k : ℕ} (h : v * x ≡ 1 [MOD 2 ^ k]) :
    v * (x * ((2 + (2 ^ 64 - v * x % 2 ^ 64)) % 2 ^ 64) % 2 ^ 64) ≡ 1 [MOD 2 ^ min (2 * k) 64] := by
  have d : 2 ^ min (2 * k) 64 ∣ 2 ^ 64 := pow_dvd_pow _ (min_le_right _ _)
  rw [← Int.natCast_modEq_iff] at h ⊢
  obtain ⟨t, ht⟩ := h.symm.dvd
  have e : ((v * (x * ((2 + (2 ^ 64 - v * x % 2 ^ 64)) % 2 ^ 64) % 2 ^ 64) : ℕ) : ℤ) ≡ v * (x * (2 - v * x)) [ZMOD 2 ^ 64] := by
    have : ((2 ^ 64 - v * x % 2 ^ 64 : ℕ) : ℤ) = 2 ^ 64 - v * x % 2 ^ 64 := by
      rw [Nat.cast_sub (Nat.mod_lt _ (by norm_num)).le]; push_cast; rfl
    rw [Nat.cast_mul, Int.natCast_mod, Nat.cast_mul, Int.natCast_mod, Nat.cast_add, this]; push_cast
    refine .mul_left _ ((Int.mod_modEq _ _).trans (.mul_left _ ((Int.mod_modEq _ _).trans ?_)))
    show _ % _ = _ % _
    generalize (v : ℤ) * x = y; omega
  refine (e.of_dvd (by exact_mod_cast d)).trans ?_
  have : (v : ℤ) * (x * (2 - v * x)) = 1 - (2 ^ k * t) ^ 2 := by push_cast at ht; rw [← ht]; ring
  rw [this]; refine (Int.modEq_iff_dvd.2 ?_)
  have : ((1 : ℕ) : ℤ) - (1 - (2 ^ k * t) ^ 2) = 2 ^ (2 * k) * t ^ 2 := by push_cast; ring
  rw [this]; exact Dvd.dvd.mul_right (by exact_mod_cast pow_dvd_pow 2 (min_le_left _ _)) _
/-- Five steps of Newton's method give the inverse modulo 2^64. -/
theorem inverse_spec (v : U64) (odd : v.val % 2 = 1) :
    Prime.new_loop v v 0#i32 ⦃ r => r.val * v.val % 2 ^ 64 = 1 ⦄ := by
  unfold Prime.new_loop
  refine loop.spec_decr_nat (fun s : U64 × I32 => (5 - s.2.val).toNat)
    (fun s : U64 × I32 => ∃ n : ℕ, s.2.val = n ∧ n ≤ 5 ∧ v.val * s.1.val ≡ 1 [MOD 2 ^ min (3 * 2 ^ n) 64]) _ _ _ ?_ ⟨0, rfl, by omega, ?_⟩
  · rintro ⟨x, i⟩ ⟨n, h1, h2, h3⟩
    dsimp only at h1 h3 ⊢
    unfold Prime.new_loop.body
    split
    · have : n < 5 := by scalar_tac
      step*
      refine ⟨⟨n + 1, by omega, by omega, ?_⟩, by omega⟩
      have := newton h3
      simp only [*, core.num.U64.wrapping_mul_val_eq, core.num.U64.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits]
      refine this.of_dvd (pow_dvd_pow _ ?_); interval_cases n <;> simp
    · have : n = 5 := by scalar_tac
      subst this; simp only [spec_ok]; rw [mul_comm]; exact h3
  · show v.val * v.val % 8 = 1 % 8
    have : v.val % 8 = 1 ∨ v.val % 8 = 3 ∨ v.val % 8 = 5 ∨ v.val % 8 = 7 := by omega
    rw [Nat.mul_mod]; rcases this with h | h | h | h <;> rw [h]
theorem prime_new (v : U64) (four : v.val % 4 = 1) (range : 2 ^ 33 < v.val ∧ v.val < 2 ^ 50) :
    Prime.new v ⦃ p => PrimeIs p v.val ⦄ := by
  have l (e : U64) := least_power_spec e v (by omega) (by omega)
  have z := zeros v
  unfold Prime.new
  step; step; step; step
  refine spec_bind (inverse_spec v (by omega)) fun inv hi => spec_bind (l _) fun a ha => spec_bind (l _) fun b hb =>
    spec_bind (l _) fun c hc => spec_bind (l _) fun d hd => ?_
  step; step
  refine spec_bind (l _) fun s hs => (spec_ok _).2 ⟨rfl, four, range, by dsimp only; subst i6_post; omega, hi, fun i hi => ?_, hs⟩
  interval_cases i
  exacts [ha, hb, hc, hd]
theorem primes_spec : PRIMES ⦃ a => ∀ g < 4, PrimeIs a.val[g]! (prime g) ⦄ := by
  unfold PRIMES
  refine spec_bind (prime_new _ rfl (by decide)) fun a ha => spec_bind (prime_new _ rfl (by decide)) fun b hb =>
    spec_bind (prime_new _ rfl (by decide)) fun c hc => spec_bind (prime_new _ rfl (by decide)) fun d hd =>
    (spec_ok _).2 fun g hg => ?_
  interval_cases g
  exacts [ha, hb, hc, hd]
theorem p_val : moulin_core.field.P ⦃ r => r.val = Moulin.P ⦄ := by
  unfold moulin_core.field.P moulin_core.field.Q
  step*
theorem field_spec : FIELD ⦃ p => PrimeIs p Moulin.P ⦄ := by
  unfold FIELD
  exact spec_bind p_val fun v hv => hv ▸ prime_new v (by rw [hv]; decide) (by rw [hv]; decide)
theorem signed_hcast (w : U64) : (UScalar.hcast .I64 w).val = signed w := by rw [UScalar.hcast_val_eq]; rfl
theorem signed_range (w : U64) : -2 ^ 63 ≤ signed w ∧ signed w < 2 ^ 63 := by
  have hs := signed_def w; have := lt64 w; split at hs <;> omega
theorem signed_small {w : U64} (h : w.val < 2 ^ 63) : signed w = w.val := by rw [signed_def, if_pos h]
theorem bmod_modEq (x : ℤ) (m : ℕ) : Int.bmod x m ≡ x [ZMOD m] := Int.bmod_emod
theorem bmod_half (x : ℤ) {m : ℕ} (h : m % 2 = 1) : 2 * |Int.bmod x m| < m := by
  have : (0 : ℤ) < m := by omega
  have := Int.emod_nonneg x this.ne'; have := Int.emod_lt_of_pos x ‹_›
  rw [Int.bmod_def]; split <;> [rw [abs_of_nonneg (by omega)]; rw [abs_of_neg (by omega)]] <;> omega
/-- A residue r with r 2^64 = x 2^64 modulo an odd m. -/
theorem cancel {r m : ℕ} {x : ℤ} (odd : m % 2 = 1) (hr : r < m) (h : (r : ℤ) * 2 ^ 64 ≡ x * 2 ^ 64 [ZMOD m]) : (r : ℤ) = x % m := by
  have c : Int.gcd m (2 ^ 64) = 1 := by
    have : Nat.Coprime m (2 ^ 64) := Nat.Coprime.pow_right _ ((Nat.coprime_two_right).2 (Nat.odd_iff.2 odd))
    exact_mod_cast this
  have := Int.ModEq.cancel_right_div_gcd (by omega) h
  rw [c] at this; simp only [Nat.cast_one, EuclideanDomain.div_one] at this
  rw [← this, Int.emod_eq_of_lt (by omega) (by omega)]
variable {p : Prime} {m : ℕ} (h : PrimeIs p m)
include h
theorem raise_spec (x : I64) (hx : -(m : ℤ) ≤ x.val ∧ x.val < m) : Prime.raise p x ⦃ r => (r.val : ℤ) = x.val % m ⦄ := by
  have := h.range; have c := hcast64 x
  unfold Prime.raise
  simp only [lift, bind_tc_ok]
  generalize IScalar.hcast .U64 x = w at *
  refine spec_bind (negative_spec w _ (h.value ▸ h.four) (by omega)) fun n hn => (spec_ok _).2 ?_
  rw [core.num.U64.wrapping_add_val_eq, hn, h.value]; simp only [UScalar.size, UScalarTy.numBits]
  split
  · rw [Int.emod_eq_of_lt (by omega) hx.2]; omega
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (a := x.val + m) (by omega) (by omega)]; omega
theorem prime_add (a b : U64) (ha : a.val < m) (hb : b.val < m) :
    Prime.add p a b ⦃ r => (r.val : ℤ) = (a.val + b.val) % m ⦄ := by
  have := h.range
  unfold Prime.add
  simp only [lift, bind_tc_ok]
  have e : (UScalar.hcast .I64 (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a b) p.value)).val = a.val + b.val - m := by
    rw [signed_hcast, signed_def]
    simp only [core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits, h.value]
    split <;> omega
  exact spec_mono (raise_spec h _ (by omega)) fun r hr => by rw [hr, e, Int.sub_emod_right]
theorem prime_sub (a b : U64) (ha : a.val < m) (hb : b.val < m) :
    Prime.sub p a b ⦃ r => (r.val : ℤ) = (a.val - b.val) % m ⦄ := by
  have := h.range
  unfold Prime.sub
  simp only [lift, bind_tc_ok]
  have e : (UScalar.hcast .I64 (core.num.U64.wrapping_sub a b)).val = a.val - b.val := by
    rw [signed_hcast, signed_def]
    simp only [core.num.U64.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits]
    split <;> omega
  exact spec_mono (raise_spec h _ (by omega)) fun r hr => by rw [hr, e]
theorem shrink_spec (x : I128) (hx : |x.val| < 2 ^ 63 * m) :
    Prime.shrink p x ⦃ r => r.val < m ∧ (r.val : ℤ) * 2 ^ 64 ≡ x.val [ZMOD m] ⦄ := by
  have := h.range; have c := hcast64 x; have inv := h.inverse
  unfold Prime.shrink
  simp only [lift, bind_tc_ok]
  refine spec_bind (product_spec _ _) fun mul hm => ?_
  rw [signed_hcast, signed_small (w := p.value) (by rw [h.value]; omega), h.value] at hm
  have tr := signed_range (core.num.U64.wrapping_mul (IScalar.hcast .U64 x) p.inverse)
  have tm : signed (core.num.U64.wrapping_mul (IScalar.hcast .U64 x) p.inverse) * m ≡ x.val [ZMOD 2 ^ 64] := by
    have e1 : signed (core.num.U64.wrapping_mul (IScalar.hcast .U64 x) p.inverse) ≡ x.val * p.inverse.val [ZMOD 2 ^ 64] := by
      unfold signed; rw [core.num.U64.wrapping_mul_val_eq]; simp only [UScalar.size, UScalarTy.numBits]
      refine (bmod_modEq _ _).trans ?_
      push_cast [c]; exact (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).mul_right _)
    have e2 : (p.inverse.val : ℤ) * m ≡ 1 [ZMOD 2 ^ 64] := by
      show _ % _ = _ % _; exact_mod_cast inv
    have := e2.mul_left x.val
    rw [mul_one, ← mul_assoc] at this; exact (e1.mul_right m).trans this
  generalize signed _ = t at *
  have tb : -(2 ^ 63 * m) ≤ t * m ∧ t * m < 2 ^ 63 * m := by constructor <;> nlinarith
  rw [abs_lt] at hx
  step
  have e3 : (core.num.I128.wrapping_sub x mul).val = x.val - t * m := by
    rw [core.num.I128.wrapping_sub_val_eq, hm]; apply Int.bmod_eq_of_le <;> omega
  rw [e3, Scalar.shr_eq] at i4_post
  have e5 : (IScalar.cast .I64 i4).val = i4.val := by
    rw [narrow64]; apply Int.bmod_eq_of_le <;> omega
  refine spec_mono (raise_spec h _ (by omega)) fun r hr => ⟨?_, ?_⟩
  · have := Int.emod_lt_of_pos i4.val (show (0 : ℤ) < m by omega); rw [e5] at hr; omega
  · rw [hr, e5]
    have : i4.val * 2 ^ 64 = x.val - t * m := by unfold Int.ModEq at tm; generalize t * m = u at *; omega
    exact ((Int.mod_modEq _ _).mul_right _).trans (this ▸ (Int.modEq_iff_dvd.2 ⟨t, by ring⟩))
theorem PrimeIs.odd : m % 2 = 1 := by have := h.four; omega
theorem grow_spec (x : U64) : Prime.grow p x ⦃ r => (r.val : ℤ) = signed x * 2 ^ 64 % m ⦄ := by
  unfold Prime.grow
  simp only [lift, bind_tc_ok]
  refine spec_bind (product_spec _ _) fun y hy => ?_
  rw [signed_hcast, h.square] at hy
  have := bmod_half (2 ^ 128) h.odd; have := signed_range x
  have b : |signed x| ≤ 2 ^ 63 := abs_le.2 ⟨by omega, by omega⟩
  refine spec_mono (shrink_spec h y (by rw [hy, abs_mul]; nlinarith [abs_nonneg (Int.bmod (2 ^ 128) m)])) fun r hr =>
    cancel h.odd hr.1 (hr.2.trans ?_)
  rw [hy, mul_assoc]; exact (bmod_modEq _ _).mul_left _
theorem prime_mul (a b : U64) : Prime.mul p a b ⦃ r => (r.val : ℤ) = signed a * signed b % m ⦄ := by
  have := h.range
  unfold Prime.mul
  simp only [lift, bind_tc_ok]
  refine spec_bind (grow_spec h b) fun g hg => spec_bind (product_spec _ _) fun y hy => ?_
  have lt : (g.val : ℤ) < m := hg ▸ Int.emod_lt_of_pos _ (by omega)
  rw [signed_hcast, signed_small (w := g) (by omega)] at hy
  have := signed_range a
  refine spec_mono (shrink_spec h y (by rw [hy, abs_lt]; constructor <;> nlinarith)) fun r hr => cancel h.odd hr.1 (hr.2.trans ?_)
  rw [hy, hg, mul_assoc]; exact (Int.mod_modEq _ _).mul_left _
theorem prime_of (x : I64) : Prime.of p x ⦃ r => (r.val : ℤ) = x.val % m ⦄ := by
  unfold Prime.of
  step
  refine spec_bind (product_spec _ _) fun y hy => ?_
  have d := h.digits 0 (by omega)
  rw [getElem!_pos _ _ (by simp), ← i_post] at d
  rw [d] at hy
  have := bmod_half (2 ^ (64 + 48 * 0)) h.odd
  have b : |x.val| ≤ 2 ^ 63 := abs_le.2 ⟨by scalar_tac, by scalar_tac⟩
  refine spec_mono (shrink_spec h y (by rw [hy, abs_mul]; nlinarith [abs_nonneg (Int.bmod (2 ^ (64 + 48 * 0)) m)])) fun r hr =>
    cancel h.odd hr.1 (hr.2.trans ?_)
  rw [hy]; exact (bmod_modEq _ _).mul_left _
theorem PrimeIs.digit (i : ℕ) (hi : i < 4) : 2 * |signed p.digits.val[i]!| < m ∧
    signed p.digits.val[i]! ≡ 2 ^ (48 * i) * 2 ^ 64 [ZMOD m] := by
  rw [h.digits i hi, ← pow_add, add_comm (48 * i)]; exact ⟨bmod_half _ h.odd, bmod_modEq _ _⟩
theorem of_wide_spec (x : I128) (hx : |x.val| < 2 ^ 126) : Prime.of_wide p x ⦃ r => (r.val : ℤ) = x.val % m ⦄ := by
  have := h.range
  unfold Prime.of_wide
  step; step; step; step; step
  refine spec_bind (product_spec _ _) fun y hy => ?_
  step
  refine spec_bind (product_spec _ _) fun z hz => ?_
  step
  rw [abs_lt] at hx
  have e0 : i.val = 2 ^ 63 := by rw [i_post, I128.size_eq]; rfl
  have e1 : i1.val = x.val + 2 ^ 63 := by
    rw [i1_post, core.num.I128.wrapping_add_val_eq, e0]; apply Int.bmod_eq_of_le <;> omega
  rw [e1, Scalar.shr_eq] at i2_post
  have eh : high.val = i2.val := by
    rw [high_post, narrow64]; clear * - hx i2_post
    apply Int.bmod_eq_of_le <;> omega
  have el : x.val = high.val * 2 ^ 64 + low.val ∧ |low.val| ≤ 2 ^ 63 ∧ |high.val| ≤ 2 ^ 62 + 1 := by
    rw [low_post, narrow64, eh, abs_le, abs_le]; clear * - hx i2_post
    simp only [Int.bmod_def]; split <;> omega
  have d := h.digit 0 (by omega)
  rw [getElem!_pos _ _ (by simp), ← i4_post] at d
  have s := bmod_half (2 ^ 128) h.odd; have s' := bmod_modEq (2 ^ 128) m
  rw [← h.square] at s s'
  have b : |y.val + z.val| < 2 ^ 63 * m := by
    refine (abs_add_le _ _).trans_lt ?_
    rw [hy, hz, abs_mul, abs_mul]; clear * - el d s
    nlinarith [abs_nonneg (signed p.square), abs_nonneg (signed i4), abs_nonneg high.val, abs_nonneg low.val]
  have e6 : i6.val = y.val + z.val := by
    rw [i6_post, core.num.I128.wrapping_add_val_eq]; rw [abs_lt] at b; clear * - b this; apply Int.bmod_eq_of_le <;> omega
  refine spec_mono (shrink_spec h _ (e6 ▸ b)) fun r hr => cancel h.odd hr.1 (hr.2.trans ?_)
  rw [e6, hy, hz]; nth_rw 1 [el.1]
  have := (s'.mul_left high.val).add (d.2.mul_left low.val)
  convert this using 1; ring
omit h in
theorem low48 (u v : I64) (hv : v.val = 2 ^ 48 - 1) : (u &&& v).val = u.val % 2 ^ 48 := by
  have e : v.bv = 0xffffffffffff#64 := BitVec.eq_of_toInt_eq (by show v.val = _; rw [hv]; rfl)
  have n : (u.bv &&& v.bv).toNat = u.bv.toNat % 2 ^ 48 := by
    rw [BitVec.toNat_and, e]; exact Nat.and_two_pow_sub_one_eq_mod _ 48
  show (u.bv &&& v.bv).toInt = u.bv.toInt % _
  have := u.bv.isLt
  simp only [BitVec.toInt_eq_toNat_cond, n] at *
  split <;> split <;> omega
theorem of_big_spec (x : ring.int192.I192) : Prime.of_big p x ⦃ r => (r.val : ℤ) = big x % m ⦄ := by
  have := h.range; have rx := big_range x
  unfold Prime.of_big
  refine spec_bind (shr_spec _ _ (by decide)) fun t ht => spec_bind (low_i64_spec _) fun u hu => ?_
  step
  refine spec_bind (product_spec _ _) fun s hs => ?_
  have eu : u.val = big x / 2 ^ 144 := by
    rw [hu, ht]; clear * - rx; apply Int.bmod_eq_of_le <;> simp only [UScalar.ofNatCore_val_eq] <;> omega
  have d3 := h.digit 3 (by omega)
  rw [getElem!_pos _ _ (by simp), ← i2_post] at d3
  refine spec_bind (Pₘ := fun r : I128 => |r.val| ≤ (3 + 1) * 2 ^ 47 * m ∧
      r.val ≡ (big x / 2 ^ 144 * 2 ^ 144 + big x % 2 ^ (48 * 3)) * 2 ^ 64 [ZMOD m]) ?_ fun r hr => ?_
  · unfold Prime.of_big_loop
    refine range_loop _ 3 (fun n (r : I128) => |r.val| ≤ (n + 1) * 2 ^ 47 * m ∧
      r.val ≡ (big x / 2 ^ 144 * 2 ^ 144 + big x % 2 ^ (48 * n)) * 2 ^ 64 [ZMOD m]) _ _ _ rfl (by decide) ⟨?_, ?_⟩ ?_ ?_
    · have : |u.val| ≤ 2 ^ 47 := by rw [eu, abs_le]; clear * - rx; omega
      rw [hs, abs_mul]; clear * - this d3; simp only [UScalar.ofNatCore_val_eq]
      nlinarith [abs_nonneg (signed i2), abs_nonneg u.val]
    · rw [hs, eu]; simp only [UScalar.ofNatCore_val_eq, mul_zero, pow_zero, Int.emod_one, add_zero, mul_assoc]
      exact d3.2.mul_left _
    · rintro i it it' r hi e ⟨b, c⟩
      unfold Prime.of_big_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨i1, i1_post⟩; step
      have e2 : i2.val = 48 * i.val := by
        rw [i2_post, i1_post, UScalar.cast_val_eq, Nat.mod_eq_of_lt (hi.trans (by decide))]
      refine spec_bind (shr_spec _ _ (by omega)) fun t ht => spec_bind (low_i64_spec _) fun u hu => ?_
      step; step; step; step
      refine spec_bind (product_spec _ _) fun y hy => ?_
      step
      have e7 : i7.val = big x / 2 ^ (48 * i.val) % 2 ^ 48 := by
        rw [i7_post, low48 _ _ (by rw [i6_post, i5_post, I64.size_eq]; rfl), hu, ht, e2]
        exact (bmod_modEq _ _).of_dvd (by norm_num)
      have d := h.digit i (by omega)
      rw [getElem!_pos _ _ (by simp; omega), ← i8_post] at d
      have by7 : |y.val| ≤ 2 ^ 47 * m := by
        have : |i7.val| ≤ 2 ^ 48 := by rw [e7, abs_le]; clear * -; omega
        rw [hy, abs_mul]; clear * - this d; nlinarith [abs_nonneg (signed i8), abs_nonneg i7.val]
      have sum : |r.val + y.val| ≤ (↑(i.val + 1) + 1) * 2 ^ 47 * m := (abs_add_le _ _).trans (by push_cast; linarith)
      have e1 : sum1.val = r.val + y.val := by
        have : |r.val + y.val| < 2 ^ 127 := sum.trans_lt (by push_cast; clear * - hi this; nlinarith)
        rw [sum1_post, core.num.I128.wrapping_add_val_eq]; rw [abs_lt] at this; clear * - this
        apply Int.bmod_eq_of_le <;> omega
      refine ⟨_, rfl, e1 ▸ sum, ?_⟩
      have split : big x % 2 ^ (48 * (i.val + 1)) = big x % 2 ^ (48 * i.val) + i7.val * 2 ^ (48 * i.val) := by
        rw [e7]; have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        clear * - this; rcases this with h | h | h <;> rw [h] <;> omega
      rw [e1, split, hy]
      convert c.add (d.2.mul_left i7.val) using 1; ring
    · rintro it r e hI
      unfold Prime.of_big_loop.body
      simp only [e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, hI⟩
  refine spec_mono (shrink_spec h _ (hr.1.trans_lt (by clear * - this; nlinarith))) fun r' hr' =>
    cancel h.odd hr'.1 (hr'.2.trans ?_)
  convert hr.2 using 2; clear * -; omega
theorem prime_centre (x : U64) (hx : x.val < m) : Prime.centre p x ⦃ r => r.val = Int.bmod x.val m ⦄ := by
  have := h.range; have := h.odd
  unfold Prime.centre
  step
  simp only [lift, bind_tc_ok]
  rw [h.value] at i_post
  have e : (core.num.U64.wrapping_sub i x).val = if x.val ≤ m / 2 then m / 2 - x.val else 2 ^ 64 + m / 2 - x.val := by
    simp only [core.num.U64.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits]; split <;> omega
  refine spec_bind (negative_spec _ _ (h.value ▸ h.four) (by rw [e]; split <;> omega)) fun n hn => (spec_ok _).2 ?_
  rw [signed_hcast, signed_def, Int.bmod_def, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [e, h.value] at hn
  simp only [core.num.U64.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits]
  split at hn <;> split at hn <;> split <;> split <;> omega
end Refine.MoulinUnaided.Ring
