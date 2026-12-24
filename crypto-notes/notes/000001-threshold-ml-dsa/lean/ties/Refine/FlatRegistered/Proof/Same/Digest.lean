-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Digits
import Refine.FlatRegistered.Proof.Same.Abs
import Rust.Std.SpecBits
/-! # The sums on the digest and the weights of the segments -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Rust Finset Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Flat (eqR cat)
open Aggregate.Reader (wordsOf)
open Aggregate.Registered (cutOf)
variable {pin : pins.Pin} {rounded : Bool} {a b : fp.Fp} {x y : Fp} {n : ℕ}

theorem in_place_spec (ha : IsG a x) (ci h : Usize) (hc : ci.val ≤ 2 ^ 20) (hh : h.val ≤ 1) :
    primes.in_place a ci h ⦃ r => IsG r (B.x ^ (2 * ci.val + h.val) * x) ⦄ := by
  unfold primes.in_place primes.in_place_loop
  have := usize_big
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine index_loop _ (fun t s => IsG s (B.x ^ t * x)) _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · intro t it it' s _ e h
    simp only [primes.in_place_loop.body, e, bind_tc_ok]
    step with times_x_spec h as ⟨f, hf⟩
    exact ⟨_, rfl, by rw [pow_succ' B.x, mul_assoc]; exact hf⟩
  · intro it it' s e h
    simp only [primes.in_place_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [hj, hi] at h⟩
theorem power_sum_prod {p : ℕ → Fp} (v : Slice fp.Fp) (hv : Pt IsG v.val n p) (ha : IsG a x) :
    weights.power_sum v a ⦃ r => IsG r (∏ k ∈ range n, (1 - p k + p k * x ^ 2 ^ k)) ⦄ := by
  unfold weights.power_sum weights.power_sum_loop
  have hl : v.len.val = n := by simpa using hv.1
  step with fp_ONE_spec as ⟨f, hf⟩
  refine index_loop _ (fun j (s : fp.Fp × fp.Fp) => IsG s.1 (∏ k ∈ range j, (1 - p k + p k * x ^ 2 ^ k)) ∧ IsG s.2 (x ^ 2 ^ j))
    _ _ _ _ (by simp) ⟨hf, by simpa using ha⟩ ?_ ?_
  · rintro j it it' ⟨u, w⟩ hj e ⟨h1, h2⟩
    have := hv.1
    simp only [weights.power_sum_loop.body, e, bind_tc_ok]
    step as ⟨g, hs⟩
    have hg : IsG g (p j.val) := hs ▸ hv.get (by omega)
    step with fp_ONE_spec as ⟨f1, hf1⟩
    step with fp_sub_spec hf1 hg as ⟨f2, hf2⟩
    step as ⟨g', hs'⟩
    have hg' : IsG g' (p j.val) := hs' ▸ hv.get (by omega)
    step with fp_mul_spec hg' h2 as ⟨f4, hf4⟩
    step with fp_add_spec hf2 hf4 as ⟨f5, hf5⟩
    step with fp_mul_spec h1 hf5 as ⟨f6, hf6⟩
    step with fp_mul_spec h2 h2 as ⟨f7, hf7⟩
    exact ⟨_, rfl, by rw [prod_range_succ]; exact hf6, by rw [pow_succ 2 j.val, pow_mul x, pow_two]; exact hf7⟩
  · rintro it it' ⟨u, w⟩ e ⟨h1, -⟩
    simp only [weights.power_sum_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hl ▸ h1⟩
theorem power_sum_spec {p : ℕ → Fp} (v : Slice fp.Fp) (hv : Pt IsG v.val n p) (ha : IsG a x) :
    weights.power_sum v a ⦃ r => IsG r (∑ u ∈ range (2 ^ n), eqR n p u * x ^ u) ⦄ := power_prod n p x ▸ power_sum_prod v hv ha
/-- The number that the bytes give. -/
abbrev numberOf (ct : Slice U8) : ℕ := Nat.ofDigits 256 ((Refine.Aggregate.bytes ct.val).map Fin.val)
theorem numberOf_byte (ct : Slice U8) (i : ℕ) : numberOf ct / 256 ^ i % 256 = (ct.val.getD i 0#u8).val := by
  rw [digit_ofDigits _ (by simp)]
  simp only [Refine.Aggregate.bytes, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ct.val[i]? <;> rfl
theorem six_bytes_spec (ct : Slice U8) (i : Usize) (hi : i.val ≤ 2 ^ 30) :
    weights.plain.six_bytes ct i ⦃ r => r.val = numberOf ct / 256 ^ i.val % 256 ^ 6 ⦄ := by
  unfold weights.plain.six_bytes weights.plain.six_bytes_loop
  refine index_loop _ (fun j (w : U64) => w.val = numberOf ct / 256 ^ i.val % 256 ^ j) _ _ _ _ (by decide)
    (by simp [Nat.mod_one]) ?_ ?_
  · intro j it it' w hj e h
    have hj : j.val < 6 := hj
    have := usize_big
    have hb := numberOf_byte ct (i.val + j.val)
    simp only [weights.plain.six_bytes_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    split
    · have hl : i1.val < ct.val.length := by scalar_tac
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7, _⟩
      step as ⟨w', hw⟩
      refine ⟨_, rfl, ?_⟩
      have e4 : i4.val = numberOf ct / 256 ^ (i.val + j.val) % 256 := by
        rw [hb, h4, List.getD_eq_getElem?_getD, ← h3, List.getElem?_eq_getElem (by omega)]; rfl
      have e5 : i5.val = i4.val := by scalar_tac
      have b4 : i4.val < 256 := by scalar_tac
      have b6 : 2 ^ i6.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
      have e7 : i7.val = i4.val * 2 ^ i6.val := by
        rw [h7, e5, Nat.shiftLeft_eq, size64, Nat.mod_eq_of_lt (by nlinarith)]
      have bw : w.val < 2 ^ i6.val := by
        rw [h, h6, pow_mul]; exact Nat.mod_lt _ (by positivity)
      have := Scalar.or_high bw e7
      rw [mod_succ_byte, ← h, ← e4, ← h6, ← this]
      exact hw
    · have hl : ct.val.length ≤ i1.val := by scalar_tac
      refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [mod_succ_byte, hb, List.getD_eq_default _ _ (by omega), h]; simp
  · intro it it' w e h
    simp only [weights.plain.six_bytes_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
theorem field_spec (ct : Slice U8) (i k : Usize) (hi : i.val ≤ 2 ^ 30) (hk : k.val ≤ 41) : weights.plain.field ct i k ⦃ r =>
    r.val = numberOf ct / 2 ^ i.val % 2 ^ k.val * 2 ^ (41 - k.val) % Aggregate.Flat.p ⦄ := by
  unfold weights.plain.field
  have := BITS_val
  step as ⟨i0, h0⟩
  step with six_bytes_spec ct i0 (by omega) as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3, _⟩
  step as ⟨i4, h4, _⟩
  have bk : 2 ^ k.val ≤ 2 ^ 41 := Nat.pow_le_pow_right (by omega) hk
  have pk : 0 < 2 ^ k.val := by positivity
  have e4 : i4.val = 2 ^ k.val := by rw [h4, Nat.one_shiftLeft, size64, Nat.mod_eq_of_lt (by omega)]
  step as ⟨i5, h5⟩
  step as ⟨v, hv⟩
  have ev : v.val = numberOf ct / 2 ^ i.val % 2 ^ k.val := by
    have : (i3 &&& i5).val = i3.val % 2 ^ k.val := Scalar.and_low (by omega)
    rw [← field_bits _ _ _ hk, ← h0, ← h1, ← h2, ← Nat.shiftRight_eq_div_pow, ← h3, ← this]
    exact hv
  step as ⟨i6, h6⟩
  have e6 : i6.val = 41 := by scalar_tac
  step as ⟨i7, h7⟩
  step as ⟨i8, h8, _⟩
  have bv : v.val * 2 ^ (41 - k.val) < 2 ^ 41 := by
    have : v.val < 2 ^ k.val := by rw [ev]; exact Nat.mod_lt _ pk
    calc _ < 2 ^ k.val * 2 ^ (41 - k.val) := Nat.mul_lt_mul_of_pos_right this (by positivity)
      _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hk]
  step with P_spec as ⟨q, hq⟩
  have hq0 : q.val ≠ 0 := by rw [hq, p_val]; omega
  refine WP.spec_mono (U64.rem_spec i8 hq0) fun r hr => ?_
  rw [hr, hq, h8, Nat.shiftLeft_eq, h7, e6, size64, Nat.mod_eq_of_lt (a := v.val * _) (by omega), ev]
/-- Coefficient v of both halves of ciphertext i, for fields of k₀ and k₁ bits. -/
def pairAt (N k₀ k₁ i v : ℕ) : Fp := ((N / 2 ^ ((k₀ + k₁) * (v + 4096 * i)) % 2 ^ k₀ * 2 ^ (41 - k₀) : ℕ) : Fp) +
  B.x * ((N / 2 ^ ((k₀ + k₁) * (v + 4096 * i) + k₀) % 2 ^ k₁ * 2 ^ (41 - k₁) : ℕ) : Fp)
theorem fields_at_spec (ct : Slice U8) (kept : Array Usize 2#usize) (i : Usize) (hi : i.val ≤ 1) (ha : IsG a x)
    {k₀ k₁ : Usize} (hk : kept.val = [k₀, k₁]) (h0 : k₀.val ≤ 41) (h1 : k₁.val ≤ 41) : weights.plain.fields_at ct kept i a ⦃ r =>
      IsG r (∑ v ∈ range 4096, x ^ v * pairAt (numberOf ct) k₀.val k₁.val i v) ⦄ := by
  unfold weights.plain.fields_at weights.plain.fields_at_loop
  have eD : matrix.DEGREE.val = 4096 := by simp [matrix.DEGREE]
  have i0 : kept.index_usize 0#usize = ok k₀ := by rw [index_eq kept 0#usize (by decide), hk]; rfl
  have i1 : kept.index_usize 1#usize = ok k₁ := by rw [index_eq kept 1#usize (by decide), hk]; rfl
  refine index_loop _ (fun j s => IsG s (horner 4096 (pairAt (numberOf ct) k₀.val k₁.val i) x j)) _ _ _ _ (by simp)
    IsG.zero ?_ ?_
  · intro j it it' s hj e h
    rw [eD] at hj
    have := usize_big
    simp only [weights.plain.fields_at_loop.body, e, i0, i1, bind_tc_ok]
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step as ⟨a4, e4⟩
    step as ⟨a7, e7⟩
    have e4' : a4.val = 4096 - 1 - j.val + 4096 * i.val := by rw [eD] at e1 e2; omega
    have hb : a4.val * a7.val ≤ 8192 * 82 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨p, ep⟩
    step with field_spec ct p k₀ (by omega) h0 as ⟨u, hu⟩
    step as ⟨q, eq⟩
    step with field_spec ct q k₁ (by omega) h1 as ⟨v, hv⟩
    step with fp_mul_spec h ha as ⟨f, hf⟩
    step with fp_base_spec u (hu ▸ Nat.mod_lt _ (by decide)) as ⟨f1, hf1⟩
    step with fp_add_spec hf hf1 as ⟨f2, hf2⟩
    step with fp_base_spec v (hv ▸ Nat.mod_lt _ (by decide)) as ⟨f3, hf3⟩
    step with times_x_spec hf3 as ⟨f4, hf4⟩
    step with fp_add_spec hf2 hf4 as ⟨f5, hf5⟩
    refine ⟨_, rfl, ?_⟩
    rw [horner_succ hj, pairAt, ← add_assoc]
    rwa [hu, hv, fp_cast_mod, fp_cast_mod, eq, ep, e7, e4', mul_comm (_ + 4096 * _)] at hf5
  · intro it it' s e h
    simp only [weights.plain.fields_at_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa only [eD, horner, Nat.sub_self, zero_add] using h
theorem ct_claim_spec (hd : DigestIs pin true rounded) (ct : Slice U8) (ha : IsG a x) :
    primes.ct_claim pin ct a ⦃ r => IsG r (shownSum B pin.n.val rounded (wordsOf (Refine.Aggregate.bytes ct.val)) x) ⦄ := by
  unfold primes.ct_claim primes.ct_claim_loop
  step with kept_bits_spec hd as ⟨kb, h0, h1⟩
  simp (disch := decide) only [index_eq, bind_tc_ok]
  step as ⟨k₀, e0⟩
  step as ⟨k₁, e1⟩
  have v0 : k₀.val = 41 - Aggregate.Registered.dropped pin.n.val rounded 0 := by
    rw [if_pos trivial] at h0; rw [← h0]; scalar_tac
  have v1 : k₁.val = 41 - Aggregate.Registered.dropped pin.n.val rounded 1 := by
    rw [if_pos trivial] at h1; rw [← h1]; scalar_tac
  step with digits_spec pin as ⟨d, hc⟩
  step with ciphertexts_spec hc as ⟨cnt, hn⟩
  have h2 : 2 ^ (cutOf pin.n.val).lc ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (cut_facts _).1
  refine index_loop _ (fun j s => IsG s (∑ i ∈ range j, B.x ^ (2 * i) * ∑ v ∈ range 4096,
    x ^ v * pairAt (numberOf ct) k₀.val k₁.val i v)) _ _ _ _ (by simp) IsG.zero ?_ ?_
  · intro j it it' s hj e h
    simp only [primes.ct_claim_loop.body, e, bind_tc_ok]
    step with fields_at_spec ct (Array.make 2#usize [k₀, k₁] rfl) j (by omega) ha (k₀ := k₀) (k₁ := k₁) (Array.make_val ..)
      (by omega) (by omega) as ⟨f, hf⟩
    step with in_place_spec hf j 0#usize (by omega) (by decide) as ⟨f1, hf1⟩
    step with fp_add_spec h hf1 as ⟨f2, hf2⟩
    exact ⟨_, rfl, by rw [sum_range_succ]; exact hf2⟩
  · intro it it' s e h
    simp only [primes.ct_claim_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hn, v0, v1] at h
    simpa only [shownSum, Aggregate.Registered.shownOf, map_natCast, ofDigits_words _ _ le_rfl, pairAt, Fin.val_zero,
      Fin.val_one, mul_zero, add_zero, mul_one] using h
theorem ring_index_spec {db : ℕ} {p q : ℕ → Fp} (u v : Slice fp.Fp) (hu : Pt IsG u.val db p) (hv : Pt IsG v.val 8 q)
    (h : 4 ≤ db) : primes.ring_index u v ⦃ r => Pt IsG r.val 12 (cat 4 p q) ⦄ := by
  unfold primes.ring_index
  have e4 := DIGIT_BITS_val
  have := hu.1
  have := hv.1
  have := usize_big
  step as ⟨s, hs⟩
  have h4 : Pt IsG s.val 4 p := by simpa [hs, e4, List.slice] using hu.take h
  have := h4.1
  refine WP.spec_mono (joined_spec _ fp_copy s v (by scalar_tac)) fun r hr => ?_
  rw [hr]; exact h4.append hv
theorem digest_total_spec {p : ℕ → Fq} (v : Slice fq.F) (hv : Pt IsF v.val n p) :
    primes.total v ⦃ r => IsF r (∑ i ∈ range n, p i) ⦄ := by
  unfold primes.total primes.total_loop
  have hl : v.len.val = n := by simpa using hv.1
  refine index_loop _ (fun j s => IsF s (∑ i ∈ range j, p i)) _ _ _ _ (by simp) IsF.zero ?_ ?_
  · intro j it it' s hj e h
    have := hv.1
    simp only [primes.total_loop.body, e, bind_tc_ok]
    step as ⟨g, hs⟩
    step with fq_add_spec h (hs ▸ hv.get (by omega) : IsF g (p j.val)) as ⟨f, hf⟩
    exact ⟨_, rfl, by rw [sum_range_succ]; exact hf⟩
  · intro it it' s e h
    simp only [primes.total_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hl ▸ h⟩
theorem push_rows_spec {v : ℕ → Fq} {w : fq.F} {z : Fq} (u : alloc.vec.Vec fq.F) (hu : Pt IsF u.val n v) (hn : n ≤ 6)
    (hw : IsF w z) : primes.push_rows u w ⦃ r => Pt IsF r.val (n + 6) fun m => if m < n then v m else z * A.x ^ (m - n) ⦄ := by
  unfold primes.push_rows primes.push_rows_loop
  have eK : mldsa.K.val = 6 := by simp [mldsa.K]
  have hd := dq_range
  refine index_loop _ (fun j (u : alloc.vec.Vec fq.F) => Pt IsF u.val (n + j) fun m => if m < n then v m else z * A.x ^ (m - n))
    _ _ _ _ (by simp) (hu.congr fun i hi => (if_pos hi).symm) ?_ ?_
  · intro j it it' u hj e h
    have := h.1
    have := usize_big
    simp only [primes.push_rows_loop.body, e, bind_tc_ok]
    step with times_power_of_x_spec hw j (by omega) as ⟨f, hf⟩
    step as ⟨u', hu'⟩
    refine ⟨_, rfl, hu' ▸ (h.push hf).congr fun i hi => ?_⟩
    by_cases c : i = n + j.val
    · subst c; simp
    · rw [Function.update_of_ne c]
  · intro it it' u e h
    simp only [primes.push_rows_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [eK] at h⟩
theorem first_values {v : ℕ → Fq} (values : Array fq.F 7#usize) (h : Pt IsF values.val 7 v) (k : Usize) (hk : k.val ≤ 6)
    {w : fq.F} {z : Fq} (hw : IsF w z) : (do
      let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice fq.F)) values
        { «end» := k }
      let u ← alloc.slice.Slice.to_vec fq.F.Insts.CoreCloneClone s
      primes.push_rows u w) ⦃ r => Pt IsF r.val (k.val + 6) fun m => if m < k.val then v m else z * A.x ^ (m - k.val) ⦄ := by
  step as ⟨s, hs⟩
  obtain ⟨⟨s'⟩, e, rfl⟩ := WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec fq.F.Insts.CoreCloneClone s fun _ _ => rfl)
  rw [e, bind_tc_ok]
  refine push_rows_spec _ ?_ hk hw
  have := h.take (a := k.val) (by omega)
  simpa [hs, List.slice] using this
theorem ring_weights_whole {v : ℕ → Fq} (values : Array fq.F 7#usize) (h : Pt IsF values.val 7 v) :
    primes.ring_weights .Whole values ⦃ r => Pt IsF r.val 12 fun m =>
      if m < 6 then v m else v 6 * algebraMap (ZMod 8380417) Fq 32⁻¹ * A.x ^ (m - 6) ⦄ := by
  unfold primes.ring_weights
  have eL : mldsa.L.val = 5 := by simp [mldsa.L]
  have := Q_val
  have inv : primes.INVERSE_32 ⦃ r => r.val = 8118529 ⦄ := by
    unfold primes.INVERSE_32
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨r, hr⟩
    omega
  have cast : ((8118529 : ℕ) : Fq) = algebraMap (ZMod 8380417) Fq 32⁻¹ := by
    rw [← map_natCast (algebraMap (ZMod 8380417) Fq)]
    exact congrArg _ (ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide +kernel)).symm
  simp only [bind_assoc]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [index_eq values j (by simp; omega), bind_tc_ok]
  step with inv as ⟨q, hq⟩
  step with fq_scale_spec (h.2 j.val (by omega)) q (by omega) as ⟨w, hw⟩
  have := first_values values h i (by omega) hw
  rwa [hi, hj, eL, hq, cast] at this
theorem ring_weights_half {v : ℕ → Fq} (values : Array fq.F 7#usize) (h : Pt IsF values.val 7 v) :
    primes.ring_weights .Half values ⦃ r => Pt IsF r.val 11 fun m => if m < 5 then v m else v 6 * A.x ^ (m - 5) ⦄ := by
  unfold primes.ring_weights
  have eL : mldsa.L.val = 5 := by simp [mldsa.L]
  simp only [bind_assoc]
  step as ⟨j, hj⟩
  rw [index_eq values j (by simp; omega), bind_tc_ok]
  refine WP.spec_mono (first_values values h mldsa.L (by omega) (h.2 j.val (by omega))) fun r hr => ?_
  rwa [hj, eL] at hr

theorem powers_of_spec (ha : IsG a x) : primes.powers_of a ⦃ r => Pt IsG r.val 17 fun g => x ^ g ⦄ := by
  unfold primes.powers_of primes.powers_of_loop
  have eD := DIGITS_val
  step with fp_ONE_spec as ⟨f, hf⟩
  refine index_loop _ (fun j (w : Array fp.Fp 17#usize) => ∀ g ≤ j, IsG w.val[g]! (x ^ g)) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro g hg
    obtain rfl : g = 0 := by simpa using hg
    simpa using hf
  · intro j it it' w hj e h
    rw [eD] at hj
    simp only [primes.powers_of_loop.body, e, bind_tc_ok]
    step as ⟨f0, hs⟩
    have hf0 : IsG f0 (x ^ j.val) := by rw [hs, ← getElem!_pos]; exact h j le_rfl
    step with fp_mul_spec hf0 ha as ⟨f1, hf1⟩
    step as ⟨i, hi⟩
    step as ⟨w', hw⟩
    refine ⟨_, rfl, fun g hg => ?_⟩
    rw [hw, Array.set_val_eq, set_get (by simp; omega)]
    split
    · subst g; rw [hi, pow_succ]; exact hf1
    · exact h g (by omega)
  · intro it it' w e h
    simp only [primes.powers_of_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simp, fun g hg => h g (by omega)⟩
theorem over_ciphertexts_spec {p : ℕ → Fp} (ha : IsG a x) (v : Slice fp.Fp) (hv : Pt IsG v.val (4 + (cutOf n).lc) p) :
    primes.over_ciphertexts a v ⦃ r => IsG r (cipherSum B n p * x) ⦄ := by
  unfold primes.over_ciphertexts primes.over_ciphertexts_loop
  have e4 := DIGIT_BITS_val
  have hl : v.len.val = 4 + (cutOf n).lc := by simpa using hv.1
  have hc := (cut_facts n).1
  refine span_loop stepsSize _ (fun j s => IsG s ((if j ≤ 4 then 1 else 1 - p 4 + p 4 * B.x ^ 2) * x)) _ _ _ _
    (by simpa [e4] using ha) ?_ ?_
  · intro j it it' s h1 hj e h
    have ej : j.val = 4 := by omega
    have := hv.1
    simp only [primes.over_ciphertexts_loop.body, e, bind_tc_ok]
    step as ⟨f, hs⟩
    have hf : IsG f (p j.val) := hs ▸ hv.get (by omega)
    step with in_place_spec h 1#usize 0#usize (by decide) (by decide) as ⟨f1, hf1⟩
    step with fp_sub_spec hf1 h as ⟨f2, hf2⟩
    step with fp_mul_spec hf hf2 as ⟨f3, hf3⟩
    step with fp_add_spec h hf3 as ⟨f4, hf4⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [ej] at hf4 ⊢
    convert hf4 using 1
    simp; ring
  · intro it it' s e h
    simp only [primes.over_ciphertexts_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e4, hl] at h
    convert h using 2
    rw [cipherSum]
    obtain c | c : (cutOf n).lc = 0 ∨ (cutOf n).lc = 1 := by omega
    all_goals simp [c, eqR, sum_range_succ]
theorem error_sum_spec {len : ℕ} {w q : ℕ → Fp} (hd : DigestIs pin true rounded) (slots digits : Slice fp.Fp)
    (powers : Array fp.Fp 17#usize) (hw : Pt IsG slots.val len w) (hl : rounded → (cutOf pin.n.val).es ≤ len)
    (hq : Pt IsG digits.val (2 ^ (4 + (cutOf pin.n.val).lc)) q) (hp : Pt IsG powers.val 17 fun g => x ^ g) :
    primes.error_sum pin slots digits powers ⦃ r => IsG r (∑ f ∈ range (cutOf pin.n.val).errors, if rounded then
      w (f / (cutOf pin.n.val).fr) * q (f % (cutOf pin.n.val).fr) * ((cutOf pin.n.val).dropped f).2 *
        B.x ^ (((cutOf pin.n.val).dropped f).1.val + 2 * (cutOf pin.n.val).cipher f) * x ^ (f % 16) else 0) ⦄ := by
  unfold primes.error_sum primes.error_sum_loop
  step with digits_spec pin as ⟨d, hc⟩
  step with error_count_spec hd as ⟨cnt, hn⟩
  generalize pin.n.val = n at *
  refine index_loop _ (fun j s => IsG s (∑ f ∈ range j, w (f / (cutOf n).fr) * q (f % (cutOf n).fr) * ((cutOf n).dropped f).2 *
    B.x ^ (((cutOf n).dropped f).1.val + 2 * (cutOf n).cipher f) * x ^ (f % 16))) _ _ _ _ (by simp) IsG.zero ?_ ?_
  · intro j it it' s hj e h
    have hr : rounded = true := by cases rounded <;> simp_all
    rw [hn, hr, if_pos (by decide)] at hj
    obtain ⟨b1, b2, b3, b4⟩ := error_facts n j hj
    have := hl hr
    have := hw.1
    have := hq.1
    simp only [primes.error_sum_loop.body, e, bind_tc_ok]
    step with error_digit_spec hc j as ⟨g, g1, g2, g3, g4, g5, g6⟩
    step as ⟨f1, hs1⟩
    have hf1 : IsG f1 (w g.slot.val) := hs1 ▸ hw.get (by omega)
    step as ⟨f2, hs2⟩
    have hf2 : IsG f2 (q g.digit.val) := hs2 ▸ hq.get (by omega)
    step with fp_mul_spec hf1 hf2 as ⟨f3, hf3⟩
    rw [index_eq powers _ (by simp; omega), bind_tc_ok]
    step with fp_scale_spec (hp.2 g.residue.val (by omega)) g.weight (by omega) as ⟨f5, hf5⟩
    step with fp_mul_spec hf3 hf5 as ⟨f6, hf6⟩
    step with in_place_spec hf6 g.ciphertext g.half (by omega) (by omega) as ⟨f7, hf7⟩
    step with fp_add_spec h hf7 as ⟨f8, hf8⟩
    refine ⟨_, rfl, ?_⟩
    rw [g1, g2, g3, g4, g5, g6] at hf8
    rw [sum_range_succ]
    convert hf8 using 2
    ring
  · intro it it' s e h
    simp only [primes.error_sum_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hn] at h
    cases rounded <;> simpa using h

variable {r : primes.Rounds} {start : Fp → Fp} {o : Points Fq Fp}
theorem digest_claim_spec {db : ℕ} (hd : DigestIs pin true rounded) (hr : RoundsIs r n db true start o) (ct : Slice U8)
    (hs : start o.rho' = shownSum B pin.n.val rounded (wordsOf (Refine.Aggregate.bytes ct.val)) o.rho') :
    primes.digest_claim pin r ct ⦃ v => IsG v o.claim' ⦄ := by
  unfold primes.digest_claim
  obtain ⟨-, -, -, h1, u, v, hu, hv, e⟩ := hr.digest rfl
  step with ct_claim_spec hd ct h1 as ⟨f, hf⟩
  step with fp_mul_spec hu hf as ⟨g, hg⟩
  rw [e, hs]
  exact fp_add_spec hg hv
theorem side_value_spec {len : ℕ} {w : ℕ → Fp} (hd : DigestIs pin true rounded)
    (hr : RoundsIs r n (4 + (cutOf pin.n.val).lc) true start o) (ha : IsG a x) (slots : Slice fp.Fp)
    (hw : Pt IsG slots.val len w) (hl : rounded → (cutOf pin.n.val).es ≤ len) :
    primes.side_value pin r a slots ⦃ v =>
      IsG v (cipherSum B pin.n.val o.yg * x - errorSum B pin.n.val rounded w o.yu o.yg o.rho') ⦄ := by
  unfold primes.side_value primes.error_terms
  obtain ⟨-, h1, h2, h3, -⟩ := hr.digest rfl
  have eD := DIGITS_val
  have := (cut_facts pin.n.val).1
  simp only [bind_assoc]
  step with over_ciphertexts_spec ha r.digit.deref (by simpa using h2) as ⟨f, hf⟩
  step with powers_of_spec h3 as ⟨pw, hp⟩
  rw [index_eq pw _ (by simp [eD]), bind_tc_ok]
  step with power_sum_spec r.digest.coefficient.deref (by simpa using h1) (hp.2 planes.DIGITS.val (by omega)) as ⟨u, hu⟩
  step with fp_eq_table_spec r.digit.deref (by simpa using h2) (by omega) as ⟨t, ht⟩
  step with error_sum_spec hd slots t.deref pw hw hl (by simpa using ht) hp as ⟨g, hg⟩
  step with fp_mul_spec hu hg as ⟨g', hg'⟩
  refine WP.spec_mono (fp_sub_spec hf hg') fun o h => ?_
  simpa only [errorSum, eD, ← pow_mul, Nat.reducePow] using h

end Refine.FlatRegistered.Code
