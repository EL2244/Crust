-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.PrimeSums
import Refine.Flat.Proof.Math.Digest
import Refine.Flat.Proof.Scalars
import Refine.Flat.Proof.Loops
import Rust.FlatVerifyRegistered.Funs.Primes
/-! # The digits of a class -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Rust Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (cutOf dropped digestWords)

/-- The class has a digest or none, and rounds it or not. -/
abbrev DigestIs (pin : pins.Pin) (dig rounded : Bool) : Prop :=
  pin.digest = if dig then (if rounded then .Rounded else .Unrounded) else .Absent
/-- The digits are those of the model for 2^n slots. -/
structure CutIs (d : pins.Digits) (n : ℕ) : Prop where
  lc : d.log_ciphertexts.val = (cutOf n).lc
  bits : d.bits.val = (cutOf n).bd
  first : d.dropped.val[0]!.val = dropped n true 0
  second : d.dropped.val[1]!.val = dropped n true 1
  len : d.errors.len.val = (cutOf n).weights.length
  items : ∀ i < (cutOf n).weights.length, d.errors.items.val[i]!.1.val = ((cutOf n).weights.getD i (0, 0)).1.val ∧
    d.errors.items.val[i]!.2.val = ((cutOf n).weights.getD i (0, 0)).2
variable {pin : pins.Pin} {dig rounded : Bool} {d : pins.Digits} {n : ℕ}

theorem cut_facts (n : ℕ) : (cutOf n).lc ≤ 1 ∧ 0 < (cutOf n).bd ∧ 5 * 20 / (cutOf n).bd = (cutOf n).fr ∧ 0 < (cutOf n).fr ∧
    (0 < (cutOf n).weights.length ∧ (cutOf n).weights.length ≤ 13) ∧ (cutOf n).errors ≤ 416 ∧
    ((cutOf n).errors + (cutOf n).fr - 1) / (cutOf n).fr = (cutOf n).es ∧ (cutOf n).es ≤ 17 := by
  unfold cutOf; split_ifs <;> decide
theorem error_facts (n : ℕ) : ∀ f < (cutOf n).errors, f / (cutOf n).fr < (cutOf n).es ∧ f % (cutOf n).fr < 2 ^ (4 + (cutOf n).lc) ∧
    (cutOf n).cipher f ≤ 1 ∧ ((cutOf n).dropped f).2 < Aggregate.Flat.p := by
  unfold cutOf; split_ifs <;> decide +kernel
theorem dropped_le (n : ℕ) (r : Bool) (h : Fin 2) : dropped n r h ≤ 33 := by
  unfold dropped; split_ifs <;> fin_cases h <;> simp
theorem DIGIT_BITS_val : primes.DIGIT_BITS.val = 4 := by simp [primes.DIGIT_BITS]
theorem DIGITS_val : planes.DIGITS.val = 16 := by simp [planes.DIGITS]
theorem shl_i32 (k : I32) (v : U64) (h0 : 0 ≤ k.val) (h : k.val < 64) (hv : v.val = 1 <<< k.toNat % U64.size) :
    (1#u64 <<< k : Result U64) = ok v := by
  have : (1#u64 <<< k : Result U64) ⦃ r => r = v ⦄ := by
    step as ⟨r, hr, _⟩
    exact UScalar.eq_of_val_eq (by rw [hr, hv])
  obtain ⟨r, e, rfl⟩ := WP.spec_imp_exists this
  exact e
theorem sevens_spec (u v : U64) : pins.sevens u v ⦃ f => f.len = 8#usize ∧ f.items.val =
    [(0#usize, 1#u64), (0#usize, 128#u64), (0#usize, u), (1#usize, 1#u64), (1#usize, 128#u64), (1#usize, 16384#u64),
      (1#usize, 2097152#u64), (1#usize, v), (0#usize, 0#u64), (0#usize, 0#u64), (0#usize, 0#u64), (0#usize, 0#u64),
      (0#usize, 0#u64)] ⦄ := by
  unfold pins.sevens
  rw [shl_i32 7#i32 128#u64 (by decide) (by decide) (by rw [size64]; decide),
    shl_i32 14#i32 16384#u64 (by decide) (by decide) (by rw [size64]; decide),
    shl_i32 21#i32 2097152#u64 (by decide) (by decide) (by rw [size64]; decide)]
  simp (disch := decide) only [index_eq, bind_tc_ok]
  exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
theorem fours_spec : pins.FOURS ⦃ f => f.len = 13#usize ∧ f.items.val =
    [(0#usize, 1#u64), (0#usize, 16#u64), (0#usize, 256#u64), (0#usize, 4096#u64), (0#usize, 30584#u64), (1#usize, 1#u64),
      (1#usize, 16#u64), (1#usize, 256#u64), (1#usize, 4096#u64), (1#usize, 65536#u64), (1#usize, 1048576#u64),
      (1#usize, 16777216#u64), (1#usize, 268435456#u64)] ⦄ := by
  unfold pins.FOURS
  rw [shl_i32 4#i32 16#u64 (by decide) (by decide) (by rw [size64]; decide),
    shl_i32 8#i32 256#u64 (by decide) (by decide) (by rw [size64]; decide),
    shl_i32 12#i32 4096#u64 (by decide) (by decide) (by rw [size64]; decide),
    shl_i32 16#i32 65536#u64 (by decide) (by decide) (by rw [size64]; decide),
    shl_i32 20#i32 1048576#u64 (by decide) (by decide) (by rw [size64]; decide),
    shl_i32 24#i32 16777216#u64 (by decide) (by decide) (by rw [size64]; decide),
    shl_i32 28#i32 268435456#u64 (by decide) (by decide) (by rw [size64]; decide)]
  simp only [bind_tc_ok]
  exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

theorem digested_spec (h : DigestIs pin dig rounded) : pin.digested = ok dig := by
  unfold pins.Pin.digested
  rw [h]; cases dig <;> cases rounded <;> simp
theorem digits_spec (pin : pins.Pin) : pin.digits ⦃ d => CutIs d pin.n.val ⦄ := by
  unfold pins.Pin.digits pins.Digits.of
  split
  · have hn : pin.n.val ≤ 10 := by scalar_tac
    step with sevens_spec as ⟨f, h1, h2⟩
    constructor <;> simp only [cutOf, dropped, hn, if_true, h1, h2] <;> decide
  · have hn : ¬ pin.n.val ≤ 10 := by scalar_tac
    split
    · have hn' : pin.n.val ≤ 12 := by scalar_tac
      step with sevens_spec as ⟨f, h1, h2⟩
      constructor <;> simp only [cutOf, dropped, hn, hn', if_true, if_false, h1, h2] <;> decide
    · have hn' : ¬ pin.n.val ≤ 12 := by scalar_tac
      step with fours_spec as ⟨f, h1, h2⟩
      constructor <;> simp only [cutOf, dropped, hn, hn', if_true, if_false, h1, h2] <;> decide
theorem ciphertexts_spec (h : CutIs d n) : d.ciphertexts ⦃ r => r.val = 2 ^ (cutOf n).lc ⦄ := by
  unfold pins.Digits.ciphertexts
  have := (cut_facts n).1
  exact h.lc ▸ shl_one _ (by rw [h.lc]; omega)
theorem log_count_spec (h : CutIs d n) : d.log_count ⦃ r => r.val = 4 + (cutOf n).lc ⦄ := by
  unfold pins.Digits.log_count
  have := (cut_facts n).1
  have := h.lc
  have := DIGIT_BITS_val
  step as ⟨r, hr⟩
  omega
theorem in_error_slot_spec (h : CutIs d n) : d.in_error_slot ⦃ r => r.val = (cutOf n).fr ⦄ := by
  unfold pins.Digits.in_error_slot
  obtain ⟨-, h1, h2, -⟩ := cut_facts n
  have := h.bits
  have e1 : mldsa.L.val = 5 := by simp [mldsa.L]
  have e2 : planes.RANGE_PLANES.val = 20 := by simp [planes.RANGE_PLANES]
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, hi, e1, e2, h.bits, h2]
theorem digits_error_count_spec (h : CutIs d n) : d.error_count ⦃ r => r.val = (cutOf n).errors ⦄ := by
  unfold pins.Digits.error_count
  obtain ⟨h0, -, -, -, h1, -⟩ := cut_facts n
  step with log_count_spec h as ⟨i, hi⟩
  have hb : i.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨r, hr, _⟩
  have h2 : 2 ^ (cutOf n).lc ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) h0
  have e : d.errors.len.val <<< i.val = (cutOf n).errors := by
    rw [Nat.shiftLeft_eq, hi, h.len, Aggregate.Registered.Cut.errors, pow_add]; ring
  have hl : (cutOf n).errors ≤ 416 := (cut_facts n).2.2.2.2.2.1
  rw [hr, e, Nat.mod_eq_of_lt]
  cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *] <;> omega
theorem error_slots_spec (h : CutIs d n) : d.error_slots ⦃ r => r.val = (cutOf n).es ⦄ := by
  unfold pins.Digits.error_slots
  obtain ⟨-, -, -, h1, -, -, h2, -⟩ := cut_facts n
  step with digits_error_count_spec h as ⟨i, hi⟩
  step with in_error_slot_spec h as ⟨j, hj⟩
  step as ⟨r, hr⟩
  rw [hr, hi, hj, h2]
theorem slots_spec (h : DigestIs pin dig rounded) (s : Usize) (hs : s.val ≤ 2 ^ 31) :
    pin.slots s ⦃ r => r.val = s.val + if dig && rounded then (cutOf pin.n.val).es else 0 ⦄ := by
  unfold pins.Pin.slots
  rw [h]
  cases dig <;> cases rounded <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.and_self, Bool.and_false, Bool.false_and,
    WP.spec_ok, add_zero]
  step with digits_spec pin as ⟨d, hd⟩
  step with error_slots_spec hd as ⟨i, hi⟩
  have := (cut_facts pin.n.val).2.2.2.2.2.2.2
  have := usize_big
  step as ⟨r, hr⟩
  omega
theorem kept_bits_spec (h : DigestIs pin dig rounded) : primes.kept_bits pin ⦃ r =>
    r.val[0]!.val = (if dig then 41 - dropped pin.n.val rounded 0 else 0) ∧
    r.val[1]!.val = if dig then 41 - dropped pin.n.val rounded 1 else 0 ⦄ := by
  unfold primes.kept_bits
  step with digits_spec pin as ⟨d, hd⟩
  have h0 := hd.first
  have h1 := hd.second
  have b0 := dropped_le pin.n.val true 0
  have b1 := dropped_le pin.n.val true 1
  have := BITS_val
  simp (disch := decide) only [index_eq, bind_tc_ok]
  rw [h]
  cases dig <;> cases rounded <;> simp only [if_true, if_false, Bool.false_eq_true]
  · exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
  · exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
  · exact (WP.spec_ok _).2 ⟨BITS_val, BITS_val⟩
  · step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    exact ⟨show i.val = _ by omega, show j.val = _ by omega⟩
theorem ct_bytes_spec (h : DigestIs pin dig rounded) :
    primes.ct_bytes pin ⦃ r => r.val = if dig then 8 * digestWords pin.n.val rounded else 0 ⦄ := by
  unfold primes.ct_bytes
  step with kept_bits_spec h as ⟨a, h0, h1⟩
  simp (disch := decide) only [index_eq, bind_tc_ok]
  step with digits_spec pin as ⟨d, hd⟩
  step with ciphertexts_spec hd as ⟨i, hi⟩
  have h2 : 2 ^ (cutOf pin.n.val).lc ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (cut_facts _).1
  have e : matrix.DEGREE.val = 4096 := by simp [matrix.DEGREE]
  have := usize_big
  have b0 := dropped_le pin.n.val rounded 0
  have b1 := dropped_le pin.n.val rounded 1
  have c0 : a.val[0]!.val ≤ 41 := by rw [h0]; split <;> omega
  have c1 : a.val[1]!.val ≤ 41 := by rw [h1]; split <;> omega
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have e4 : i4.val = i3.val := by scalar_tac
  have e2 : i2.val = 512 * i.val := by rw [hi2, hi1, e]; omega
  have : i2.val * i4.val ≤ 1024 * 82 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨r, hr⟩
  rw [hr, e2, e4, hi3, hi]
  change _ * (a.val[0]!.val + a.val[1]!.val) = _
  rw [h0, h1]
  cases dig
  · simp
  · simp only [if_true, digestWords]
    rw [show 41 - dropped pin.n.val rounded 0 + (41 - dropped pin.n.val rounded 1) =
      82 - dropped pin.n.val rounded 0 - dropped pin.n.val rounded 1 by omega]
    ring
theorem digestWords_small (h : n ≤ 10) : digestWords n rounded = Aggregate.Flat.digestWords rounded := by
  cases rounded <;> simp [digestWords, Aggregate.Flat.digestWords, dropped, cutOf, h]
theorem error_count_spec (h : DigestIs pin dig rounded) :
    primes.error_count pin ⦃ r => r.val = if dig && rounded then (cutOf pin.n.val).errors else 0 ⦄ := by
  unfold primes.error_count
  rw [h]
  cases dig <;> cases rounded <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.and_self, Bool.and_false, Bool.false_and]
  any_goals exact (WP.spec_ok _).2 rfl
  step with digits_spec pin as ⟨d, hd⟩
  exact digits_error_count_spec hd
theorem error_digit_spec (h : CutIs d n) (f : Usize) : primes.error_digit d f ⦃ r =>
    r.slot.val = f.val / (cutOf n).fr ∧ r.digit.val = f.val % (cutOf n).fr ∧ r.ciphertext.val = (cutOf n).cipher f ∧
    r.half.val = ((cutOf n).dropped f).1.val ∧ r.residue.val = f.val % 16 ∧ r.weight.val = ((cutOf n).dropped f).2 ⦄ := by
  unfold primes.error_digit
  obtain ⟨-, -, -, h1, ⟨h2, h3⟩, -⟩ := cut_facts n
  have e := DIGITS_val
  have hl := h.len
  step as ⟨g, hg⟩
  step with in_error_slot_spec h as ⟨j, hj⟩
  step as ⟨i, hi⟩
  have hlt : i.val < (cutOf n).weights.length := by rw [hi, hl]; exact Nat.mod_lt _ h2
  rw [index_eq _ _ (by simpa using hlt.trans_le h3), bind_tc_ok]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have := h.items _ hlt
  generalize d.errors.items.val[i.val]! = part at this
  obtain ⟨u, v⟩ := part
  step as ⟨i6, hi6⟩
  rw [hi, hg, hl, e] at this
  exact ⟨by rw [hi1, hj], by rw [hi2, hj], by rw [hi3, hg, hl, e]; rfl, this.1, by rw [hi6, e], this.2⟩

end Refine.FlatRegistered.Code
