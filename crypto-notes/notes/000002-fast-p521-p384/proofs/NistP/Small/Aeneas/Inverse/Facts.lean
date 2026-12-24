import NistP.Small.Aeneas.Inverse.Pass
import NistP.Spec.P384
import NistP.Spec.P521
/-! # The four moduli, and the end of the inversion -/
namespace NistP.Small.Aeneas.Inverse
open _root_.Aeneas _root_.Aeneas.Std WP fastp NistP.Inversion

set_option exponentiation.threshold 700

/-- The moduli with their scales, limbs and passes. -/
def _root_.NistP.Small.Aeneas.moduli : List (ℕ × ℕ × ℕ × ℕ) := [(params384.p, 0, 7, 15), (params384.n, 383, 7, 15), (params521.p, 0, 9, 20), (params521.n, 575, 9, 20)]

def plain (l : List ℕ) (i : ℕ) : ℤ := (BitVec.ofNat 64 (l.getD i 0)).toInt
def negated (m count : ℕ) : List ℕ :=
  (List.range 9).map fun i => if i < count then (2 ^ (60 * count + 4) - m) / 2 ^ (60 * i) % 2 ^ (if i + 1 = count then 64 else 60) else 0

theorem sv_plain (a : List U64) (i) : sv 0#u64 a i = plain (nl a) i := by
  simp only [sv, plain, nl]; cases h : a[i]? <;> simp [h]

theorem plain_limbs {v n} (hn : n ≤ 9) (h : v < 2 ^ (60 * n)) : Has n (plain (limbs60 v)) v := by
  have := has_limbs v n
  rw [Nat.mod_eq_of_lt h] at this
  refine this.congr fun i hi => ?_
  rw [plain, show (limbs60 v).getD i 0 = v / 2 ^ (60 * i) % 2 ^ 60 by simp [limbs60, show i < 9 by omega], BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  split <;> omega

theorem has_zero : ∀ n, Has n (fun _ => 0) 0
  | 0 => ⟨by simp, rfl⟩
  | n + 1 => ⟨by simp, by rw [Cert.Inv.num, (has_zero n).2]; simp⟩
theorem sv_repeat (veil : U64) (l) (hl : l < 9) : sv veil (Array.repeat 9#usize veil).val l = 0 := by
  rw [sv, Array.repeat_val, getElem!_pos _ _ (by simpa using hl), List.getElem_replicate]; simp

structure Prepared (m count passes : ℕ) : Prop where
  prime : m.Prime
  size : 2 ≤ count ∧ count ≤ 9 ∧ passes ≤ 30 ∧ m % 2 = 1 ∧ 32 * m < 2 ^ (60 * (count - 1)) * 2 ^ 60 ∧ m < 2 ^ 575
  bits : ∃ b, 129 * b ≤ 56 * (60 * passes) + 110 ∧ m ≤ 2 ^ b
  neg : Has count (plain (negated m count)) (-m)
  words : ∀ i < 9, (negated m count).getD i 0 < 2 ^ 64 ∧ (count ≤ i → (negated m count).getD i 0 = (limbs60 m).getD i 0)

theorem good {m scale count passes} (h : (m, scale, count, passes) ∈ moduli) : Prepared m count passes := by
  simp only [moduli, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩
  · exact ⟨P384.p_prime, by decide +kernel, ⟨384, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨P384.n_prime, by decide +kernel, ⟨384, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨P521.p_prime, by decide +kernel, ⟨521, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · exact ⟨P521.n_prime, by decide +kernel, ⟨521, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

@[step] theorem veiled_spec (veil : U64) (x : Nine) : modulus.inverse.closure.Insts.CoreOpsFunctionFnTupleArrayU649ArrayU649.call veil x ⦃ r => ∀ l < 9, sv veil r.val l = plain (nl x.val) l ⦄ := by
  refine spec_mono (array_spec _ _ _ _ _ (fun i r => r.bv = x.val[i]!.bv ^^^ veil.bv) (by simp [core.default.DefaultU64]) fun n hi => ?_) fun a h l hl => ?_
  · show modulus.inverse.closure.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call (x, veil) n ⦃ _ ⦄
    unfold modulus.inverse.closure.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
    step*
    simp_lists; simp [*]
  · rw [← sv_plain, sv, sv, h l hl, BitVec.xor_assoc, BitVec.xor_self]; rfl

theorem num_digits (l : List U64) (m : ℕ) (h : m < 2 ^ (64 * l.length)) (e : nl l = (List.range l.length).map fun i => m / 2 ^ (64 * i) % 2 ^ 64) : num l = m :=
  Nat.eq_of_testBit_eq fun k => by
    rw [testBit_num]
    by_cases c : k / 64 < l.length
    · have := congrArg (·.getD (k / 64) 0) e
      simp only [nl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem c, List.getElem?_range c, Option.map_some, Option.getD_some] at this
      rw [getElem!_pos l _ c, this, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show k % 64 + 64 * (k / 64) = k by omega]; simp; omega
    · rw [getElem!_neg l _ c, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; simp

/-- From f = ±1 and 64·y = ±d, as in Inv.Parts.finish. -/
theorem finish {m X scale i passes y b : ℕ} {D s : ℤ} (hp : m.Prime) (odd : m % 2 = 1) (hx : X < m) (hb : 129 * b ≤ 56 * (60 * passes) + 110 ∧ m ≤ 2 ^ b)
    (fin : i = passes ∨ (run halfDelta (start m X) (60 * i)).g = 0) (td : Tracks m X (2 ^ (scale + 6) % m : ℕ) (-(run halfDelta (start m X) (60 * i)).f) D) (z : (X : ℤ) = 0 → (m : ℤ) ∣ D)
    (hs : ∀ a, a = 1 ∨ a = -1 → -(run halfDelta (start m X) (60 * i)).f = a → s = a) (y1 : y < m) (y2 : (m : ℤ) ∣ 64 * y - s * D) : y = ((2 : ZMod m) ^ scale * (X : ZMod m)⁻¹).val := by
  haveI : _root_.Fact m.Prime := ⟨hp⟩
  refine val_of y1 ?_
  have cast : ∀ {a : ℤ}, (m : ℤ) ∣ a → (a : ZMod m) = 0 := fun h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  by_cases x0 : X = 0
  · have := cast (odd_dvd_of_dvd_pow_mul (M := m) (a := y) (by omega) 6 (by convert y2.add ((z (by omega)).mul_left s) using 1; ring))
    rw [x0]; simpa using this
  have gcd : Int.gcd m X = 1 := by
    rw [Int.gcd_natCast_natCast]; exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have unit : -(run halfDelta (start m X) (60 * i)).f = 1 ∨ -(run halfDelta (start m X) (60 * i)).f = -1 := by
    rcases fin with rfl | fin
    · have := halfDelta_unit hb.1 (Input.of_le (b := b) (f := m) (g := X) (by omega) (by omega) (by omega) (by exact_mod_cast hb.2)) gcd
      omega
    · have := run_gcd halfDelta (start m X) (show (m : ℤ) % 2 = 1 by omega) (60 * i)
      rw [fin, Int.gcd_zero_right] at this
      replace this := this.trans gcd
      omega
  rw [← hs _ unit rfl] at td
  have ss : s * s = 1 := by rw [hs _ unit rfl]; rcases unit with h | h <;> rw [h] <;> rfl
  have c : (m : ℤ) ∣ 2 ^ (scale + 6) - 2 ^ (scale + 6) % m := Int.dvd_self_sub_emod
  have := cast (odd_dvd_of_dvd_pow_mul (M := m) (a := y * X - 2 ^ scale) (by omega) 6 (by
    convert ((y2.mul_left X).add (td.mul_left s)).sub c using 1
    push_cast; linear_combination (2 ^ (scale + 6) % m : ℤ) * ss))
  have nz : (X : ZMod m) ≠ 0 := fun h => by have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
  push_cast at this
  rw [eq_mul_inv_iff_mul_eq₀ nz]; exact sub_eq_zero.1 this

theorem newton_odd {m : Word} (h : m.toNat % 2 = 1) : (2 : ℤ) ^ 64 ∣ (Nat.repeat (newton m) 5 m).toNat * m.toNat - 1 := by
  have step {k} {i : Word} (h : (2 : ℤ) ^ k ∣ i.toNat * m.toNat - 1) : (2 : ℤ) ^ min (2 * k) 64 ∣ (newton m i).toNat * m.toNat - 1 := by
    have e : newton m i = word (i.toNat * (2 - m.toNat * i.toNat)) := by simp only [newton, ← word_mul, ← word_sub, word_of_toNat, ← word_two]
    have a := (pow_dvd_pow 2 (min_le_right (2 * k) 64)).trans ((word_dvd (i.toNat * (2 - m.toNat * i.toNat))).mul_right m.toNat)
    convert a.add ((pow_dvd_pow 2 (min_le_left (2 * k) 64)).trans (newton_inv h)) using 1
    rw [e]; ring
  have := (neg_inv_start_three (f := m.toNat) (by omega)).neg_right
  exact step (step (step (step (step (k := 3) (i := m) (by convert this using 1; ring)))))


end NistP.Small.Aeneas.Inverse
