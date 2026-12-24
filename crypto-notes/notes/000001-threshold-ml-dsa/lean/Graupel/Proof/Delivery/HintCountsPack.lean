import Mathlib
/-! # Sequences packed into one number

The first L terms of a sequence are the digits of one number in base b. A product of two such numbers holds the
convolution of the sequences, a shift with a mask divides each digit, and a remainder adds the digits up. -/
namespace Graupel.Luck.Hint
open Finset

def pack (b L : ℕ) (d : ℕ → ℕ) : ℕ := ∑ j ∈ range L, d j * b ^ j
def conv {R : Type} [Semiring R] (d e : ℕ → R) (j : ℕ) : R := ∑ i ∈ range (j + 1), d i * e (j - i)
variable {b L B s x : ℕ} {d e : ℕ → ℕ}

theorem pack_succ (b L : ℕ) (d : ℕ → ℕ) : pack b (L + 1) d = b * pack b L (fun j => d (j + 1)) + d 0 := by
  rw [pack, sum_range_succ', pack, mul_sum, pow_zero, mul_one]
  exact congrArg (· + d 0) (sum_congr rfl fun j _ => by ring)
theorem pack_lt (h : ∀ j < L, d j < b) : pack b L d < b ^ L := by
  induction L generalizing d with
  | zero => simp [pack]
  | succ L ih =>
    have := ih (d := fun j => d (j + 1)) fun j hj => h _ (by omega)
    have h0 := h 0 (by omega)
    rw [pack_succ, pow_succ']
    nlinarith
theorem pack_const (hb : 2 ≤ b) (L m : ℕ) : m * ((b ^ L - 1) / (b - 1)) = pack b L fun _ => m := by
  rw [← Nat.geomSum_eq hb, mul_sum, pack]

/-- The sums over i + k < L. -/
theorem sum_conv {R : Type} [CommSemiring R] (f : ℕ → ℕ → R) (L : ℕ) :
    ∑ j ∈ range L, ∑ i ∈ range (j + 1), f i (j - i) = ∑ i ∈ range L, ∑ k ∈ range (L - i), f i k :=
  sum_range_diag_flip L f
theorem pack_mul (h : ∀ j < L, conv d e j < b) : pack b L d * pack b L e % b ^ L = pack b L (conv d e) := by
  have e1 : pack b L (conv d e) = ∑ i ∈ range L, ∑ k ∈ range (L - i), d i * e k * b ^ (i + k) := by
    rw [← sum_conv fun i k => d i * e k * b ^ (i + k)]
    refine sum_congr rfl fun j _ => ?_
    rw [conv, sum_mul]
    exact sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi))]
  have e2 : pack b L d * pack b L e = pack b L (conv d e) +
      ∑ i ∈ range L, ∑ k ∈ Ico (L - i) L, d i * e k * b ^ (i + k) := by
    rw [e1, ← sum_add_distrib, pack, pack, sum_mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_add_sum_Ico _ (Nat.sub_le L i)]
    exact sum_congr rfl fun k _ => by ring
  have dv : b ^ L ∣ ∑ i ∈ range L, ∑ k ∈ Ico (L - i) L, d i * e k * b ^ (i + k) :=
    dvd_sum fun i _ => dvd_sum fun k hk => Dvd.dvd.mul_left (pow_dvd_pow b (by have := (mem_Ico.1 hk).1; omega)) _
  obtain ⟨c, hc⟩ := dv
  rw [e2, hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack_lt h)]

theorem land_split {a c : ℕ} (ha : a < 2 ^ B) (hc : c < 2 ^ B) (u v : ℕ) :
    (2 ^ B * u + a) &&& (2 ^ B * v + c) = 2 ^ B * (u &&& v) + (a &&& c) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (lt_of_le_of_lt Nat.and_le_left ha)]
  split_ifs <;> rw [Nat.testBit_and]
theorem pack_shift (hs : s ≤ B) (h : ∀ j < L, d j < 2 ^ B) :
    (pack (2 ^ B) L d >>> s) &&& pack (2 ^ B) L (fun _ => 2 ^ (B - s) - 1) = pack (2 ^ B) L fun j => d j / 2 ^ s := by
  induction L generalizing d with
  | zero => simp [pack]
  | succ L ih =>
    have ih' := ih (d := fun j => d (j + 1)) fun j hj => h _ (by omega)
    have h0 := h 0 (by omega)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [Nat.add_sub_cancel_left] at ih' ⊢
    rw [pack_succ, pack_succ, pack_succ, ← ih', Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    generalize pack (2 ^ (s + t)) L (fun j => d (j + 1)) = N
    have ps : 0 < 2 ^ s := by positivity
    have pt : 0 < 2 ^ t := by positivity
    have low : d 0 / 2 ^ s < 2 ^ t := (Nat.div_lt_iff_lt_mul ps).2 (by rwa [mul_comm, ← pow_add])
    have split : (2 ^ (s + t) * N + d 0) / 2 ^ s = 2 ^ (s + t) * (N / 2 ^ s) + (2 ^ t * (N % 2 ^ s) + d 0 / 2 ^ s) := by
      rw [pow_add, mul_assoc, Nat.mul_add_div ps]
      conv_lhs => rw [← Nat.div_add_mod N (2 ^ s)]
      ring
    have small : 2 ^ t * (N % 2 ^ s) + d 0 / 2 ^ s < 2 ^ (s + t) := by
      have := Nat.mod_lt N ps
      rw [pow_add]
      nlinarith
    have m : 2 ^ t - 1 < 2 ^ (s + t) := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left t s))
    rw [split, land_split small m, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt low]

theorem pack_cut (hx : x ≤ L) (h : ∀ j < L, d j < b) : pack b L d % b ^ x = pack b x d := by
  have dv : b ^ x ∣ ∑ j ∈ Ico x L, d j * b ^ j := dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow b (mem_Ico.1 hj).1) _
  obtain ⟨c, hc⟩ := dv
  rw [pack, ← sum_range_add_sum_Ico _ hx, hc, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (pack_lt fun j hj => h j (by omega))
theorem pack_sum (hb : 1 ≤ b) (h : ∑ j ∈ range x, d j < b - 1) : pack b x d % (b - 1) = ∑ j ∈ range x, d j := by
  have one : b ≡ 1 [MOD b - 1] := ((Nat.modEq_iff_dvd' hb).2 dvd_rfl).symm
  have : pack b x d ≡ ∑ j ∈ range x, d j [MOD b - 1] :=
    Nat.ModEq.sum fun j _ => by simpa using (Nat.ModEq.refl (d j)).mul (one.pow j)
  rw [this, Nat.mod_eq_of_lt h]
/-- The remainder modulo a power of the base, as a mask. -/
theorem land_pow (N B x : ℕ) : N &&& ((2 ^ B) ^ x - 1) = N % (2 ^ B) ^ x := by
  rw [← pow_mul, Nat.and_two_pow_sub_one_eq_mod]
end Graupel.Luck.Hint
