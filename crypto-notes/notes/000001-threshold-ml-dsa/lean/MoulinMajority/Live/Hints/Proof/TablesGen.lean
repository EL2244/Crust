import MoulinMajority.Live.Hints.Plan
import MoulinMajority.Live.Hints.Proof.TablesTool
/-! # Checks on the generating polynomial of the places -/
namespace MoulinMajority.Live.Hints.Tables
open Finset Polynomial Common

def binN (r : ℕ) : ℕ := ((max (512 - r) (r - 512) - 390) ^ 2 + 15) / 16
def clsN (r : ℕ) : ℕ := min 122 (min r (1024 - r))
theorem bin_eq (r : ZMod 1024) : bin r = binN r.val := by
  have : (|(r.val : ℤ) - 512| - 390).toNat = max (512 - r.val) (r.val - 512) - 390 := by
    rcases abs_cases ((r.val : ℤ) - 512) with h | h <;> rw [h.1] <;> omega
  rw [bin, ψ, this, binN]
theorem binN_lt {r : ℕ} (h : r < 1024) : binN r < 932 := by
  have : (max (512 - r) (r - 512) - 390) ^ 2 ≤ 122 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  unfold binN; omega
theorem sum_zmod {M : Type} [AddCommMonoid M] (n : ℕ) [NeZero n] (f : ZMod n → M) : ∑ r, f r = ∑ r ∈ range n, f r :=
  sum_nbij' ZMod.val Nat.cast (fun r _ => mem_range.2 (ZMod.val_lt r)) (fun _ _ => mem_univ _) (fun r _ => ZMod.natCast_zmod_val r)
    (fun r h => ZMod.val_natCast_of_lt (mem_range.1 h)) fun r _ => by rw [ZMod.natCast_zmod_val]
theorem gen_eq (g : ZMod 1024 → ℝ) (g₀ : ℝ) : gen g g₀ = C (g₀ / q) + ∑ r ∈ range 1024, monomial (binN r) (8184 / q * g r) := by
  unfold gen
  refine congrArg (C (g₀ / q) + ·) ((sum_zmod 1024 _).trans (sum_congr rfl fun r hr => ?_))
  rw [bin_eq, ZMod.val_natCast_of_lt (mem_range.1 hr)]
theorem sum_nonneg_coeff {ι : Type} (s : Finset ι) (b : ι → ℕ) {g : ι → ℝ} {g₀ : ℝ} (h : ∀ r, 0 ≤ g r) (h₀ : 0 ≤ g₀) :
    Nonneg (C g₀ + ∑ r ∈ s, monomial (b r) (g r)) := fun i => by
  rw [coeff_add, finsetSum_coeff, coeff_C]
  refine add_nonneg (by split_ifs <;> positivity) (sum_nonneg fun r _ => ?_)
  have := h r
  rw [coeff_monomial]; split_ifs <;> positivity
theorem gen_nonneg {g : ZMod 1024 → ℝ} {g₀ : ℝ} (h : ∀ r, 0 ≤ g r) (h₀ : 0 ≤ g₀) : Nonneg (gen g g₀) := by
  rw [gen_eq]; exact sum_nonneg_coeff _ _ (fun r => mul_nonneg (by positivity) (h r)) (by positivity)
theorem holds_gen {up : Bool} {W n P c₀ : ℕ} {c : ℕ → ℕ} {g : ZMod 1024 → ℝ} {g₀ : ℝ} (hn : 932 ≤ n)
    (h₀ : bif up then g₀ / q * 2 ^ P ≤ c₀ else (c₀ : ℝ) ≤ g₀ / q * 2 ^ P)
    (h : ∀ r : ℕ, r < 1024 → bif up then 8184 / q * g r * 2 ^ P ≤ c r else (c r : ℝ) ≤ 8184 / q * g r * 2 ^ P) :
    Holds up W n P (pack W c₀ binN c 1024) (gen g g₀) (mass c₀ c 1024) := by
  rw [gen_eq]; exact holds_pack (by omega) h₀ 1024 (fun r hr => (binN_lt hr).trans_le hn) h
theorem le_div_succ (x : ℕ) {d : ℕ} (hd : 0 < d) : (x : ℝ) / d ≤ (x / d + 1 : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast (Nat.lt_div_mul_add (a := x) hd).le.trans_eq (by ring)

def lowN (_ : ℕ) : ℕ := 8184 * 2 ^ 80 / 8380417
/-- The check of a lower bound M/2^80 on the weight of low places. -/
def lowCheck (m M : ℕ) : Bool := fits 184 (m + 1) 80 (mass 0 lowN 1024) 1536 (2 ^ 91) &&
  Nat.ble M (table false 184 (m + 1) 80 (pack 184 0 binN lowN 1024) 1536 % (2 ^ 184 - 1))
theorem le_low {m M : ℕ} (hm : 931 ≤ m) (h : lowCheck m M = true) : (M : ℝ) / 2 ^ 80 ≤ cum (gen 1 0 ^ 1536) m := by
  unfold lowCheck at h
  have one (r : ℕ) : (lowN r : ℝ) ≤ 8184 / q * (1 : ZMod 1024 → ℝ) r * 2 ^ 80 := by
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    simp only [Pi.one_apply, q]; push_cast; ring
  have hx : Holds false 184 (m + 1) 80 (pack 184 0 binN lowN 1024) (gen 1 0) (mass 0 lowN 1024) :=
    holds_gen (by omega) (by simp) fun r _ => one r
  exact le_sum (gen_nonneg (fun _ => zero_le_one) le_rfl) hx h
/-- The weight of place r, times 2^80 and rounded up, for η = e/d. -/
def heavyN (a b : List ℕ) (e d v r : ℕ) : ℕ :=
  8184 * 2 ^ 80 * (d * 2 ^ 72 + e * (a.getD (clsN r) 0 * 2 ^ 32 + b.getD (clsN r) 0 * v)) / (8380417 * d * 2 ^ 72) + 1
/-- The check of an upper bound M/2^80 on the weight of low places with hints. -/
def heavyCheck (a b : List ℕ) (e d v m M : ℕ) : Bool := let c₀ := 2 ^ 80 * (d + 3 * e) / (8380417 * d) + 1
  Nat.blt 0 d && (fits 184 (m + 1) 80 (mass c₀ (heavyN a b e d v) 1024) 1536 (2 ^ 91) &&
    Nat.ble (table true 184 (m + 1) 80 (pack 184 c₀ binN (heavyN a b e d v) 1024) 1536 % (2 ^ 184 - 1)) M)
theorem heavy_le {a b : List ℕ} {e d v m M : ℕ} (hm : 931 ≤ m) (h : heavyCheck a b e d v m M = true) :
    heavy (fun r => a.getD (cls r) 0 / 2 ^ 40) (fun r => b.getD (cls r) 0 / 2 ^ 72) (e / d) v m ≤ M / 2 ^ 80 := by
  rw [heavyCheck, Bool.and_eq_true, Nat.blt_eq] at h
  have d0 : (0 : ℝ) < d := by exact_mod_cast h.1
  refine sum_le (gen_nonneg (fun _ => by positivity) (by positivity)) (holds_gen (by omega) ?_ fun r hr => ?_) h.2
  · refine le_trans (le_of_eq ?_) (le_div_succ _ (by have := h.1; positivity))
    simp only [q]; push_cast; field_simp; norm_num
  · refine le_trans (le_of_eq ?_) (le_div_succ _ (by have := h.1; positivity))
    have c : cls (r : ZMod 1024) = clsN r := by rw [cls, ZMod.val_natCast_of_lt hr, clsN]
    simp only [q, c]; push_cast; field_simp; ring
theorem high_le {m M : ℕ} (hm : 931 ≤ m) (h : heavyCheck [] [] 0 1 0 m M = true) : cum (gen 1 1 ^ 1536) m ≤ M / 2 ^ 80 := by
  have := heavy_le hm h
  simp only [heavy, Nat.cast_zero, zero_div, zero_mul, mul_zero, add_zero] at this
  exact this
end MoulinMajority.Live.Hints.Tables
