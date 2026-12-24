import Graupel.Proof.RangeBase
noncomputable section
namespace Graupel.Reshare.Range
open Classical Finset Function
open Common (mean)
open scoped ENNReal
variable {Q : ℕ}

def Least (v : ZMod Q) (d : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ 255 ∧ Under (2 ^ 86) ((d : ZMod Q) * v) ∧ ∀ g : ℕ, 1 ≤ g → g < d → ¬ Under (2 ^ 86) ((g : ZMod Q) * v)

theorem Least.dvd (hQ : 2 ^ 115 ≤ Q) {v : ZMod Q} {d : ℕ} (h : Least v d) {u : ℤ} (hu : |u| ≤ 2 ^ 14)
    (hs : Under (2 ^ 106) ((u : ZMod Q) * v)) : (d : ℤ) ∣ u := by
  have : NeZero Q := ⟨by intro h0; rw [h0] at hQ; norm_num at hQ⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective v
  obtain ⟨e, he, hev⟩ := under_iff.1 h3
  obtain ⟨s, hs1, hsv⟩ := under_iff.1 hs
  obtain ⟨j, hj⟩ : (Q : ℤ) ∣ d * a - e := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by push_cast; exact hev)
  obtain ⟨t, ht⟩ : (Q : ℤ) ∣ u * a - s := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by push_cast; exact hsv)
  have hQ' : (2 : ℤ) ^ 115 ≤ Q := by exact_mod_cast hQ
  have key : u * j - d * t = 0 := by
    have e1 : (Q : ℤ) * (u * j - d * t) = d * s - u * e := by linear_combination -u * hj + d * ht
    have b1 : |(d : ℤ) * s| ≤ 255 * 2 ^ 106 := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
      exact mul_le_mul (by exact_mod_cast h2) (by exact_mod_cast hs1.le) (abs_nonneg _) (by norm_num)
    have b2 : |u * e| ≤ 2 ^ 14 * 2 ^ 86 := by
      rw [abs_mul]; exact mul_le_mul hu (by exact_mod_cast he.le) (abs_nonneg _) (by norm_num)
    have b3 : |(Q : ℤ) * (u * j - d * t)| < Q := by
      rw [e1]; refine lt_of_le_of_lt (abs_sub _ _) (lt_of_lt_of_le ?_ hQ'); linarith
    exact Int.eq_zero_of_abs_lt_dvd (dvd_mul_right _ _) b3 |> fun h0 => (mul_eq_zero.1 h0).resolve_left (by omega)
  have hg : Int.gcd d j = 1 := by
    have hpos : 0 < Int.gcd d j := Int.gcd_pos_of_ne_zero_left _ (by omega)
    obtain ⟨d', hd'⟩ : Int.gcd d j ∣ d := by exact_mod_cast Int.gcd_dvd_left (d : ℤ) j
    obtain ⟨j', hj'⟩ := Int.gcd_dvd_right (d : ℤ) j
    set g := Int.gcd d j
    by_contra hne
    have hd1 : 1 ≤ d' := Nat.pos_of_ne_zero (by rintro rfl; omega)
    refine h4 d' hd1 (by nlinarith [show 2 ≤ g by omega]) (under_iff.2 ⟨d' * a - Q * j', ?_, by simp⟩)
    have e2 : e = g * (d' * a - Q * j') := by
      have : (d : ℤ) = g * d' := by exact_mod_cast hd'
      rw [this, hj'] at hj; linear_combination -hj
    refine lt_of_le_of_lt ?_ he
    rw [e2, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by rw [abs_of_nonneg (Int.natCast_nonneg g)]; exact_mod_cast hpos)
  exact Int.dvd_of_dvd_mul_left_of_gcd_one ⟨t, by linear_combination key⟩ hg

def table (L : ℕ) : ℕ := [0, 281474976710656, 140737488355328, 94557999988736, 70368744177664, 57174604644352, 47278999994368, 40681930227712,
  35184372088832, 31885837205504, 28587302322176, 26388279066624, 24189255811072, 21990232555520, 20890720927744,
  19791209299968, 17592186044416, 17592186044416, 16492674416640, 15393162788864, 14293651161088, 14293651161088,
  13194139533312, 13194139533312, 12094627905536, 12094627905536, 10995116277760, 10995116277760, 10995116277760,
  9895604649984, 9895604649984, 9895604649984, 8796093022208, 8864812498944, 8796093022208, 8796093022208,
  8796093022208, 7696581394432, 7696581394432, 7696581394432, 7696581394432, 7696581394432, 7696581394432,
  6597069766656, 6597069766656, 6648609374208, 6597069766656, 6597069766656, 6597069766656, 6597069766656,
  6597069766656, 6597069766656, 5497558138880, 5497558138880, 5540507811840, 5497558138880, 5497558138880,
  5497558138880, 5497558138880, 5497558138880, 5497558138880, 5497558138880, 5497558138880, 5497558138880,
  4398046511104].getD L 0
theorem table_one : table 1 = 2 ^ 48 := by decide +kernel
theorem table_step : ∀ L ∈ range 65, ∀ m ∈ range 256, 2 ≤ m →
    table L * (255 / m + 1) ≤ if L * m ≤ 64 then table (L * m) * 256 else 65 * 2 ^ 44 := by decide +kernel
def bound (L : ℕ) : ℝ≥0∞ := table L / 2 ^ 48
theorem bound_one : bound 1 = 1 := by
  rw [bound, table_one, Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_self (by simp) (by simp)]
theorem bound_step {L m : ℕ} (hL : L ≤ 64) (hm : 2 ≤ m) (hm' : m ≤ 255) :
    bound L * (((255 / m + 1 : ℕ) : ℝ≥0∞) / 256) ≤ if L * m ≤ 64 then bound (L * m) else 65 / 4096 := by
  have h := table_step L (mem_range.2 (by omega)) m (mem_range.2 (by omega)) hm
  have e : bound L * (((255 / m + 1 : ℕ) : ℝ≥0∞) / 256) = ((table L * (255 / m + 1) : ℕ) : ℝ≥0∞) / (2 ^ 48 * 256) := by
    rw [bound, Nat.cast_mul, ENNReal.mul_div_mul_comm (by simp) (by simp)]
  rw [e]
  split_ifs at h ⊢
  · refine (ENNReal.div_le_div_right (Nat.cast_le.2 h) _).trans (le_of_eq ?_)
    rw [bound, Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_mul_right _ _ (by simp) (by simp)]
  · refine (ENNReal.div_le_div_right (Nat.cast_le.2 h) _).trans (le_of_eq ?_)
    rw [show ((2 : ℝ≥0∞) ^ 48 * 256) = 4096 * 2 ^ 44 by norm_num, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_ofNat, ENNReal.mul_div_mul_right _ _ (by simp) (by simp)]

end Graupel.Reshare.Range
