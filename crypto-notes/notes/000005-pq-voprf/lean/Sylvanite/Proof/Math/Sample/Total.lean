import Sylvanite.Spec.Math.Sample.Total
import Sylvanite.Proof.Math.Sample.CosetVec
import Sylvanite.Proof.Math.Privacy.Core
/-!
Distances of the `gauss` and `coset` sampler calls from their ideal laws, in units of 2^-116, and the fraction that
approximates `a / p - round (a / p)`.
-/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample

/-- Distance of one `coset` call from the ideal law, in units of 2^-116. -/
def cosetUnits (l : Ladder) (n : ℕ) : ℕ := gaussUnits l n + 26 * n

theorem gauss_err_le {m : ℕ} (hm : m ≤ 2 ^ 17) :
    (m : ℝ≥0∞) / 2 ^ 116 + overflow (m + 1) ≤ ((m + 1 : ℕ) : ℝ≥0∞) / 2 ^ 116 := by
  rw [Nat.cast_add, ENNReal.add_div, Nat.cast_one]
  gcongr
  refine (overflow_le (by omega)).trans ?_
  gcongr <;> norm_num

theorem gauss_units {l : Ladder} {n W : ℕ} (h : gaussOk l n = true) (hW : gaussWords l n ≤ W) :
    Close (gaussUnits l n / 2 ^ 116) ((words W).map fun c => toFn n (gauss l n c))
      (dGaussVec (fun _ : Fin n => width l) 0) := by
  simp only [gaussOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (gauss_close h.1 h.2 hW).mono (gauss_err_le h.2)

theorem cosetErr_le {κ : ℕ} (hκ : κ ≤ 60) {S : ℝ} (h0 : 0 < S) (hS : 2 ^ 111 ≤ S ^ 2) :
    cosetErr κ S (1 / 2 ^ 128) ≤ 26 / 2 ^ 116 := by
  have h1 : (14142 / 10000 * 2 ^ 55 : ℝ) ≤ S := by
    refine le_of_sq_le_sq (le_trans (by norm_num) hS) h0.le
  have h2 : Real.pi / (4 * S ^ 2) ≤ 3.1416 / (4 * 2 ^ 111) := by
    gcongr; exact Real.pi_lt_d4.le
  have h3 : (2 : ℝ) ^ κ ≤ 2 ^ 60 := pow_le_pow_right₀ one_le_two hκ
  have h4 : 4 * (1 / 2 ^ 64 + 2 ^ κ * (1 / 2 ^ 128)) / S ≤
      4 * (1 / 2 ^ 64 + 2 ^ 60 * (1 / 2 ^ 128)) / (14142 / 10000 * 2 ^ 55 : ℝ) := by gcongr
  unfold cosetErr
  refine (add_le_add (add_le_add h2 h4) le_rfl).trans (by norm_num)

/-- The integers `k` that `coset` returns, for real centres `c` within 2^-128 of the fractions
given: after a uniform choice of offsets `i`, `k + c` is Gaussian about `1/2 - i / 2^κ`. -/
theorem coset_units {l : Ladder} {κ n W : ℕ} (h : cosetOk l κ n = true) (hW : cosetWords l n ≤ W)
    (ct : Fin n → ℕ) {c : Fin n → ℝ} (hc : ∀ j, |c j - centred (ct j)| ≤ 1 / 2 ^ 128) :
    Close (cosetUnits l n / 2 ^ 116) ((words W).map fun w => toFn n (coset l κ (List.ofFn ct) w))
      ((PMF.uniformOfFintype (Fin n → Fin (2 ^ κ))).bind fun i =>
        dGaussVec (fun _ => width l / 2 ^ κ) fun j => 1 / 2 - (i j : ℕ) / 2 ^ κ - c j) := by
  simp only [cosetOk, gaussOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, hn⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hw := width_pos hl
  have hW0 : (0 : ℝ) < l.W := by exact_mod_cast (by omega : 0 < l.W)
  have hsq : (2143 * l.W : ℝ) ≤ width l ^ 2 := by nlinarith [(width_sq_bounds hl).1]
  have h3' : (2 : ℝ) ^ 111 ≤ width l ^ 2 := le_trans (by exact_mod_cast h3) hsq
  have h4' : (6 * 2 ^ κ : ℝ) ≤ width l := by
    refine le_of_sq_le_sq (le_trans ?_ hsq) hw.le
    rw [mul_pow, ← pow_mul, mul_comm κ 2, pow_mul]
    norm_num; exact_mod_cast h4
  rw [← piPMF_cosetIdeal κ (by positivity)]
  refine (coset_close hl h1 (by omega) hn hW h4' ct hc).mono ?_
  rw [cosetUnits, Nat.cast_add, ENNReal.add_div]
  refine add_le_add (gauss_err_le hn) ?_
  rw [Nat.cast_mul, mul_comm _ (n : ℝ≥0∞), mul_div_assoc]
  gcongr
  refine (ENNReal.ofReal_le_ofReal (cosetErr_le h2 hw h3')).trans ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

/-- The fraction `floor (2^128 (a mod p) / p)`, centred, is within 2^-128 of `a / p - round (a / p)`. -/
theorem centred_frac (a : ℤ) {p : ℕ} (hp : 0 < p) :
    |((a : ℝ) / p - round ((a : ℝ) / p)) - centred (2 ^ 128 * (a % p).toNat / p)| ≤ 1 / 2 ^ 128 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  obtain ⟨r, hr⟩ : ∃ r : ℕ, a % p = r := ⟨_, (Int.toNat_of_nonneg (Int.emod_nonneg a hpz.ne')).symm⟩
  have hrp : r < p := by have := Int.emod_lt_of_pos a hpz; omega
  have ha : (a : ℝ) / p = r / p + (a / p : ℤ) := by
    have : a = r + p * (a / p) := by rw [← hr]; exact (Int.emod_add_mul_ediv a p).symm
    have h : (a : ℝ) = r + p * (a / p : ℤ) := by exact_mod_cast this
    field_simp; linarith
  have hb : round ((r : ℝ) / p) = (2 ^ 128 * r / p / 2 ^ 127 : ℕ) := by
    rw [Nat.div_div_eq_div_mul, show 2 ^ 128 * r = 2 * r * 2 ^ 127 by ring,
      Nat.mul_div_mul_right _ _ (by positivity), round_eq, Int.floor_eq_iff]
    have hrp' : (r : ℝ) < p := by exact_mod_cast hrp
    have hx : 0 ≤ (r : ℝ) / p := by positivity
    have hx1 : (r : ℝ) / p < 1 := (div_lt_one hp').2 hrp'
    rcases lt_or_ge (2 * r) p with h | h
    · have : (r : ℝ) / p < 1 / 2 := by
        rw [div_lt_iff₀ hp']; have : (2 * r : ℝ) < p := by exact_mod_cast h
        linarith
      rw [Nat.div_eq_of_lt h]; constructor <;> push_cast <;> linarith
    · have : 1 / 2 ≤ (r : ℝ) / p := by
        rw [le_div_iff₀ hp']; have : (p : ℝ) ≤ 2 * r := by exact_mod_cast h
        linarith
      rw [show 2 * r / p = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
      constructor <;> push_cast <;> linarith
  have h1 : ((2 ^ 128 * r / p : ℕ) : ℝ) ≤ 2 ^ 128 * (r / p) := by
    have := @Nat.cast_div_le ℝ _ _ _ (2 ^ 128 * r) p
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc] at this
  have h2 : 2 ^ 128 * ((r : ℝ) / p) < (2 ^ 128 * r / p : ℕ) + 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ hp']
    have := Nat.lt_mul_div_succ (2 ^ 128 * r) hp
    rw [mul_comm p] at this
    exact_mod_cast this
  rw [ha, round_add_intCast, hb, hr, Int.toNat_natCast, centred]
  generalize ((2 ^ 128 * r / p : ℕ)) = f at *
  generalize (r : ℝ) / p = x at *
  generalize f / 2 ^ 127 = g at *
  push_cast
  rw [abs_le]; constructor
  · have : (f : ℝ) / 2 ^ 128 ≤ x := by rw [div_le_iff₀ (by positivity)]; linarith
    have : (0 : ℝ) < 1 / 2 ^ 128 := by positivity
    linarith
  · have : x ≤ (f + 1) / 2 ^ 128 := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [add_div] at this; linarith

end Sylvanite.Sample
