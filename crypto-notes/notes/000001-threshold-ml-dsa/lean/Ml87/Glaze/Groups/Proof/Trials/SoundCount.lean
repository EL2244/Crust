import Ml87.Glaze.Groups.Statement.Trials
import Ml87.Glaze.Joined.Proof.Trials.SoundWave
import Ml87.Glaze.Joined.Proof.Trials.SoundSpace
-- A copy of `Ml87.Glaze.Joined.Proof.Trials.SoundCount` for keys on small groups.
/-! # The multiples of a direction that have small residues -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Gauss Classical Real
open Finset hiding image
open scoped ENNReal
variable (x : Fin 257 → Score)

/-- The centred residues of `k x`, their squared length, and the multiples `k` whose length is at most `R = 4.1 · 10¹¹`. -/
def res (k : ℤ) (t : Fin 257) : ℤ := (k * x t).valMinAbs
def len (k : ℤ) : ℤ := ∑ t, res x k t ^ 2
def near : Set ℤ := {k | len x k ≤ 410000000000 ^ 2}
theorem cast_res (k : ℤ) (t : Fin 257) : (res x k t : Score) = k * x t := ZMod.coe_valMinAbs _
theorem sq_le_len (k : ℤ) (t : Fin 257) : res x k t ^ 2 ≤ len x k := single_le_sum (f := fun t => res x k t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)
variable {x}
theorem len_le {k : ℤ} (v : Fin 257 → ℤ) (h : ∀ t, (v t : Score) = k * x t) : len x k ≤ ∑ t, v t ^ 2 := sum_le_sum fun t _ => by
  have := ZMod.natAbs_min_of_le_div_two prime _ _ ((cast_res x k t).trans (h t).symm) (ZMod.natAbs_valMinAbs_le _)
  rw [sq_le_sq, Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast this
theorem len_sub {k k' : ℤ} (h : k ∈ near x) (h' : k' ∈ near x) : len x (k - k') ≤ 4 * 410000000000 ^ 2 := by
  refine (len_le (fun t => res x k t - res x k' t) fun t => by push_cast [cast_res]; ring).trans ?_
  have : ∑ t, (res x k t - res x k' t) ^ 2 ≤ ∑ t, (2 * res x k t ^ 2 + 2 * res x k' t ^ 2) :=
    sum_le_sum fun t _ => by nlinarith [sq_nonneg (res x k t + res x k' t)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
  linarith [show ∑ t, res x k t ^ 2 ≤ _ from h, show ∑ t, res x k' t ^ 2 ≤ _ from h']

/-- Two multiples with one label differ by a multiple of the least denominator. -/
theorem one_label {d k o : ℤ} (h0 : 0 < d) (hd : len x d ≤ 4 * 410000000000 ^ 2) (least : ∀ e, 0 < e → e < d → 4 * 410000000000 ^ 2 < len x e)
    (h : ∀ t, k * res x d t - d * res x k t = o * res x d t - d * res x o t) :
    k = o + d * ((k - o) / d) ∧ ∀ t, res x k t = res x o t + (k - o) / d * res x d t := by
  have e := Int.emod_add_mul_ediv (k - o) d
  have e0 := Int.emod_nonneg (k - o) h0.ne'
  have e1 := Int.emod_lt_of_pos (k - o) h0
  generalize (k - o) / d = q at *
  generalize (k - o) % d = r at *
  have v (t) : d * (res x k t - res x o t - q * res x d t) = r * res x d t := by linear_combination -h t - res x d t * e
  obtain rfl | hr := e0.eq_or_lt
  · exact ⟨by linarith, fun t => by have := v t; rw [zero_mul, mul_eq_zero] at this; omega⟩
  have a := (least r hr e1).trans_le (len_le (fun t => res x k t - res x o t - q * res x d t) fun t => by
    push_cast [cast_res, show r = k - o - d * q by linarith]; ring)
  have b : d ^ 2 * ∑ t, (res x k t - res x o t - q * res x d t) ^ 2 = r ^ 2 * len x d := by
    simp only [len, mul_sum, ← mul_pow, v]
  have c : r ^ 2 * len x d ≤ d ^ 2 * (4 * 410000000000 ^ 2) :=
    mul_le_mul (by gcongr) hd (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  exact absurd (mul_lt_mul_of_pos_left a (pow_pos h0 2)) (not_lt.2 (b ▸ c))

/-- The squared length along a line. -/
theorem line_le (c v : Fin 257 → ℝ) (hv : 0 < ∑ t, v t ^ 2) : ∃ u : ℝ, ∀ q : ℝ, (∑ t, v t ^ 2) * (q - u) ^ 2 ≤ ∑ t, (c t + q * v t) ^ 2 := by
  refine ⟨-(∑ t, c t * v t) / ∑ t, v t ^ 2, fun q => ?_⟩
  have e : ∑ t, (c t + q * v t) ^ 2 = ∑ t, c t ^ 2 + 2 * q * ∑ t, c t * v t + q ^ 2 * ∑ t, v t ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring
  have := sum_mul_sq_le_sq_mul_sq univ c v
  rw [e]
  generalize ∑ t, v t ^ 2 = V at *
  generalize ∑ t, c t * v t = a at *
  rw [show V * (q - -a / V) ^ 2 = a ^ 2 / V + 2 * q * a + q ^ 2 * V by field_simp; ring]
  linarith [(div_le_iff₀ hv).2 this]

/-- The weight of a multiple at the width `r`. -/
def weight (x : Fin 257 → Score) (r : ℝ) (k : ℤ) : ℝ≥0∞ := .ofReal (exp (-(len x k : ℝ) / (2 * r ^ 2)))
/-- The weights of the near multiples cost `S` for each label, and labels lie `D` apart. -/
def Spaced (x : Fin 257 → Score) (r S : ℝ) (D : ℕ) : Prop := ∀ h : ℤ → ℝ≥0∞, (∀ k, h k ≤ 1) → (∀ k k', |k| ≤ |k'| → h k' ≤ h k) →
  ∑' k : near x, h k * weight x r k ≤ .ofReal S * (1 + (∑' k, h k) / D)

/-- First case. No small denominator has small residues. -/
theorem spaced_far {r : ℝ} (h : ∀ e, 0 < e → e < 7 → 4 * 410000000000 ^ 2 < len x e) : Spaced x r 1 7 := by
  refine fun _ => tsum_labels _ id _ (by norm_num) (fun k a k' b n => not_lt.1 fun l => ?_) fun o a => ?_
  · rcases lt_or_gt_of_ne n with n | n
    · exact (h _ (sub_pos.2 n) (by grind)).not_ge (len_sub b a)
    · exact (h _ (sub_pos.2 n) (by grind)).not_ge (len_sub a b)
  · rw [tsum_eq_single ⟨o, a, rfl⟩ fun k n => absurd (Subtype.ext k.2.2) n]
    exact ENNReal.ofReal_le_ofReal (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (Int.cast_nonneg (sum_nonneg fun _ _ => sq_nonneg _))) (by positivity)))

/-- Second case. The least denominator `d` with small residues has residues of length `X`. -/
theorem spaced_near {r X : ℝ} {d : ℤ} (hr : 0 < r) (h0 : 0 < d) (h6 : d < 7) (hd : len x d ≤ 4 * 410000000000 ^ 2)
    (least : ∀ e, 0 < e → e < d → 4 * 410000000000 ^ 2 < len x e) (X0 : 0 < X) (hX : X ^ 2 = len x d) :
    Spaced x r (1 + r / X * √(2 * π)) ⌈11556570255361 / X⌉₊ := by
  refine fun _ => tsum_labels _ (fun k t => k * res x d t - d * res x k t) _ (Nat.ceil_pos.2 (by positivity)) (fun k a k' b n => ?_) fun o a => ?_
  · obtain ⟨t, n⟩ := Function.ne_iff.1 n
    have p : (prime : ℤ) ≤ |(k - k') * res x d t - d * (res x k t - res x k' t)| := by
      refine Int.le_of_dvd (abs_pos.2 fun e => n (by linear_combination e)) ((dvd_abs ..).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 ?_))
      push_cast [cast_res]; ring
    have c : |res x k t| ≤ 410000000000 := abs_le_of_sq_le_sq' ((sq_le_len x k t).trans a) (by norm_num) |> abs_le.2
    have c' : |res x k' t| ≤ 410000000000 := abs_le_of_sq_le_sq' ((sq_le_len x k' t).trans b) (by norm_num) |> abs_le.2
    have q : 11556570255361 ≤ |k - k'| * |res x d t| := by
      have := abs_sub ((k - k') * res x d t) (d * (res x k t - res x k' t))
      rw [abs_mul, abs_mul, abs_of_pos h0] at this
      have m := mul_le_mul (show d ≤ 6 by omega) ((abs_sub ..).trans (add_le_add c c')) (abs_nonneg _) (by norm_num)
      norm_num [prime] at p m; linarith
    have y : |(res x d t : ℝ)| ≤ X := abs_le_of_sq_le_sq (by rw [hX]; exact_mod_cast sq_le_len x d t) X0.le
    rw [Int.abs_eq_natAbs (k - k'), Nat.cast_le, Nat.ceil_le, div_le_iff₀ X0, Nat.cast_natAbs]
    exact le_trans (by exact_mod_cast q) (mul_le_mul_of_nonneg_left y (Int.cast_nonneg (abs_nonneg _)))
  · have e : ∑ t, (res x d t : ℝ) ^ 2 = X ^ 2 := by rw [hX, len]; push_cast; rfl
    obtain ⟨u, hu⟩ := line_le (fun t => res x o t) (fun t => res x d t) (by rw [e]; positivity)
    have l (k : {k // k ∈ near x ∧ (fun t => k * res x d t - d * res x k t) = fun t => o * res x d t - d * res x o t}) :=
      one_label h0 hd least (congrFun k.2.2)
    refine le_trans ?_ ((tsum_weights (div_pos hr X0).ne' u).trans_le (ENNReal.ofReal_le_ofReal (theta_le_add (div_pos hr X0) u)))
    refine le_trans ?_
      (ENNReal.tsum_comp_le_tsum_of_injective (f := fun k => (k.1 - o) / d) (fun a b n => Subtype.ext (by rw [(l a).1, (l b).1]; exact congrArg _ (congrArg _ n))) _)
    refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    have := hu ((k.1 - o) / d : ℤ)
    rw [e] at this
    rw [len, div_le_div_iff₀ (by positivity) (by positivity), div_pow]
    simp only [(l k).2]
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg r)]

/-- One of the two cases holds for a direction that is not short. -/
theorem spaced (hx : ¬ Brief x) {r : ℝ} (hr : 0 < r) : Spaced x r 1 7 ∨
    ∃ X : ℝ, 4059134 ≤ X ∧ X ≤ 820000000000 ∧ Spaced x r (1 + r / X * √(2 * π)) ⌈11556570255361 / X⌉₊ := by
  by_cases h : ∃ e, (0 < e ∧ e < 7) ∧ len x e ≤ 4 * 410000000000 ^ 2
  · obtain ⟨d, ⟨⟨h0, h6⟩, hd⟩, least⟩ := Int.exists_least_of_bdd ⟨0, fun z h => h.1.1.le⟩ h
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
    have p : (prime : ℤ) ≤ len x n := not_lt.1 fun l => hx ⟨n, ⟨by omega, by omega⟩, by simpa [len, res, numerators] using l⟩
    have p' : (4059134 : ℝ) ^ 2 ≤ len x n := by exact_mod_cast le_trans (by norm_num [prime]) p
    have a := le_sqrt_of_sq_le p'
    refine .inr ⟨√(len x n), a, sqrt_le_iff.2 ⟨by norm_num, by exact_mod_cast hd.trans_eq (by norm_num)⟩,
      spaced_near hr h0 h6 hd (fun e e0 e1 => not_le.1 fun l => (least e ⟨⟨e0, by omega⟩, l⟩).not_gt e1) (by linarith) (sq_sqrt (le_trans (by norm_num) p'))⟩
  · exact .inl (spaced_far fun e e0 e1 => not_le.1 fun l => h ⟨e, ⟨e0, e1⟩, l⟩)

end Glaze.Game.Joined.Trials
