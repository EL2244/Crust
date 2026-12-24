import Rime.Proof.Lemmas.Sampler.SDefs

open scoped BigOperators Nat
open PowerSeries

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

theorem eS_eq_rescale (a : ℝ) : eS a = rescale a (exp ℝ) := by
  ext n
  rw [eS, coeff_mk, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

theorem eS_mul (a b : ℝ) : eS a * eS b = eS (a + b) := by
  rw [eS_eq_rescale, eS_eq_rescale, eS_eq_rescale, exp_mul_exp_eq_exp_add]

theorem eS_zero : eS 0 = 1 := by
  ext n
  rw [eS, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [if_neg h.ne', zero_pow h.ne']; simp

theorem coeff_eS (a : ℝ) (n : ℕ) : coeff n (eS a) = a ^ n / (n ! : ℝ) := by rw [eS, coeff_mk]

theorem coeff_absS (f : PowerSeries ℝ) (n : ℕ) : coeff n (absS f) = |coeff n f| := by rw [absS, coeff_mk]

theorem absS_neg (f : PowerSeries ℝ) : absS (-f) = absS f := by
  ext n; rw [coeff_absS, coeff_absS, map_neg, abs_neg]

theorem abs_coeff_eS_mul_le (a : ℝ) (G : PowerSeries ℝ) (n : ℕ) :
    |coeff n (eS a * G)| ≤ coeff n (eS |a| * absS G) := by
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [coeff_eS, coeff_eS, coeff_absS, abs_mul, abs_div, abs_pow, Nat.abs_cast]

theorem coeff_eS_absS_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (G : PowerSeries ℝ) (n : ℕ) :
    coeff n (eS a * absS G) ≤ coeff n (eS b * absS G) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [coeff_eS, coeff_eS, coeff_absS]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ ha hab _

theorem coeff_eS_absS_nonneg {a : ℝ} (ha : 0 ≤ a) (G : PowerSeries ℝ) (n : ℕ) :
    0 ≤ coeff n (eS a * absS G) := by
  rw [coeff_mul]
  refine Finset.sum_nonneg fun p _ => ?_
  rw [coeff_eS, coeff_absS]
  positivity

theorem dvd_sub_shift_iff (l : ℕ) (u s g : ℤ) :
    (2 : ℤ) ^ l ∣ u - (s + 2 ^ l * g) ↔ (2 : ℤ) ^ l ∣ u - s := by
  have h : u - (s + 2 ^ l * g) = (u - s) - 2 ^ l * g := by ring
  rw [h]
  constructor
  · intro hd
    have := dvd_add hd (dvd_mul_right ((2 : ℤ) ^ l) g)
    simpa using this
  · intro hd
    exact dvd_sub hd (dvd_mul_right _ _)

theorem ES_add (m : List ℕ) (l : ℕ) (s g : ℤ) : ES m l (s + 2 ^ l * g) = ES m l s := by
  unfold ES
  congr 2
  funext u
  rw [if_congr (dvd_sub_shift_iff l u s g) rfl rfl]

theorem chiD_mul (D : ℕ) (q : ℤ) : chiD D (2 ^ D * q) = if (2 : ℤ) ∣ q then 1 else -1 := by
  unfold chiD
  have h2 : ((2 : ℤ) ^ (D + 1) ∣ 2 ^ D * q) ↔ (2 : ℤ) ∣ q := by
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero D two_ne_zero)]
  by_cases hq : (2 : ℤ) ∣ q
  · rw [if_pos (h2.2 hq), if_pos hq]
  · rw [if_neg (fun h => hq (h2.1 h)), if_pos (dvd_mul_right _ _), if_neg hq]

theorem chiD_of_not_dvd (D : ℕ) {n : ℤ} (h : ¬ (2 : ℤ) ^ D ∣ n) : chiD D n = 0 := by
  unfold chiD
  have h1 : ¬ (2 : ℤ) ^ (D + 1) ∣ n := fun hd => h ((pow_dvd_pow 2 (Nat.le_succ D)).trans hd)
  rw [if_neg h1, if_neg h]

theorem chiD_sub_pow (D : ℕ) (n : ℤ) : chiD D (n - 2 ^ D) = - chiD D n := by
  by_cases hn : (2 : ℤ) ^ D ∣ n
  · obtain ⟨q, rfl⟩ := hn
    have : (2 : ℤ) ^ D * q - 2 ^ D = 2 ^ D * (q - 1) := by ring
    rw [this, chiD_mul, chiD_mul]
    by_cases hq : (2 : ℤ) ∣ q
    · have : ¬ (2 : ℤ) ∣ q - 1 := by
        intro h; have h3 := dvd_sub hq h; rw [sub_sub_cancel] at h3; norm_num at h3
      rw [if_neg this, if_pos hq]
    · have : (2 : ℤ) ∣ q - 1 := by omega
      rw [if_pos this, if_neg hq]; norm_num
  · have h' : ¬ (2 : ℤ) ^ D ∣ n - 2 ^ D := by
      intro hd; apply hn; have := dvd_add hd (dvd_refl ((2 : ℤ) ^ D)); simpa using this
    rw [chiD_of_not_dvd D hn, chiD_of_not_dvd D h', neg_zero]

theorem chiD_pow_mul (b D : ℕ) (x : ℤ) : chiD (b + D) (2 ^ b * x) = chiD D x := by
  by_cases hx : (2 : ℤ) ^ D ∣ x
  · obtain ⟨q, rfl⟩ := hx
    rw [← mul_assoc, ← pow_add, chiD_mul, chiD_mul]
  · have h' : ¬ (2 : ℤ) ^ (b + D) ∣ 2 ^ b * x := by
      rw [pow_add]; rwa [mul_dvd_mul_iff_left (pow_ne_zero b two_ne_zero)]
    rw [chiD_of_not_dvd _ h', chiD_of_not_dvd _ hx]

theorem chiD_of_not_dvd_low (b D : ℕ) {n : ℤ} (h : ¬ (2 : ℤ) ^ b ∣ n) : chiD (b + D) n = 0 :=
  chiD_of_not_dvd _ fun hd => h ((pow_dvd_pow 2 (Nat.le_add_right b D)).trans hd)

theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (a : ℕ) (f : ℕ → M) :
    ∀ n : ℕ, ∑ s ∈ Finset.range (a * n), f s = ∑ t ∈ Finset.range n, ∑ r ∈ Finset.range a, f (a * t + r)
  | 0 => by simp
  | n + 1 => by
    rw [mul_add, mul_one, Finset.sum_range_add, sum_range_mul_split a f n, Finset.sum_range_succ]

theorem sum_antiperiodic_zero (g : ℤ → ℝ) (k : ℕ) (hg : ∀ s, g (s + 2 ^ k) = - g s) :
    ∀ j, k < j → ∑ s ∈ Finset.range (2 ^ j), g (s : ℤ) = 0 := by
  have hper : ∀ (i : ℕ) (s : ℤ), g (s + 2 ^ k * (2 * (i : ℤ))) = g s := by
    intro i s
    induction i generalizing s with
    | zero => simp
    | succ i ih =>
      have : s + 2 ^ k * (2 * ((i : ℤ) + 1)) = (s + 2 ^ k * (2 * i) + 2 ^ k) + 2 ^ k := by ring
      push_cast; rw [this, hg, hg, neg_neg, ih]
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · rw [ih h]
      have : ∀ x ∈ Finset.range (2 ^ j), g ((2 ^ j + x : ℕ) : ℤ) = g (x : ℤ) := by
        intro x _
        obtain ⟨i, hi⟩ : ∃ i, j = k + 1 + i := ⟨j - (k + 1), by omega⟩
        have : ((2 ^ j + x : ℕ) : ℤ) = (x : ℤ) + 2 ^ k * (2 * ((2 ^ i : ℕ) : ℤ)) := by
          subst hi; push_cast; ring
        rw [this, hper (2 ^ i)]
      rw [Finset.sum_congr rfl this, ih h]; simp
    · subst h
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ => ?_
      have : ((2 ^ k + x : ℕ) : ℤ) = (x : ℤ) + 2 ^ k := by push_cast; ring
      rw [this, hg]; ring

theorem sum_shift_periodic (H : ℤ → ℝ) (N : ℕ) (hH : ∀ σ, H (σ + N) = H σ) (c : ℤ) :
    ∑ t ∈ Finset.range N, H ((t : ℤ) + c) = ∑ t ∈ Finset.range N, H (t : ℤ) := by
  have step : ∀ c : ℤ, ∑ t ∈ Finset.range N, H ((t : ℤ) + (c + 1)) = ∑ t ∈ Finset.range N, H ((t : ℤ) + c) := by
    intro c
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h1 : ∀ i ∈ Finset.range M, H (((i : ℕ) : ℤ) + (c + 1)) = H (((i + 1 : ℕ) : ℤ) + c) := by
      intro i _; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl h1]
    have h2 : H (((M : ℕ) : ℤ) + (c + 1)) = H (((0 : ℕ) : ℤ) + c) := by
      have e1 : ((M : ℕ) : ℤ) + (c + 1) = c + ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      have e2 : ((0 : ℕ) : ℤ) + c = c := by simp
      rw [e1, e2, hH]
    rw [h2]
  induction c using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at this
    rw [← this]; exact ih

end Rime.Lemmas.Sampler.S
