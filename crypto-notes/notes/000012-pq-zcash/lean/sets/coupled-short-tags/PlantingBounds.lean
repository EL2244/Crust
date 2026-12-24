import Mathlib
/-! Tail recurrence for the learner, and the retry bounds. -/
open Finset Real
namespace PlantingBounds

/-- Tail recurrence, arithmetic part. p i = Pr[T_i < inf] (more than i asks), f i = E[X(T_i); T_i < inf].
M is an integer with M t >= N. -/
theorem tail_recurrence (N t : ℝ) (M j : ℕ) (ht : 0 < t) (htN : t ≤ N) (hM : N ≤ M * t) (f p : ℕ → ℝ)
    (f0 : ∀ i, 0 ≤ f i) (fN : f 0 ≤ N) (fp : ∀ i, f i ≤ N * p i) (anti : Antitone p)
    (drop : ∀ i, f (i+1) ≤ f i - t * p i) : p ((j+1) * M) ≤ exp (-j) := by
  have hN : 0 < N := by linarith
  have geo : ∀ i, f i ≤ N * exp (-(i * (t / N))) := by
    intro i
    induction i with
    | zero => simpa using fN
    | succ i ih =>
      have h1 : f (i+1) ≤ f i * (1 - t / N) := by
        have : f i * (t / N) ≤ t * p i := by
          rw [← mul_div_assoc, div_le_iff₀ hN]; nlinarith [fp i]
        linarith [drop i]
      have h2 : 1 - t / N ≤ exp (-(t / N)) := by linarith [add_one_le_exp (-(t / N))]
      have h3 : 0 ≤ 1 - t / N := by rw [sub_nonneg, div_le_one hN]; exact htN
      calc f (i+1) ≤ (N * exp (-(i * (t / N)))) * exp (-(t / N)) :=
            h1.trans (mul_le_mul ih h2 h3 (by positivity))
        _ = _ := by rw [mul_assoc, ← exp_add]; push_cast; ring_nf
  have tel : ∀ i m, f (i + m) + m * t * p (i + m) ≤ f i := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := drop (i + m)
      have h2 : p (i + (m+1)) ≤ p (i + m) := anti (by omega)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ (m + 1) * t)
      rw [← add_assoc] at *
      push_cast; linarith
  have e : (j+1) * M = j * M + M := by ring
  rw [e]
  have p0 : 0 ≤ p (j * M + M) := nonneg_of_mul_nonneg_right ((f0 _).trans (fp _)) hN
  have h1 := tel (j * M) M
  have h2 := geo (j * M)
  have h3 : exp (-(((j * M : ℕ) : ℝ) * (t / N))) ≤ exp (-j) := by
    rw [exp_le_exp, neg_le_neg_iff]; push_cast
    rw [mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [← mul_div_assoc, one_le_div hN]; exact hM
  have h4 := mul_le_mul_of_nonneg_left h3 hN.le
  have h5 := mul_le_mul_of_nonneg_right hM p0
  exact le_of_mul_le_mul_left (by linarith [f0 (j * M + M)]) hN

/-- retry inequality -/
theorem retry_bound (r : ℕ) {p' p : ℝ} (h0 : 0 ≤ p') (h : p' ≤ p) (h1 : p' ≤ 1) :
    r * p' / (1 + r * p) ≤ 1 - (1 - p') ^ r := by
  have key : ∀ r : ℕ, (1 - p') ^ r * (1 + r * p') ≤ 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hp : 0 ≤ (1 - p') ^ r := pow_nonneg (by linarith) r
      have : (1 - p') * (1 + (r + 1) * p') ≤ 1 + r * p' := by
        have : 0 ≤ ((r:ℝ) + 1) * (p' * p') := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_left this hp
      push_cast; rw [pow_succ, mul_assoc]; linarith
  have hr : (0:ℝ) ≤ r := by positivity
  calc r * p' / (1 + r * p) ≤ r * p' / (1 + r * p') := by gcongr
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith [key r]

/-- size-biased Jensen: E p/(1+rp) >= pb/(1+r ph), pb = E p, ph = E p^2 / pb -/
theorem retry_jensen {O : Type*} [Fintype O] (r : ℝ) (hr : 0 ≤ r) (q p : O → ℝ) (q0 : ∀ o, 0 ≤ q o)
    (p0 : ∀ o, 0 ≤ p o) (hb : 0 < ∑ o, q o * p o) :
    (∑ o, q o * p o) / (1 + r * ((∑ o, q o * p o ^ 2) / ∑ o, q o * p o))
      ≤ ∑ o, q o * (p o / (1 + r * p o)) := by
  set b := ∑ o, q o * p o with eb
  set s := ∑ o, q o * p o ^ 2 with es
  have hs : 0 ≤ s := sum_nonneg fun o _ => mul_nonneg (q0 o) (sq_nonneg _)
  set c := 1 + r * (s / b) with ec
  have hc : 0 < c := by positivity
  have tang : ∀ o, (2 / c - 1 / c^2) * (q o * p o) - r / c^2 * (q o * p o ^ 2)
      ≤ q o * (p o / (1 + r * p o)) := by
    intro o
    have hx : 0 < 1 + r * p o := by have := p0 o; positivity
    have h1 : 2 / c - (1 + r * p o) / c^2 ≤ 1 / (1 + r * p o) := by
      rw [← sub_nonneg]
      have : 1 / (1 + r * p o) - (2 / c - (1 + r * p o) / c^2)
        = (c - (1 + r * p o))^2 / ((1 + r * p o) * c^2) := by field_simp; ring
      rw [this]; positivity
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (q0 o) (p0 o))
    calc _ = q o * p o * (2 / c - (1 + r * p o) / c^2) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) (sum_le_sum fun o _ => tang o)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← eb, ← es]
  have : r * s = (c - 1) * b := by rw [ec]; field_simp; ring
  have h : r / c^2 * s = (c - 1) * b / c^2 := by rw [← this]; ring
  rw [h]; field_simp; ring

/-- Lemma 10(a): with threshold 1/(2q'), the probability of asking more than 512 q' N further
inputs is at most 2^-128. -/
theorem learner_tail (N q : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q) (f p : ℕ → ℝ) (f0 : ∀ i, 0 ≤ f i)
    (fN : f 0 ≤ N) (fp : ∀ i, f i ≤ N * p i) (anti : Antitone p)
    (drop : ∀ i, f (i+1) ≤ f i - 1 / (2 * (q:ℝ)) * p i) : p (512 * q * N) ≤ 1 / 2 ^ 128 := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (0:ℝ) < 2 * q := by linarith
  have ht : (0:ℝ) < 1 / (2 * (q:ℝ)) := div_pos one_pos hq2
  have htN : 1 / (2 * (q:ℝ)) ≤ N := by
    rw [div_le_iff₀ hq2]; nlinarith
  have hM : (N:ℝ) ≤ ((2 * q * N : ℕ) : ℝ) * (1 / (2 * (q:ℝ))) := by
    rw [mul_one_div, le_div_iff₀ hq2]; push_cast; nlinarith
  have h2 : exp (-1 : ℝ) ≤ 1 / 2 := by
    have e1 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    have e2 : exp (-1:ℝ) * exp 1 = 1 := by rw [← exp_add]; norm_num
    have e3 := mul_le_mul_of_nonneg_left e1 (exp_pos (-1:ℝ)).le
    linarith
  calc p (512 * q * N) = p ((255 + 1) * (2 * q * N)) := by congr 1; ring
    _ ≤ exp (-((255:ℕ):ℝ)) :=
        tail_recurrence (N:ℝ) (1 / (2 * (q:ℝ))) (2 * q * N) 255 ht htN hM f p f0 fN fp anti drop
    _ ≤ exp (-1) ^ 128 := by rw [← exp_nat_mul, exp_le_exp]; norm_num
    _ ≤ (1 / 2) ^ 128 := pow_le_pow_left₀ (exp_pos _).le h2 128
    _ = 1 / 2 ^ 128 := by norm_num

/-- Nonce search (Theorem 5): with n tries passing with probability p/2^g and r = n/2^g,
(r/2)·min(P1, P1²/(r P2)) ≤ r P1/(1 + r P2/P1) ≤ E[r p/(1+r p)] ≤ E[1 - (1 - p/2^g)^n]. -/
theorem nonce_search {O : Type*} [Fintype O] (q p : O → ℝ) (q0 : ∀ o, 0 ≤ q o)
    (hq : ∑ o, q o = 1) (p0 : ∀ o, 0 ≤ p o) (p1 : ∀ o, p o ≤ 1) (n g : ℕ) (r P1 P2 : ℝ)
    (hr : r = n / 2 ^ g) (h1 : P1 = ∑ o, q o * p o) (h2 : P2 = ∑ o, q o * p o ^ 2)
    (hP1 : 0 < P1) :
    r / 2 * min P1 (P1 ^ 2 / (r * P2)) ≤ r * P1 / (1 + r * P2 / P1) ∧
    r * P1 / (1 + r * P2 / P1) ≤ ∑ o, q o * (r * p o / (1 + r * p o)) ∧
    ∑ o, q o * (r * p o / (1 + r * p o)) ≤ ∑ o, q o * (1 - (1 - p o / 2 ^ g) ^ n) := by
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hP2 : 0 ≤ P2 := by
    rw [h2]; exact sum_nonneg fun o _ => mul_nonneg (q0 o) (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · have hm0 : 0 ≤ min P1 (P1 ^ 2 / (r * P2)) :=
      le_min hP1.le (div_nonneg (sq_nonneg _) (mul_nonneg hr0 hP2))
    have ha0 : 0 ≤ r * P2 / P1 := div_nonneg (mul_nonneg hr0 hP2) hP1.le
    rw [le_div_iff₀ (by linarith)]
    rcases le_or_gt (r * P2 / P1) 1 with ha | ha
    · calc r / 2 * min P1 (P1 ^ 2 / (r * P2)) * (1 + r * P2 / P1)
          ≤ r / 2 * P1 * (1 + r * P2 / P1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)) (by linarith)
        _ ≤ r / 2 * P1 * 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hP1.le)
        _ = r * P1 := by ring
    · have hrP : r * P2 ≠ 0 := by
        intro h; rw [h, zero_div] at ha; linarith
      have hr' : r ≠ 0 := left_ne_zero_of_mul hrP
      have hP2' : P2 ≠ 0 := right_ne_zero_of_mul hrP
      have hP1' : P1 ≠ 0 := hP1.ne'
      calc r / 2 * min P1 (P1 ^ 2 / (r * P2)) * (1 + r * P2 / P1)
          ≤ r / 2 * min P1 (P1 ^ 2 / (r * P2)) * (2 * (r * P2 / P1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hm0)
        _ ≤ r / 2 * (P1 ^ 2 / (r * P2)) * (2 * (r * P2 / P1)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)) (by linarith)
        _ = r * P1 := by field_simp <;> ring
  · have J := retry_jensen r hr0 q p q0 p0 (by rw [← h1]; exact hP1)
    rw [← h1, ← h2] at J
    calc r * P1 / (1 + r * P2 / P1) = r * (P1 / (1 + r * (P2 / P1))) := by ring
      _ ≤ r * ∑ o, q o * (p o / (1 + r * p o)) := mul_le_mul_of_nonneg_left J hr0
      _ = ∑ o, q o * (r * p o / (1 + r * p o)) := by
        rw [mul_sum]; exact sum_congr rfl fun o _ => by ring
  · refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (q0 o)
    have hg : (0:ℝ) < 2 ^ g := by positivity
    have h0 : 0 ≤ p o / 2 ^ g := div_nonneg (p0 o) hg.le
    have h1' : p o / 2 ^ g ≤ 1 :=
      (div_le_one hg).mpr ((p1 o).trans (one_le_pow₀ (by norm_num)))
    have e1 : r * p o = (n:ℝ) * (p o / 2 ^ g) := by rw [hr]; ring
    rw [e1]
    exact retry_bound n h0 le_rfl h1'
end PlantingBounds
#print axioms PlantingBounds.tail_recurrence
#print axioms PlantingBounds.retry_bound
#print axioms PlantingBounds.retry_jensen
#print axioms PlantingBounds.learner_tail
#print axioms PlantingBounds.nonce_search
