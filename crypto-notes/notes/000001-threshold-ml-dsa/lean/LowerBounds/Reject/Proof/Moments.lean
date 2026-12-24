import Mathlib
/-! # A sum of uniform integers leaves an interval with fair chance

Value `j` is uniform on `[-x_j + 1, x_j]`, so `2 w_j - 1` is symmetric. The sum `S` of these has second moment `V` and
fourth moment at most `3 V²`. The square `(1 - θ (S² - b²))²` is at least 1 where `|S| ≤ b`, which bounds the chance of
`|S| ≤ b` by `72/73` once `V ≥ 6 b² / 5`. -/
noncomputable section
namespace LowerBounds.Reject
open Finset

theorem sum_sym (x : ℕ) (g : ℤ → ℝ) :
    ∑ t ∈ Icc (-(x : ℤ) + 1) x, g t = ∑ k ∈ range x, (g (k + 1) + g (-k)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h : Icc (-((x + 1 : ℕ) : ℤ) + 1) ((x + 1 : ℕ) : ℤ) =
        insert ((x : ℤ) + 1) (insert (-(x : ℤ)) (Icc (-(x : ℤ) + 1) x)) := by
      ext t; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [h, sum_insert (by simp only [mem_Icc, mem_insert]; omega), sum_insert (by simp only [mem_Icc]; omega), ih,
      sum_range_succ]
    ring

/-- The sum of `(2 t - 1)^m` over the interval. -/
def odd (x m : ℕ) : ℝ := ∑ t ∈ Icc (-(x : ℤ) + 1) x, (2 * (t : ℝ) - 1) ^ m

theorem odd_zero (x : ℕ) : odd x 0 = 2 * x := by
  unfold odd; rw [sum_sym x fun t => (2 * (t : ℝ) - 1) ^ 0]; simp; ring

theorem odd_one (x : ℕ) : odd x 1 = 0 := by
  unfold odd; rw [sum_sym x fun t => (2 * (t : ℝ) - 1) ^ 1]
  exact sum_eq_zero fun k _ => by push_cast; ring

theorem odd_three (x : ℕ) : odd x 3 = 0 := by
  unfold odd; rw [sum_sym x fun t => (2 * (t : ℝ) - 1) ^ 3]
  exact sum_eq_zero fun k _ => by push_cast; ring

theorem odd_two (x : ℕ) : odd x 2 = 2 * x * ((4 * x ^ 2 - 1) / 3) := by
  unfold odd; rw [sum_sym x fun t => (2 * (t : ℝ) - 1) ^ 2]
  induction x with
  | zero => simp
  | succ x ih => rw [sum_range_succ, ih]; push_cast; ring

theorem odd_four (x : ℕ) : odd x 4 = 2 * x * ((4 * x ^ 2 - 1) * (12 * x ^ 2 - 7) / 15) := by
  unfold odd; rw [sum_sym x fun t => (2 * (t : ℝ) - 1) ^ 4]
  induction x with
  | zero => simp
  | succ x ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_pi_succ {n : ℕ} (I : Fin (n + 1) → Finset ℤ) (F : (Fin (n + 1) → ℤ) → ℝ) :
    ∑ w ∈ Fintype.piFinset I, F w =
      ∑ a ∈ I 0, ∑ v ∈ Fintype.piFinset (fun j : Fin n => I j.succ), F (Fin.cons a v) := by
  rw [← sum_product']
  refine sum_nbij' (fun w => (w 0, Fin.tail w)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Fintype.mem_piFinset, mem_product] at hw ⊢
    exact ⟨hw 0, fun j => hw _⟩
  · intro p hp
    simp only [Fintype.mem_piFinset, mem_product] at hp ⊢
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hp.1
    · simpa using hp.2 i
  · intro w _; simp
  · intro p _; simp
  · intro w _; simp

/-- The sum of `f S` over all tuples. -/
def tot {T : ℕ} (x : Fin T → ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ w ∈ Fintype.piFinset (fun j => Icc (-(x j : ℤ) + 1) (x j)), f (∑ j, (2 * (w j : ℝ) - 1))

theorem tot_succ {T : ℕ} (x : Fin (T + 1) → ℕ) (f : ℝ → ℝ) :
    tot x f = ∑ t ∈ Icc (-(x 0 : ℤ) + 1) (x 0), tot (fun j => x j.succ) fun s => f ((2 * (t : ℝ) - 1) + s) := by
  unfold tot
  rw [sum_pi_succ]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The number of tuples. -/
def size' {T : ℕ} (x : Fin T → ℕ) : ℝ := ∏ j, (2 * x j : ℝ)

/-- The variance of `S`. -/
def var' {T : ℕ} (x : Fin T → ℕ) : ℝ := ∑ j, (4 * (x j : ℝ) ^ 2 - 1) / 3

theorem tot_poly {T : ℕ} (x : Fin T → ℕ) (a₀ a₁ a₂ a₃ a₄ : ℝ) (f : ℝ → ℝ)
    (hf : ∀ s, f s = a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4) :
    tot x f = a₀ * tot x (fun _ => 1) + a₁ * tot x (fun s => s) + a₂ * tot x (fun s => s ^ 2) +
      a₃ * tot x (fun s => s ^ 3) + a₄ * tot x fun s => s ^ 4 := by
  unfold tot
  rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by rw [hf]; ring

theorem moments : ∀ {T : ℕ} (x : Fin T → ℕ), (∀ j, 1 ≤ x j) →
    tot x (fun _ => 1) = size' x ∧ tot x (fun s => s ^ 2) = size' x * var' x ∧
      tot x (fun s => s ^ 4) ≤ 3 * size' x * var' x ^ 2
  | 0, x, _ => by simp [tot, size', var']
  | T + 1, x, hx => by
    obtain ⟨h0, h2, h4⟩ := moments (fun j => x j.succ) fun j => hx _
    set y : Fin T → ℕ := fun j => x j.succ with hy
    have hs : size' x = 2 * x 0 * size' y := by simp [size', Fin.prod_univ_succ, hy]
    have hv : var' x = (4 * (x 0 : ℝ) ^ 2 - 1) / 3 + var' y := by simp [var', Fin.sum_univ_succ, hy]
    have e0 := odd_zero (x 0)
    have e1 := odd_one (x 0)
    have e2 := odd_two (x 0)
    have e3 := odd_three (x 0)
    have e4 := odd_four (x 0)
    have s0 : tot x (fun _ => 1) = odd (x 0) 0 * tot y fun _ => 1 := by
      rw [tot_succ]; unfold odd; rw [sum_mul]; exact sum_congr rfl fun t _ => by rw [pow_zero, one_mul]
    have s2 : tot x (fun s => s ^ 2) = odd (x 0) 2 * tot y (fun _ => 1) + 2 * odd (x 0) 1 * tot y (fun s => s) +
        odd (x 0) 0 * tot y fun s => s ^ 2 := by
      rw [tot_succ]; unfold odd
      simp only [mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [tot_poly y ((2 * (t : ℝ) - 1) ^ 2) (2 * (2 * (t : ℝ) - 1)) 1 0 0 _ fun s => by ring]
      ring
    have s4 : tot x (fun s => s ^ 4) = odd (x 0) 4 * tot y (fun _ => 1) + 4 * odd (x 0) 3 * tot y (fun s => s) +
        6 * odd (x 0) 2 * tot y (fun s => s ^ 2) + 4 * odd (x 0) 1 * tot y (fun s => s ^ 3) +
        odd (x 0) 0 * tot y fun s => s ^ 4 := by
      rw [tot_succ]; unfold odd
      simp only [mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [tot_poly y ((2 * (t : ℝ) - 1) ^ 4) (4 * (2 * (t : ℝ) - 1) ^ 3) (6 * (2 * (t : ℝ) - 1) ^ 2)
        (4 * (2 * (t : ℝ) - 1)) 1 _ fun s => by ring]
      ring
    have hx0 : (1 : ℝ) ≤ x 0 := by exact_mod_cast hx 0
    have hP : 0 ≤ size' y := prod_nonneg fun j _ => by positivity
    refine ⟨by rw [s0, e0, h0, hs], by rw [s2, e0, e1, e2, h0, h2, hs, hv]; ring, ?_⟩
    rw [s4, e0, e1, e2, e3, e4, h0, h2, hs, hv]
    generalize ((x 0 : ℕ) : ℝ) = u at hx0 ⊢
    have k1 : (4 * u ^ 2 - 1) * (12 * u ^ 2 - 7) / 15 ≤ 3 * ((4 * u ^ 2 - 1) / 3) ^ 2 := by
      have : 1 ≤ u ^ 2 := by nlinarith
      nlinarith
    have k2 : 2 * u * size' y * ((4 * u ^ 2 - 1) * (12 * u ^ 2 - 7) / 15) ≤
        2 * u * size' y * (3 * ((4 * u ^ 2 - 1) / 3) ^ 2) := mul_le_mul_of_nonneg_left k1 (by positivity)
    have k3 : 2 * u * tot y (fun s => s ^ 4) ≤ 2 * u * (3 * size' y * var' y ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    nlinarith

theorem tot_mono {T : ℕ} (x : Fin T → ℕ) {f g : ℝ → ℝ} (h : ∀ s, f s ≤ g s) : tot x f ≤ tot x g :=
  sum_le_sum fun _ _ => h _

/-- A wide sum leaves the interval `[-b, b]` in at least one tuple of 73. -/
theorem inside_le {T : ℕ} (x : Fin T → ℕ) (hx : ∀ j, 1 ≤ x j) (b : ℝ) (hb : 0 < b) (hV : 6 * b ^ 2 ≤ 5 * var' x) :
    tot x (fun s => if |s| ≤ b then 1 else 0) ≤ 72 / 73 * size' x := by
  obtain ⟨h0, h2, h4⟩ := moments x hx
  set V := var' x
  set c := b ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hP : 0 ≤ size' x := prod_nonneg fun j _ => by positivity
  set D := 3 * V ^ 2 - 2 * c * V + c ^ 2 with hD
  have hD0 : 0 < D := by nlinarith [sq_nonneg (V - c), sq_nonneg V]
  set θ := (V - c) / D with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hD0.le
  have h1 : tot x (fun s => if |s| ≤ b then 1 else 0) ≤ tot x fun s => (1 - θ * (s ^ 2 - c)) ^ 2 := by
    refine tot_mono x fun s => ?_
    split_ifs with h
    · have : s ^ 2 ≤ c := by rw [hc, ← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) h 2
      have : θ * (s ^ 2 - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 (by linarith)
      nlinarith
    · positivity
  rw [tot_poly x ((1 + θ * c) ^ 2) 0 (-2 * θ * (1 + θ * c)) 0 (θ ^ 2) (fun s => (1 - θ * (s ^ 2 - c)) ^ 2)
    (fun s => by ring), h0, h2] at h1
  have h5 : θ ^ 2 * tot x (fun s => s ^ 4) ≤ θ ^ 2 * (3 * size' x * V ^ 2) :=
    mul_le_mul_of_nonneg_left h4 (sq_nonneg θ)
  have h6 : θ * D = V - c := by rw [hθ]; field_simp
  have h7 : 1 / 73 ≤ θ * (V - c) := by
    rw [hθ, div_mul_eq_mul_div, le_div_iff₀ hD0]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 5 * V - 6 * c) (by linarith : 0 ≤ 14 * V - 12 * c)]
  have h8 : (1 + θ * c) ^ 2 - 2 * θ * (1 + θ * c) * V + θ ^ 2 * (3 * V ^ 2) = 1 - θ * (V - c) := by
    have : θ ^ 2 * D = θ * (V - c) := by rw [sq, mul_assoc, h6]
    rw [hD] at this
    linarith [this]
  have h9 : size' x * (1 - θ * (V - c)) ≤ size' x * (72 / 73) := mul_le_mul_of_nonneg_left (by linarith) hP
  rw [← h8] at h9
  nlinarith

end LowerBounds.Reject
