import Mathlib
/-! Solver-level bound, end to end on finite key and try spaces. -/
open Finset Filter Topology
namespace OneKeyRepeats
variable {Ω : Type*} [Fintype Ω]

/-- expectation over n i.i.d. tries of law w (product weights) -/
noncomputable def Ex (w : Ω → ℝ) (n : ℕ) (f : List Ω → ℝ) : ℝ :=
  ∑ s : Fin n → Ω, (∏ i, w (s i)) * f (List.ofFn s)

lemma Ex_zero (w : Ω → ℝ) (f : List Ω → ℝ) : Ex w 0 f = f [] := by simp [Ex]

lemma Ex_succ (w : Ω → ℝ) (n : ℕ) (f : List Ω → ℝ) :
    Ex w (n+1) f = ∑ ω, w ω * Ex w n (fun l => f (ω :: l)) := by
  unfold Ex
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Ω)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, mul_assoc]

lemma Ex_mono (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (n : ℕ) {f g : List Ω → ℝ} (h : ∀ l, f l ≤ g l) :
    Ex w n f ≤ Ex w n g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun _ _ => hw _)

lemma Ex_lin (w : Ω → ℝ) (n : ℕ) (a b : ℝ) (f g : List Ω → ℝ) :
    Ex w n (fun l => a * f l + b * g l) = a * Ex w n f + b * Ex w n g := by
  unfold Ex
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

lemma Ex_const (w : Ω → ℝ) (h1 : ∑ ω, w ω = 1) (n : ℕ) (c : ℝ) : Ex w n (fun _ => c) = c := by
  induction n with
  | zero => simp [Ex_zero]
  | succ n ih => rw [Ex_succ]; simp only [ih]; rw [← sum_mul, h1, one_mul]

/-- some try of the list wins -/
def Won (win : Ω → Bool) : List Ω → Bool
  | [] => false
  | ω :: l => win ω || Won win l
/-- time spent up to and including the first winning try (all tries if none wins) -/
def Tm (win : Ω → Bool) (τ : Ω → ℝ) : List Ω → ℝ
  | [] => 0
  | ω :: l => τ ω + if win ω then 0 else Tm win τ l

omit [Fintype Ω] in
lemma Tm_nonneg (win : Ω → Bool) (τ : Ω → ℝ) (hτ : ∀ ω, 0 ≤ τ ω) (l : List Ω) :
    0 ≤ Tm win τ l := by
  induction l with
  | nil => simp [Tm]
  | cons ω l ih => have := hτ ω; simp only [Tm]; split_ifs <;> linarith

/-- win probability and expected time of one try -/
noncomputable def pw (w : Ω → ℝ) (win : Ω → Bool) : ℝ := ∑ ω, if win ω then w ω else 0
noncomputable def et (w : Ω → ℝ) (τ : Ω → ℝ) : ℝ := ∑ ω, w ω * τ ω

lemma sum_lose (w : Ω → ℝ) (h1 : ∑ ω, w ω = 1) (win : Ω → Bool) (c : ℝ) :
    ∑ ω, w ω * (if win ω then 0 else c) = (1 - pw w win) * c := by
  rw [← h1, pw, ← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun ω _ => by split_ifs <;> ring

lemma pw_bounds (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (win : Ω → Bool) :
    0 ≤ pw w win ∧ pw w win ≤ 1 := by
  constructor
  · exact sum_nonneg fun ω _ => by split_ifs; exacts [hw ω, le_rfl]
  · rw [← h1]; exact sum_le_sum fun ω _ => by split_ifs; exacts [le_rfl, hw ω]

lemma Ex_lose (w : Ω → ℝ) (h1 : ∑ ω, w ω = 1) (win : Ω → Bool) (n : ℕ) :
    Ex w n (fun l => if Won win l then 0 else 1) = (1 - pw w win) ^ n := by
  induction n with
  | zero => simp [Ex_zero, Won]
  | succ n ih =>
    rw [Ex_succ, pow_succ', ← sum_lose w h1]
    refine sum_congr rfl fun ω _ => ?_
    congr 1
    cases h : win ω
    · simp only [Won, h, Bool.false_or]; simpa using ih
    · simp [Won, h, Ex_const w h1]

/-- Wald: p * E[time of n repeated tries] <= E[time of one try] -/
lemma wald (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (win : Ω → Bool) (τ : Ω → ℝ)
    (hτ : ∀ ω, 0 ≤ τ ω) (n : ℕ) : pw w win * Ex w n (Tm win τ) ≤ et w τ := by
  have hE : 0 ≤ et w τ := sum_nonneg fun ω _ => mul_nonneg (hw ω) (hτ ω)
  obtain ⟨p0, p1⟩ := pw_bounds w hw h1 win
  induction n with
  | zero => simpa [Ex_zero, Tm] using hE
  | succ n ih =>
    have : Ex w (n+1) (Tm win τ) = et w τ + (1 - pw w win) * Ex w n (Tm win τ) := by
      rw [Ex_succ, ← sum_lose w h1, et, ← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      rw [← mul_add]; congr 1
      cases h : win ω
      · have := Ex_lin w n (τ ω) 1 (fun _ => 1) (Tm win τ)
        rw [Ex_const w h1] at this
        simpa [Tm, h] using this
      · simp [Tm, h, Ex_const w h1]
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.2 p1)]

/-- success probability of the solver that repeats up to n tries and is cut at time t -/
noncomputable def succ (w : Ω → ℝ) (win : Ω → Bool) (τ : Ω → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Ex w n (fun l => if Won win l ∧ Tm win τ l ≤ t then 1 else 0)

lemma succ_nonneg (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (win : Ω → Bool) (τ : Ω → ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ succ w win τ n t :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hw _) (by dsimp only; split_ifs <;> norm_num)

/-- Markov -/
lemma succ_ge (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (win : Ω → Bool) (τ : Ω → ℝ)
    (hτ : ∀ ω, 0 ≤ τ ω) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    1 - (1 - pw w win) ^ n - Ex w n (Tm win τ) / t ≤ succ w win τ n t := by
  have key : Ex w n (fun _ => (1:ℝ)) ≤ Ex w n (fun l => 1 * (1 * (if Won win l ∧ Tm win τ l ≤ t then (1:ℝ) else 0)
      + 1 * (if Won win l then 0 else 1)) + t⁻¹ * Tm win τ l) := by
    apply Ex_mono w hw
    intro l
    have h0 := Tm_nonneg win τ hτ l
    have h2 : 0 ≤ t⁻¹ * Tm win τ l := by positivity
    by_cases hW : Won win l
    · by_cases hT : Tm win τ l ≤ t
      · simp only [hW, hT, and_self, ite_true]; linarith
      · have : 1 ≤ t⁻¹ * Tm win τ l := by
          rw [inv_mul_eq_div, le_div_iff₀ ht]; linarith [not_le.1 hT]
        simp only [hW, hT, and_false, ite_true, ite_false]; linarith
    · simp only [hW, Bool.false_eq_true, false_and, ite_false]; linarith
  rw [Ex_lin, Ex_lin, Ex_const w h1, Ex_lose w h1] at key
  unfold succ
  rw [div_eq_inv_mul]; linarith

/-- the inequality min(1,e) <= (1-x/t)^+ + y/t, given e x <= y -/
lemma min_le (e y x t : ℝ) (he : 0 ≤ e) (hx : 0 ≤ x) (hxy : e * x ≤ y) (ht : 0 < t) :
    min 1 e ≤ max 0 (1 - x / t) + y / t := by
  have h1 : e * (x / t) ≤ y / t := by rw [← mul_div_assoc]; gcongr
  have hu : 0 ≤ x / t := by positivity
  set u := x / t
  have a1 := min_le_left 1 e
  have a2 := min_le_right 1 e
  have m0 : 0 ≤ min 1 e := le_min zero_le_one he
  rcases le_total u 1 with h | h
  · have := le_max_right 0 (1 - u); nlinarith
  · have := le_max_left 0 (1 - u); nlinarith

lemma opt (a y W : ℝ) (hy : 0 ≤ y) (hW : 0 < W) (h : ∀ t, 0 < t → a ≤ t / W + y / t) :
    a ≤ 2 * Real.sqrt (y / W) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp only [zero_div, Real.sqrt_zero, mul_zero, add_zero] at *
    by_contra hc
    push Not at hc
    have := h (a * W / 2) (by positivity)
    have e : a * W / 2 / W = a / 2 := by field_simp
    linarith
  · have hs : 0 < Real.sqrt (y / W) := Real.sqrt_pos.2 (by positivity)
    have hq : Real.sqrt (y / W) * Real.sqrt (y / W) = y / W := Real.mul_self_sqrt (by positivity)
    set s := Real.sqrt (y / W)
    have := h (s * W) (by positivity)
    have e1 : s * W / W = s := by field_simp
    have e2 : y / (s * W) = s := by
      rw [div_eq_iff (by positivity)]
      have : y = s * s * W := by rw [hq]; field_simp
      rw [this]; ring
    linarith

/-- Keys κ with law π. For each key a try has law w κ, wins with probability
at least e κ / Z κ and takes expected time at most y κ / Z κ. Level W: for all n and t>0 the solver
that repeats i.i.d. tries on the same key (at most n, cut at time t) wins with probability <= t/W
over the key. Then E min(1,e) <= 2 sqrt(E y / W). -/
theorem retry_form {K : Type*} [Fintype K] {Ω : K → Type*} [∀ κ, Fintype (Ω κ)]
    (π : K → ℝ) (hπ : ∀ κ, 0 ≤ π κ)
    (w : ∀ κ, Ω κ → ℝ) (hw : ∀ κ ω, 0 ≤ w κ ω) (h1 : ∀ κ, ∑ ω, w κ ω = 1)
    (win : ∀ κ, Ω κ → Bool) (τ : ∀ κ, Ω κ → ℝ) (hτ : ∀ κ ω, 0 ≤ τ κ ω)
    (e y Z : K → ℝ) (hZ : ∀ κ, 0 < Z κ)
    (he : ∀ κ, e κ / Z κ ≤ pw (w κ) (win κ)) (hy : ∀ κ, et (w κ) (τ κ) ≤ y κ / Z κ)
    (W : ℝ) (hW : 0 < W)
    (level : ∀ n t, 0 < t → ∑ κ, π κ * succ (w κ) (win κ) (τ κ) n t ≤ t / W) :
    ∑ κ, π κ * min 1 (e κ) ≤ 2 * Real.sqrt ((∑ κ, π κ * y κ) / W) := by
  have y0 : ∀ κ, 0 ≤ y κ := fun κ => by
    have h0 : 0 ≤ et (w κ) (τ κ) := sum_nonneg fun ω _ => mul_nonneg (hw κ ω) (hτ κ ω)
    have := h0.trans (hy κ)
    by_contra hc
    push Not at hc
    exact absurd (div_neg_of_neg_of_pos hc (hZ κ)) (not_lt.2 this)
  apply opt _ _ _ (sum_nonneg fun κ _ => mul_nonneg (hπ κ) (y0 κ)) hW
  intro t ht
  -- residual term
  let r : ℕ → K → ℝ := fun n κ => if 0 < e κ then (1 - pw (w κ) (win κ)) ^ n else 0
  have hk : ∀ n κ, min 1 (e κ) ≤ succ (w κ) (win κ) (τ κ) n t + r n κ + y κ / t := by
    intro n κ
    have s0 := succ_nonneg (w κ) (hw κ) (win κ) (τ κ) n t
    have yt : 0 ≤ y κ / t := div_nonneg (y0 κ) ht.le
    obtain ⟨p0, p1⟩ := pw_bounds (w κ) (hw κ) (h1 κ) (win κ)
    by_cases hp : 0 < e κ
    · have x0 : 0 ≤ Ex (w κ) n (Tm (win κ) (τ κ)) :=
        sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hw κ _) (Tm_nonneg _ _ (hτ κ) _)
      have hwd := wald (w κ) (hw κ) (h1 κ) (win κ) (τ κ) (hτ κ) n
      have hxy : e κ * Ex (w κ) n (Tm (win κ) (τ κ)) ≤ y κ := by
        have a := (mul_le_mul_of_nonneg_right (he κ) x0).trans (hwd.trans (hy κ))
        rw [div_mul_eq_mul_div] at a
        exact (div_le_div_iff_of_pos_right (hZ κ)).1 a
      have m := min_le _ _ _ t hp.le x0 hxy ht
      have sg := succ_ge (w κ) (hw κ) (h1 κ) (win κ) (τ κ) (hτ κ) n t ht
      have r0 : 0 ≤ (1 - pw (w κ) (win κ)) ^ n := pow_nonneg (sub_nonneg.2 p1) n
      have : max 0 (1 - Ex (w κ) n (Tm (win κ) (τ κ)) / t)
          ≤ succ (w κ) (win κ) (τ κ) n t + (1 - pw (w κ) (win κ)) ^ n :=
        max_le (by linarith) (by linarith)
      simp only [r, hp, ite_true]; linarith
    · have := min_le_right 1 (e κ)
      simp only [r, hp, ite_false]; linarith [not_lt.1 hp]
  have hn : ∀ n, ∑ κ, π κ * min 1 (e κ) ≤ t / W + (∑ κ, π κ * y κ) / t + ∑ κ, π κ * r n κ := by
    intro n
    calc _ ≤ ∑ κ, π κ * (succ (w κ) (win κ) (τ κ) n t + r n κ + y κ / t) :=
          sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (hk n κ) (hπ κ)
      _ = ∑ κ, π κ * succ (w κ) (win κ) (τ κ) n t + (∑ κ, π κ * y κ) / t + ∑ κ, π κ * r n κ := by
          rw [sum_div, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun κ _ => by ring
      _ ≤ _ := by linarith [level n t ht]
  have hlim : Tendsto (fun n => ∑ κ, π κ * r n κ) atTop (𝓝 (∑ κ : K, π κ * 0)) := by
    refine tendsto_finsetSum _ fun κ _ => Tendsto.const_mul _ ?_
    by_cases hp : 0 < e κ
    · simp only [r, hp, ite_true]
      obtain ⟨p0, p1⟩ := pw_bounds (w κ) (hw κ) (h1 κ) (win κ)
      have : 0 < pw (w κ) (win κ) := (div_pos hp (hZ κ)).trans_le (he κ)
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    · simp only [r, hp, ite_false]; exact tendsto_const_nhds
  have := ge_of_tendsto' (hlim.const_add (t / W + (∑ κ, π κ * y κ) / t)) hn
  simpa using this

/-- special case: π a probability law, y and Z the same for all keys -/
theorem key_law_const {K : Type*} [Fintype K] {Ω : K → Type*} [∀ κ, Fintype (Ω κ)]
    (π : K → ℝ) (hπ : ∀ κ, 0 ≤ π κ) (hπ1 : ∑ κ, π κ = 1)
    (w : ∀ κ, Ω κ → ℝ) (hw : ∀ κ ω, 0 ≤ w κ ω) (h1 : ∀ κ, ∑ ω, w κ ω = 1)
    (win : ∀ κ, Ω κ → Bool) (τ : ∀ κ, Ω κ → ℝ) (hτ : ∀ κ ω, 0 ≤ τ κ ω)
    (e : K → ℝ) (y Z : ℝ) (hZ : 0 < Z)
    (he : ∀ κ, pw (w κ) (win κ) = e κ / Z) (hy : ∀ κ, et (w κ) (τ κ) ≤ y / Z)
    (W : ℝ) (hW : 0 < W)
    (level : ∀ n t, 0 < t → ∑ κ, π κ * succ (w κ) (win κ) (τ κ) n t ≤ t / W) :
    ∑ κ, π κ * min 1 (e κ) ≤ 2 * Real.sqrt (y / W) := by
  have := retry_form π hπ w hw h1 win τ hτ e (fun _ => y) (fun _ => Z) (fun _ => hZ)
    (fun κ => (he κ).ge) hy W hW level
  rwa [← sum_mul, hπ1, one_mul] at this

/-- The level hypothesis holds for every W ≥ 1 with e > 0: one key, and a try that takes time 1 and wins
with probability 1/W. -/
theorem level_witness (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) : ∀ t : ℝ,
    succ (fun b : Bool => if b then p else 1 - p) id (fun _ => 1) n t ≤ max t 0 * p := by
  have hs : ∑ b : Bool, (if b then p else 1 - p) = 1 := by simp
  induction n with
  | zero => intro t; simp [succ, Ex_zero, Won]; positivity
  | succ n ih =>
    intro t
    have := ih (t - 1)
    have hn := succ_nonneg (fun b : Bool => if b then p else 1 - p)
      (fun b => by cases b <;> simp <;> linarith) id (fun _ => 1) n (t - 1)
    simp only [succ, Ex_succ, Won, Tm, Fintype.sum_bool, id, if_true, Bool.true_or, Bool.false_or,
      Bool.false_eq_true, if_false, true_and, add_zero, Ex_const _ hs, ← le_sub_iff_add_le'] at this hn ⊢
    by_cases h : 1 ≤ t
    · rw [if_pos (by linarith), max_eq_left (by linarith)]
      rw [max_eq_left (by linarith)] at this
      nlinarith [mul_nonneg h0 hn]
    · rw [if_neg (by linarith)]
      rw [max_eq_right (by linarith)] at this
      nlinarith [mul_nonneg (le_max_right t 0) h0, mul_nonneg h0 hn]

/-- a bound that holds for every cut of the tries holds for their limit -/
lemma of_limit {K : Type*} [Fintype K] (π : K → ℝ) (hπ : ∀ κ, 0 ≤ π κ) (e Z p : K → ℝ) (hZ : ∀ κ, 0 < Z κ)
    (ps : ℕ → K → ℝ) (hp : ∀ κ, Tendsto (fun s => ps s κ) atTop (𝓝 (p κ))) (he : ∀ κ, e κ / Z κ ≤ p κ) (b : ℝ)
    (h : ∀ s, ∑ κ, π κ * min 1 (Z κ * ps s κ) ≤ b) : ∑ κ, π κ * min 1 (e κ) ≤ b := by
  have l : Tendsto (fun s => ∑ κ, π κ * min 1 (Z κ * ps s κ)) atTop (𝓝 (∑ κ, π κ * min 1 (Z κ * p κ))) :=
    tendsto_finsetSum _ fun κ _ => (tendsto_const_nhds.min ((hp κ).const_mul _)).const_mul _
  refine le_trans (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) (hπ κ)) (le_of_tendsto' l h)
  exact (div_le_iff₀' (hZ κ)).1 (he κ)

/-- Tries of unbounded time, through their cuts: the cut at s has finitely many outcomes, its expected time
is at most y/Z, and its chance of winning tends to the try's chance p. -/
theorem retry_limit {K : Type*} [Fintype K] {Ω : ℕ → K → Type*} [∀ s κ, Fintype (Ω s κ)]
    (π : K → ℝ) (hπ : ∀ κ, 0 ≤ π κ)
    (w : ∀ s κ, Ω s κ → ℝ) (hw : ∀ s κ ω, 0 ≤ w s κ ω) (h1 : ∀ s κ, ∑ ω, w s κ ω = 1)
    (win : ∀ s κ, Ω s κ → Bool) (τ : ∀ s κ, Ω s κ → ℝ) (hτ : ∀ s κ ω, 0 ≤ τ s κ ω)
    (e y Z p : K → ℝ) (hZ : ∀ κ, 0 < Z κ)
    (hp : ∀ κ, Tendsto (fun s => pw (w s κ) (win s κ)) atTop (𝓝 (p κ)))
    (he : ∀ κ, e κ / Z κ ≤ p κ) (hy : ∀ s κ, et (w s κ) (τ s κ) ≤ y κ / Z κ)
    (W : ℝ) (hW : 0 < W)
    (level : ∀ s n t, 0 < t → ∑ κ, π κ * succ (w s κ) (win s κ) (τ s κ) n t ≤ t / W) :
    ∑ κ, π κ * min 1 (e κ) ≤ 2 * Real.sqrt ((∑ κ, π κ * y κ) / W) :=
  of_limit π hπ e Z p hZ _ hp he _ fun s => retry_form π hπ (w s) (hw s) (h1 s) (win s) (τ s) (hτ s) _ y Z hZ
    (fun κ => (mul_div_cancel_left₀ _ (hZ κ).ne').le) (hy s) W hW (level s)

/-- tries that lose only at time s, and win at rate at most p until then, keep the rate when repeated -/
lemma level_of (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (win : Ω → Bool) (τ : Ω → ℝ) (s p : ℝ)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hl : ∀ ω, win ω = false → τ ω = s)
    (hr : ∀ t, ∑ ω, w ω * (if win ω ∧ τ ω ≤ t then 1 else 0) ≤ max (min t s) 0 * p) (n : ℕ) :
    ∀ t, succ w win τ n t ≤ max t 0 * p := by
  induction n with
  | zero => intro t; simp [succ, Ex_zero, Won]; positivity
  | succ n ih =>
    intro t
    have h0 : 0 ≤ max (t - s) 0 * p := by positivity
    have step : succ w win τ (n + 1) t ≤
        ∑ ω, (w ω * (if win ω ∧ τ ω ≤ t then 1 else 0) + w ω * (max (t - s) 0 * p)) := by
      rw [succ, Ex_succ]
      refine sum_le_sum fun ω _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hw ω)
      cases hc : win ω
      · have := ih (t - s)
        simpa only [succ, Won, Tm, hc, hl ω hc, Bool.false_or, Bool.false_eq_true, if_false, false_and, zero_add,
          le_sub_iff_add_le'] using this
      · simp only [Won, Tm, hc, Bool.true_or, if_true, true_and, add_zero, Ex_const _ h1]
        linarith
    rw [sum_add_distrib, ← sum_mul, h1, one_mul] at step
    refine step.trans ((add_le_add (hr t) le_rfl).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hp
    rcases le_total t s with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero]
    · rw [min_eq_right h, max_eq_left hs, max_eq_left (sub_nonneg.2 h), max_eq_left (hs.trans h)]; linarith

lemma Tm_len (l : List Bool) : Tm id (fun _ => 1) l ≤ l.length ∧
    (Won id l = false → Tm id (fun _ => 1) l = l.length) := by
  induction l with
  | nil => simp [Tm]
  | cons b l ih =>
    have h0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    cases b
    · simp only [Tm, Won, id, Bool.false_eq_true, if_false, Bool.false_or, List.length_cons, Nat.cast_succ]
      exact ⟨by linarith [ih.1], fun h => by linarith [ih.2 h]⟩
    · simp only [Tm, Won, id, if_true, Bool.true_or, List.length_cons, Nat.cast_succ]
      exact ⟨by linarith, fun h => absurd h (by simp)⟩

/-- A loop that reruns a step of time 1 until it wins, with probability p each time, cut after s steps. -/
noncomputable def loopW (p : ℝ) (s : ℕ) (f : Fin s → Bool) : ℝ := ∏ i, if f i then p else 1 - p
def loopWin (s : ℕ) (f : Fin s → Bool) : Bool := Won id (List.ofFn f)
def loopT (s : ℕ) (f : Fin s → Bool) : ℝ := Tm id (fun _ => 1) (List.ofFn f)

/-- The cuts of the loop meet the hypotheses of retry_limit, with e = Z = 1 and y = W = 1/p, and the cut
at s takes time s with positive probability. -/
theorem loop_witness (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    (∀ s f, 0 ≤ loopW p s f) ∧ (∀ s, ∑ f, loopW p s f = 1) ∧ (∀ s f, 0 ≤ loopT s f) ∧
    Tendsto (fun s => pw (loopW p s) (loopWin s)) atTop (𝓝 1) ∧ (∀ s, et (loopW p s) (loopT s) ≤ 1 / p) ∧
    (∀ s n t, 0 < t → succ (loopW p s) (loopWin s) (loopT s) n t ≤ t / (1 / p)) ∧
    ∀ s, ∃ f, 0 < loopW p s f ∧ loopT s f = s := by
  have hb : ∀ b : Bool, 0 ≤ if b then p else 1 - p := fun b => by cases b <;> simp <;> linarith
  have hs : ∑ b : Bool, (if b then p else 1 - p) = 1 := by simp
  have hp : pw (fun b : Bool => if b then p else 1 - p) id = p := by simp [pw]
  have a : ∀ s f, 0 ≤ loopW p s f := fun s f => prod_nonneg fun _ _ => hb _
  have b : ∀ s, ∑ f, loopW p s f = 1 := fun s => by simpa [Ex, loopW] using Ex_const _ hs s 1
  refine ⟨a, b, fun s f => Tm_nonneg _ _ (fun _ => zero_le_one) _, ?_, fun s => ?_, fun s n t ht => ?_, fun s => ?_⟩
  · have e : ∀ s, pw (loopW p s) (loopWin s) = 1 - (1 - p) ^ s := fun s => by
      have x := sum_lose (loopW p s) (b s) (loopWin s) 1
      have y := Ex_lose _ hs id s
      rw [hp] at y
      have : (1 - pw (loopW p s) (loopWin s)) * 1 = (1 - p) ^ s := x.symm.trans y
      linarith
    simp only [e]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - p) (by linarith) (by linarith)).const_sub 1
  · have := wald _ hb hs id (fun _ => 1) (fun _ => zero_le_one) s
    rw [hp, show et (fun b : Bool => if b then p else 1 - p) (fun _ => 1) = 1 by simp [et]] at this
    exact (le_div_iff₀' h0).2 this
  · refine (level_of _ (a s) (b s) (loopWin s) (loopT s) s p (Nat.cast_nonneg _) h0.le
      (fun f h => by simpa [loopT] using (Tm_len (List.ofFn f)).2 h) (fun u => ?_) n t).trans
      (by rw [one_div, div_inv_eq_mul, max_eq_left ht.le])
    refine le_trans (le_of_eq (sum_congr rfl fun f _ => ?_)) (level_witness p h0.le h1.le s (min u s))
    have : loopT s f ≤ s := by simpa [loopT] using (Tm_len (List.ofFn f)).1
    exact congrArg _ (if_congr (and_congr Iff.rfl ⟨fun h => le_min h this, fun h => h.trans (min_le_left _ _)⟩) rfl rfl)
  · refine ⟨fun _ => false, prod_pos fun _ _ => by simpa using h1, ?_⟩
    have : ∀ n, Won id (List.replicate n false) = false := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simpa [List.replicate_succ, Won] using ih
    simpa [loopT] using (Tm_len (List.replicate s false)).2 (this s)
end OneKeyRepeats
#print axioms OneKeyRepeats.retry_form
#print axioms OneKeyRepeats.key_law_const
#print axioms OneKeyRepeats.level_witness
#print axioms OneKeyRepeats.retry_limit
#print axioms OneKeyRepeats.loop_witness
