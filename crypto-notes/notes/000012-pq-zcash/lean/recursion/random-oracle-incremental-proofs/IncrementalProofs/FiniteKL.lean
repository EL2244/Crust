import IncrementalProofs.SpliceOracle
/-! Finite KL in bits: Gibbs, Pinsker, the mass bound, pairwise independence. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law Real
variable {A : Type} [Fintype A]

noncomputable def klb (P Q : A → ℝ) : ℝ := ∑ a, P a * logb 2 (P a / Q a)
theorem klb_nat (P Q : A → ℝ) : klb P Q * log 2 = ∑ a, P a * log (P a / Q a) := by
  have : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  rw [klb, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [logb]; field_simp

theorem log_pade {x : ℝ} (hx : 0 < x) : (x - 1) * (5 * x + 1) / (2 * x * (x + 2)) ≤ log x := by
  let g : ℝ → ℝ := fun y => log y - (y - 1) * (5 * y + 1) / (2 * y * (y + 2))
  have hd : ∀ y, 0 < y → HasDerivAt g ((y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2)) y := fun y hy => by
    have h1 := ((hasDerivAt_id' y).sub_const 1).mul (((hasDerivAt_id' y).const_mul 5).add_const 1)
    have h2 := ((hasDerivAt_id' y).const_mul 2).mul ((hasDerivAt_id' y).add_const 2)
    have h3 := (hasDerivAt_log hy.ne').sub (h1.div h2 (by simp only [Pi.mul_apply]; positivity))
    convert h3 using 1
    simp only [Pi.mul_apply]; field_simp; ring
  have g1 : g 1 = 0 := by simp [g]
  suffices 0 ≤ g x by simpa [g] using this
  rcases lt_trichotomy x 1 with h | h | h
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope g _ h
      (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
      fun y hy => hd y (by linarith [hy.1])
    have : (c - 1) ^ 3 / (c ^ 2 * (c + 2) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) (by linarith [hc.2])) (by positivity)
    rw [e, g1, div_nonpos_iff] at this
    rcases this with h' | h' <;> linarith [h'.1, h'.2]
  · rw [h, g1]
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope g _ h
      (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
      fun y hy => hd y (by linarith [hy.1])
    have : 0 ≤ (c - 1) ^ 3 / (c ^ 2 * (c + 2) ^ 2) :=
      div_nonneg (pow_nonneg (by linarith [hc.1]) _) (by positivity)
    rw [e, g1, div_nonneg_iff] at this
    rcases this with h' | h' <;> linarith [h'.1, h'.2]

theorem pt_pinsker {p q s η : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : 0 < p → 0 < q) (hs : s ^ 2 ≤ 1/4) :
    4 * η * ((p - q) * s) ≤ p * log (p / q) - p + q + 2 / 3 * η ^ 2 * (p + 2 * q) := by
  rcases hp.eq_or_lt with rfl | hp
  · have := mul_nonneg hq (sq_nonneg (1 + 2 * η * s))
    have := mul_nonneg (mul_nonneg hq (sq_nonneg η)) (sub_nonneg.2 hs)
    have := mul_nonneg hq (sq_nonneg η)
    simp; nlinarith
  · have hq := hac hp
    have h1 := mul_le_mul_of_nonneg_left (log_pade (div_pos hp hq)) hp.le
    have e : p * ((p / q - 1) * (5 * (p / q) + 1) / (2 * (p / q) * (p / q + 2)))
        = p - q + 3 / 2 * ((p - q) / (p + 2 * q)) ^ 2 * (p + 2 * q) := by field_simp; ring
    have e2 : p - q = (p - q) / (p + 2 * q) * (p + 2 * q) := by field_simp
    rw [e] at h1
    generalize (p - q) / (p + 2 * q) = z at *
    have hw : 0 < p + 2 * q := by positivity
    have h2 : 4 * η * (z * s) ≤ 3 / 2 * z ^ 2 + 2 / 3 * η ^ 2 := by
      nlinarith [sq_nonneg (3 * z - 4 * η * s), mul_nonneg (sq_nonneg η) (sub_nonneg.2 hs)]
    have h3 := mul_le_mul_of_nonneg_right h2 hw.le
    calc _ = 4 * η * (z * s) * (p + 2 * q) := by rw [e2]; ring
      _ ≤ _ := by linarith

variable {P Q : A → ℝ}
theorem gibbs (p0 : ∀ a, 0 ≤ P a) (q0 : ∀ a, 0 ≤ Q a) (ac : ∀ a, 0 < P a → 0 < Q a)
    (h : ∑ a, Q a ≤ ∑ a, P a) : 0 ≤ klb P Q := by
  have := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    pt_pinsker (η := 0) (s := 0) (p0 a) (q0 a) (ac a) (by norm_num)
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← klb_nat] at this
  exact nonneg_of_mul_nonneg_left (by linarith) (log_pos (by norm_num : (1:ℝ) < 2))

/-- Pinsker: KL ≤ 2η²/ln 2 bits moves every [0,1] test by at most η -/
theorem pinsker (p0 : ∀ a, 0 ≤ P a) (q0 : ∀ a, 0 ≤ Q a) (ac : ∀ a, 0 < P a → 0 < Q a)
    (p1 : ∑ a, P a = 1) (q1 : ∑ a, Q a = 1) {η : ℝ} (hη : 0 < η) (h : klb P Q * log 2 ≤ 2 * η ^ 2)
    (φ : A → ℝ) (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1) :
    |∑ a, P a * φ a - ∑ a, Q a * φ a| ≤ η := by
  have key : ∀ s : A → ℝ, (∀ a, s a ^ 2 ≤ 1/4) → ∑ a, (P a - Q a) * s a ≤ η := fun s hs => by
    have := Finset.sum_le_sum (s := Finset.univ) fun a _ => pt_pinsker (η := η) (p0 a) (q0 a) (ac a) (hs a)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← klb_nat, ← Finset.mul_sum, p1, q1] at this
    nlinarith
  have a := key (fun a => φ a - 1/2) fun a => by nlinarith [h0 a, h1 a]
  have b := key (fun a => 1/2 - φ a) fun a => by nlinarith [h0 a, h1 a]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, p1, q1] at a b
  rw [abs_le]; constructor <;> linarith

/-- the constants .84 and 2.1 -/
theorem const_84 {δ k : ℝ} (h : k ≤ 2 * δ ^ 2) : k * log 2 ≤ 2 * (0.84 * δ) ^ 2 := by
  nlinarith [log_two_lt_d9, log_two_gt_d9, sq_nonneg δ]
theorem const_21 {δ k : ℝ} (h : k ≤ 2.1 * δ ^ 2) : k * log 2 ≤ 2 * δ ^ 2 := by
  nlinarith [log_two_lt_d9, log_two_gt_d9, sq_nonneg δ]

/-- true mass ≥ δ and KL ≤ κ give reference mass ≥ 2^(-(κ+1)/δ) -/
theorem mass_bound (p0 : ∀ a, 0 ≤ P a) (q0 : ∀ a, 0 ≤ Q a) (ac : ∀ a, 0 < P a → 0 < Q a)
    (p1 : ∑ a, P a = 1) (q1 : ∑ a, Q a = 1)
    (S : Finset A) {δ κ : ℝ} (hδ : 0 < δ) (hS : δ ≤ ∑ a ∈ S, P a) (hκ : klb P Q ≤ κ) :
    (2:ℝ) ^ (-(κ + 1) / δ) ≤ ∑ a ∈ S, Q a := by
  obtain ⟨a0, h0, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hδ.trans_le hS).ne'
  have u0 : 0 < ∑ a ∈ S, Q a :=
    Finset.sum_pos' (fun a _ => q0 a) ⟨a0, h0, ac _ ((p0 a0).lt_of_ne h1.symm)⟩
  have u1 : ∑ a ∈ S, Q a ≤ 1 := q1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun a _ _ => q0 a
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ a ∈ S, Q a := ⟨_, rfl⟩
  rw [← hu] at u0 u1 ⊢
  have g := gibbs (Q := fun a => Q a / (2 * if a ∈ S then u else 1)) p0
    (fun a => by have := q0 a; split_ifs <;> positivity)
    (fun a h => by have := ac a h; split_ifs <;> positivity) (by
      calc _ ≤ ∑ a, (Q a / 2 + if a ∈ S then Q a / (2 * u) else 0) := Finset.sum_le_sum fun a _ => by
            have := q0 a; split_ifs <;> simp; positivity
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
              ← Finset.sum_div, q1, p1, ← hu]; field_simp; norm_num)
  have e : klb P (fun a => Q a / (2 * if a ∈ S then u else 1))
      = klb P Q + 1 + (∑ a ∈ S, P a) * logb 2 u := by
    rw [← p1, ← Finset.univ_inter S, ← Finset.sum_ite_mem, Finset.sum_mul, klb, klb,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases (p0 a).eq_or_lt with h | h
    · simp [← h]
    · have := ac a h
      rw [Finset.univ_inter, p1, div_div_eq_mul_div, mul_div_right_comm, logb_mul (by positivity)
        (by split_ifs <;> positivity), logb_mul (by norm_num) (by split_ifs <;> positivity)]
      split_ifs <;> simp <;> ring
  have l0 : logb 2 u ≤ 0 := logb_nonpos (by norm_num) u0.le u1
  rw [← le_logb_iff_rpow_le (by norm_num) u0, div_le_iff₀ hδ]
  nlinarith

/-- acc in [0,1]: the points at most δ below the mean have mass ≥ δ -/
theorem near_mean (p0 : ∀ a, 0 ≤ P a) (p1 : ∑ a, P a = 1) (φ : A → ℝ) (h0 : ∀ a, 0 ≤ φ a)
    (h1 : ∀ a, φ a ≤ 1) {δ : ℝ} (hδ1 : δ ≤ 1) :
    δ ≤ ∑ a ∈ Finset.univ.filter (fun a => ∑ b, P b * φ b - δ ≤ φ a), P a := by
  by_cases hm : ∑ b, P b * φ b - δ ≤ 0
  · rw [Finset.filter_true_of_mem fun a _ => hm.trans (h0 a), p1]; exact hδ1
  obtain ⟨m, e⟩ : ∃ m, m = ∑ b, P b * φ b := ⟨_, rfl⟩
  rw [← e] at hm ⊢
  have : m ≤ ∑ a, (P a * (m - δ) + if m - δ ≤ φ a then P a else 0) :=
    e.le.trans (Finset.sum_le_sum fun a _ => by
      have := p0 a; have := h1 a; split_ifs <;> nlinarith)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, p1, ← Finset.sum_filter] at this
  linarith

/-- second moment of the number of hits under pairwise independence -/
theorem TW.var {H I Y : Type} [Fintype H] [Fintype I] [Fintype Y] [Nonempty Y] {μ : Law H}
    {h : H → I → Y} (hw : TW μ h 2) (S : Finset Y) {u : ℝ} (hu : u = S.card / Fintype.card Y) :
    ∑ η, μ.w η * (∑ i, ((if h η i ∈ S then 1 else 0) - u)) ^ 2 ≤ Fintype.card I * u := by
  have one : ∀ i, ∑ η, μ.w η * (if h η i ∈ S then 1 else 0) = u := fun i => by
    have := hw.all_mem (fun _ => S) {i} (by simp)
    simpa [pr, ← hu] using this
  have two : ∀ i j, i ≠ j → ∑ η, μ.w η * ((if h η i ∈ S then 1 else 0) * (if h η j ∈ S then 1 else 0))
      = u * u := fun i j hij => by
    have := hw.all_mem (fun _ => S) {i, j} Finset.card_le_two
    rw [Finset.prod_pair hij, ← hu] at this
    rw [← this, pr]
    exact Finset.sum_congr rfl fun η _ => by by_cases a : h η i ∈ S <;> by_cases b : h η j ∈ S <;> simp [a, b]
  simp only [sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  have ex : ∀ j, ∑ η, μ.w η * (((if h η i ∈ S then 1 else 0) - u) * ((if h η j ∈ S then 1 else 0) - u))
      = ∑ η, μ.w η * ((if h η i ∈ S then 1 else 0) * (if h η j ∈ S then 1 else 0)) - u * u := fun j => by
    have : ∀ η, μ.w η * (((if h η i ∈ S then 1 else 0) - u) * ((if h η j ∈ S then 1 else 0) - u))
      = μ.w η * ((if h η i ∈ S then 1 else 0) * (if h η j ∈ S then 1 else 0))
        - μ.w η * (if h η i ∈ S then 1 else 0) * u - μ.w η * (if h η j ∈ S then 1 else 0) * u
        + μ.w η * (u * u) := fun η => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, one, μ.one]; ring
  simp only [ex]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [two i j hj.symm, sub_self]) (by simp)]
  have : ∀ η, (if h η i ∈ S then (1:ℝ) else 0) * (if h η i ∈ S then 1 else 0)
      = if h η i ∈ S then 1 else 0 := fun η => by split_ifs <;> simp
  simp only [this, one]; nlinarith

theorem Law.markov {H : Type} [Fintype H] (μ : Law H) (f : H → ℝ) (f0 : ∀ η, 0 ≤ f η) {c : ℝ}
    (p : H → Prop) (hp : ∀ η, p η → c ≤ f η) : μ.pr p * c ≤ ∑ η, μ.w η * f η := by
  rw [pr, Finset.sum_mul]
  exact Finset.sum_le_sum fun η _ => by
    split_ifs with e
    · exact mul_le_mul_of_nonneg_left (hp η e) (μ.nn η)
    · simpa using mul_nonneg (μ.nn η) (f0 η)

theorem TW.miss {H I Y : Type} [Fintype H] [Fintype I] [Fintype Y] [Nonempty Y] {μ : Law H}
    {h : H → I → Y} (hw : TW μ h 2) (S : Finset Y) {δ : ℝ}
    (hδ : 1 ≤ δ * (Fintype.card I * (S.card / Fintype.card Y))) :
    μ.pr (fun η => ∀ i, h η i ∉ S) ≤ δ := by
  have := (μ.markov _ (fun _ => sq_nonneg _) (c := (Fintype.card I * (S.card / Fintype.card Y)) ^ 2)
    (fun η => ∀ i, h η i ∉ S) fun η e => by simp [e]).trans (hw.var S rfl)
  have x0 : (0:ℝ) ≤ Fintype.card I * (S.card / Fintype.card Y) := by positivity
  generalize (Fintype.card I * (S.card / Fintype.card Y) : ℝ) = x at *
  have x1 : 0 < x := x0.lt_of_ne fun e => by rw [← e] at hδ; linarith
  by_contra hn
  nlinarith [mul_pos x1 x1, mul_lt_mul_of_pos_right (not_le.1 hn) (mul_pos x1 x1)]

#print axioms gibbs
#print axioms pinsker
#print axioms mass_bound
#print axioms near_mean
#print axioms TW.miss
end IncrementalProofs
