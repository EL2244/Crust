import LowerBounds.Seeds.Proof.Info
/-! # The information half: Jensen's inequality and the chain rule over the rounds -/
set_option linter.unusedSectionVars false

namespace LowerBounds.Seeds.Stock
open Finset Real LowerBounds.Entropy
open scoped Classical

section
variable {Ω S : Type*} [Fintype Ω] {w : Ω → ℝ}

/-- Jensen with weights 1_E: E[1_E ln(1/g)] ≥ A (ln A - ln Γ) for A = P(E) > 0 and E[g] ≤ Γ. -/
theorem jensen_event (hw : IsProb w) (E : Ω → Prop) (g : Ω → ℝ) (hg0 : ∀ ω, 0 ≤ g ω)
    (hg : ∀ ω, 0 < w ω → E ω → 0 < g ω) (Γ : ℝ) (hΓ : ∑ ω, w ω * g ω ≤ Γ)
    (hA : 0 < ∑ ω, w ω * ind (E ω)) :
    (∑ ω, w ω * ind (E ω)) * (Real.log (∑ ω, w ω * ind (E ω)) - Real.log Γ) ≤
      ∑ ω, w ω * (if E ω then -Real.log (g ω) else 0) := by
  have hi0 : ∀ ω, 0 ≤ ind (E ω) := fun ω => by unfold ind; split_ifs <;> norm_num
  have hi1 : ∀ ω, ind (E ω) ≤ 1 := fun ω => by unfold ind; split_ifs <;> norm_num
  obtain ⟨ω0, hω0⟩ : ∃ ω, 0 < w ω * ind (E ω) := by
    by_contra hcon; simp only [not_exists, not_lt] at hcon
    have := sum_nonpos fun ω (_ : ω ∈ univ) => hcon ω
    linarith
  have hE0 : E ω0 := by
    by_contra h; simp [ind, h] at hω0
  have hw0 : 0 < w ω0 := by simpa [ind, hE0] using hω0
  set A := ∑ ω, w ω * ind (E ω) with hAdef
  set Sg := ∑ ω, w ω * ind (E ω) * g ω with hSg
  have hSgpos : 0 < Sg := by
    have t : 0 < w ω0 * ind (E ω0) * g ω0 := mul_pos hω0 (hg ω0 hw0 hE0)
    refine t.trans_le (single_le_sum (f := fun ω => w ω * ind (E ω) * g ω) (fun ω _ =>
      mul_nonneg (mul_nonneg (hw.nonneg ω) (hi0 ω)) (hg0 ω)) (mem_univ ω0))
  have hSgΓ : Sg ≤ Γ := (sum_le_sum fun ω _ => by
    have := mul_le_mul_of_nonneg_left (hi1 ω) (hw.nonneg ω)
    nlinarith [hg0 ω, hw.nonneg ω, hi0 ω]).trans hΓ
  have key : ∀ ω, w ω * ind (E ω) * Real.log (g ω) + w ω * ind (E ω) * (Real.log A - Real.log Sg) ≤
      w ω * ind (E ω) * (g ω * A / Sg - 1) := by
    intro ω
    by_cases hE : E ω
    · rcases (hw.nonneg ω).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      have hgp := hg ω h0 hE
      have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hgp hA) hSgpos)
      rw [Real.log_div (mul_pos hgp hA).ne' hSgpos.ne', Real.log_mul hgp.ne' hA.ne'] at hl
      have hwi : 0 ≤ w ω * ind (E ω) := mul_nonneg (hw.nonneg ω) (hi0 ω)
      nlinarith
    · simp [ind, hE]
  have hs := sum_le_sum fun ω (_ : ω ∈ univ) => key ω
  rw [sum_add_distrib, ← sum_mul] at hs
  have hr : ∑ ω, w ω * ind (E ω) * (g ω * A / Sg - 1) = 0 := by
    have e : ∀ ω, w ω * ind (E ω) * (g ω * A / Sg - 1) = (A / Sg) * (w ω * ind (E ω) * g ω) - w ω * ind (E ω) :=
      fun ω => by ring
    rw [sum_congr rfl fun ω _ => e ω, sum_sub_distrib, ← mul_sum, ← hSg, ← hAdef]
    field_simp; ring
  rw [hr] at hs
  have hgoal : ∑ ω, w ω * (if E ω then -Real.log (g ω) else 0) = -∑ ω, w ω * ind (E ω) * Real.log (g ω) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun ω _ => by by_cases hE : E ω <;> simp [ind, hE]
  rw [hgoal]
  have hlog : Real.log Sg ≤ Real.log Γ := Real.log_le_log hSgpos hSgΓ
  nlinarith

/-- x ln x lies above its tangent at a. -/
theorem xlogx_tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    a * Real.log a + (Real.log a + 1) * (x - a) ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hx)
  rw [Real.log_div ha.ne' hx.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have h3 : x * (a / x - 1) = a - x := by field_simp
  rw [h3] at h2
  nlinarith

/-- 0.85 log2(0.85) ≥ -0.2, as 0.85 ln 0.85 ≥ -0.2 ln 2: (17/20)^17 * 16 ≥ 1. -/
theorem num_085 : -0.2 * Real.log 2 ≤ 0.85 * Real.log 0.85 := by
  have h1 : (1 : ℝ) ≤ (17 / 20) ^ 17 * 16 := by norm_num
  have h2 := Real.log_nonneg h1
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h2
  have h3 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h4 : (0.85 : ℝ) = 17 / 20 := by norm_num
  rw [h4]; push_cast at h2; linarith

/-- One round: A (ln A - ln Γ) ≥ (0.85 k - 0.2) ln 2 for 0.85 ≤ A, k ≥ 0, 0 < Γ ≤ 2^-k. -/
theorem round_num {A k Γ : ℝ} (hA : 0.85 ≤ A) (hk : 0 ≤ k) (hΓ0 : 0 < Γ)
    (hΓ : Γ ≤ (2 : ℝ) ^ (-k)) : (0.85 * k - 0.2) * Real.log 2 ≤ A * (Real.log A - Real.log Γ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlΓ : Real.log Γ ≤ -k * Real.log 2 := by
    have := Real.log_le_log hΓ0 hΓ
    rwa [Real.log_rpow two_pos] at this
  have hApos : 0 < A := by linarith
  have ht := xlogx_tangent hApos (show (0 : ℝ) < 0.85 by norm_num)
  have hl085 : -1 ≤ Real.log 0.85 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 0.85 by norm_num)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at this
    linarith
  have hn := num_085
  nlinarith [mul_nonneg hk hl2.le]
end

section
variable {Ω S : Type*} [Fintype Ω] {w : Ω → ℝ}

/-- The chain rule over the rounds: Σ_j I(σ; z_j | V_{<j}, L_j) ≤ H(σ | V_0) - H(σ | V_{<m}). -/
theorem chain_rounds (hw : IsProb w) {VT LT ZT : Type*} (σ : Ω → S) (Vc : ℕ → Ω → VT) (L : ℕ → Ω → LT)
    (z : ℕ → Ω → ZT) (m : ℕ) (hdet : ∀ j < m, Det (fun ω => ((Vc j ω, L j ω), z j ω)) (Vc (j + 1))) :
    ∑ j ∈ range m, MI w σ (z j) (fun ω => (Vc j ω, L j ω)) ≤ Hc w σ (Vc 0) - Hc w σ (Vc m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h1 := ih (fun j hj => hdet j (by omega))
    have h2 : Hc w σ (fun ω => (Vc m ω, L m ω)) ≤ Hc w σ (Vc m) := cond_mono hw (det_fst _ _)
    have h3 : Hc w σ (Vc (m + 1)) ≤ Hc w σ (fun ω => ((Vc m ω, L m ω), z m ω)) :=
      cond_mono hw (hdet m (by omega))
    have e : MI w σ (z m) (fun ω => (Vc m ω, L m ω)) = Hc w σ (fun ω => (Vc m ω, L m ω)) -
        Hc w σ (fun ω => ((Vc m ω, L m ω), z m ω)) := rfl
    linarith

/-- The information half of the bound: H(σ) ≥ m (0.85 k - 1.2) bits, given for each round a function
o*_j with P(z_j = o*_j(σ, V_{<j}, L_j)) ≥ 0.85 and a bound γ_j on the conditional probability of
every value of z_j given (V_{<j}, L_j) with E γ_j ≤ 2^-k. -/
theorem seed_A (hw : IsProb w) {VT LT ZT : Type*} (σ : Ω → S) (Vc : ℕ → Ω → VT) (L : ℕ → Ω → LT)
    (z : ℕ → Ω → ZT) (o : ℕ → S → VT × LT → ZT) (γ : ℕ → VT × LT → ℝ) (m : ℕ) (k : ℝ) (hk : 0 ≤ k)
    (hdet : ∀ j < m, Det (fun ω => ((Vc j ω, L j ω), z j ω)) (Vc (j + 1)))
    (hγ : ∀ j < m, ∀ ω a, mass w (fun ω => ((Vc j ω, L j ω), z j ω)) ((Vc j ω, L j ω), a) ≤
      γ j (Vc j ω, L j ω) * mass w (fun ω => (Vc j ω, L j ω)) (Vc j ω, L j ω))
    (hγ0 : ∀ j < m, ∀ ω, 0 ≤ γ j (Vc j ω, L j ω))
    (hguess : ∀ j < m, ∑ ω, w ω * γ j (Vc j ω, L j ω) ≤ (2 : ℝ) ^ (-k))
    (hfix : ∀ j < m, 0.85 ≤ ∑ ω, w ω * ind (z j ω = o j (σ ω) (Vc j ω, L j ω))) :
    m * (0.85 * k - 1.2) * Real.log 2 ≤ H w σ := by
  have round : ∀ j < m, (0.85 * k - 1.2) * Real.log 2 ≤ MI w σ (z j) (fun ω => (Vc j ω, L j ω)) := by
    intro j hj
    have hI := info_event (σ := σ) (W := fun ω => (Vc j ω, L j ω)) (z := z j) (o := o j) hw (γ j)
      (hγ j hj)
    have hpos : ∀ ω, 0 < w ω → z j ω = o j (σ ω) (Vc j ω, L j ω) → 0 < γ j (Vc j ω, L j ω) := by
      intro ω h0 _
      have h1 := hγ j hj ω (z j ω)
      have h2 : 0 < mass w (fun ω => ((Vc j ω, L j ω), z j ω)) ((Vc j ω, L j ω), z j ω) :=
        pa_pos hw (fun ω => ((Vc j ω, L j ω), z j ω)) h0
      have h3 := mass_nonneg hw (fun ω => (Vc j ω, L j ω)) (Vc j ω, L j ω)
      by_contra hc
      push Not at hc
      nlinarith
    have hA : 0 < ∑ ω, w ω * ind (z j ω = o j (σ ω) (Vc j ω, L j ω)) := by linarith [hfix j hj]
    have hJ := jensen_event hw (fun ω => z j ω = o j (σ ω) (Vc j ω, L j ω))
      (fun ω => γ j (Vc j ω, L j ω)) (hγ0 j hj) hpos _ (hguess j hj) hA
    have hΓ0 : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
    have hN := round_num (hfix j hj) hk hΓ0 le_rfl
    linarith
  have hc := chain_rounds hw σ Vc L z m hdet
  have hs : ∑ j ∈ range m, (0.85 * k - 1.2) * Real.log 2 ≤
      ∑ j ∈ range m, MI w σ (z j) (fun ω => (Vc j ω, L j ω)) :=
    sum_le_sum fun j hj => round j (mem_range.1 hj)
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  have h0 := Hc_nonneg hw σ (Vc m)
  have h1 := Hc_le_H hw σ (Vc 0)
  have : (m : ℝ) * ((0.85 * k - 1.2) * Real.log 2) = m * (0.85 * k - 1.2) * Real.log 2 := by ring
  linarith
end

section
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

theorem mass_pair_le (hw : IsProb w) {Y Zt : Type*} (Yv : Ω → Y) (z : Ω → Zt) (y : Y) (a : Zt) :
    mass w (fun ω => (Yv ω, z ω)) (y, a) ≤ mass w Yv y := by
  unfold mass
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw.nonneg _)
  intro ω h
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at h ⊢
  exact h.1

/-- The tower rule for an event: E[1{z = g(Y)}] = E[P(z = g(Y) | Y)]. -/
theorem tower (hw : IsProb w) {Y Zt : Type*} (Yv : Ω → Y) (z : Ω → Zt) (g : Y → Zt) :
    ∑ ω, w ω * (mass w (fun ω => (Yv ω, z ω)) (Yv ω, g (Yv ω)) / mass w Yv (Yv ω)) =
      ∑ ω, w ω * ind (z ω = g (Yv ω)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image Yv) (g := Yv)
      (fun ω _ => mem_image_of_mem Yv (mem_univ ω)),
    ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image Yv) (g := Yv)
      (fun ω _ => mem_image_of_mem Yv (mem_univ ω)) (f := fun ω => w ω * ind (z ω = g (Yv ω)))]
  refine sum_congr rfl fun y _ => ?_
  have e1 : ∀ ω ∈ univ.filter (fun ω => Yv ω = y),
      w ω * (mass w (fun ω => (Yv ω, z ω)) (Yv ω, g (Yv ω)) / mass w Yv (Yv ω)) =
      w ω * (mass w (fun ω => (Yv ω, z ω)) (y, g y) / mass w Yv y) := by
    intro ω h
    simp only [mem_filter, mem_univ, true_and] at h
    rw [h]
  rw [sum_congr rfl e1, ← sum_mul]
  have e2 : ∑ ω ∈ univ.filter (fun ω => Yv ω = y), w ω * ind (z ω = g (Yv ω)) =
      mass w (fun ω => (Yv ω, z ω)) (y, g y) := by
    unfold mass
    rw [Finset.sum_filter, Finset.sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : Yv ω = y <;> by_cases h2 : z ω = g y <;> simp [ind, h1, h2]
  rw [e2]
  change mass w Yv y * _ = _
  rcases (mass_nonneg hw Yv y).eq_or_lt with h | h
  · have : mass w (fun ω => (Yv ω, z ω)) (y, g y) = 0 :=
      le_antisymm (h ▸ mass_pair_le hw Yv z y (g y)) (mass_nonneg hw _ _)
    rw [← h, this]; simp
  · field_simp
end

end LowerBounds.Seeds.Stock
