import RimeCapped.Proof.Any.Check.Entries
import RimeCapped.Proof.Check.Moment
/-! # The tilt bound for a rest

Each entry has the tilt bound at all tilts up to that of the test of norms, since it stays over 1,000 grid steps wide. Independent sums keep the bound, so a rest
lies under twice a real Gaussian on all tilted exponentials of linear forms. -/
noncomputable section
namespace RimeCapped.Any.Check
open Classical Finset MeasureTheory ProbabilityTheory Real Common Common.Subgaussian Common.Spectrum Row RimeCapped.Check
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ}

abbrev Coord := Fin (5 * 256) ⊕ Place
def coords (y : Centre) : Coord → ℝ := Sum.elim y.1 y.2
/-- One value for each part. -/
def both (a b : ℝ) : Coord → ℝ := Sum.elim (fun _ => a) fun _ => b

theorem tilt_indep₂ {p1 p2 : PMF ℤ} {f : ℤ → ℝ} {v μ : Coord → ℝ} {C : ℝ≥0∞} (h1 : ∀ i, TiltAt p1 f (v (.inl i)) (μ (.inl i)) C)
    (h2 : ∀ i, TiltAt p2 f (v (.inr i)) (μ (.inr i)) C) :
    Tilt (indep₂ (fun _ => p1) fun _ => p2) (fun x => Sum.elim (fun i => f (x.1 i)) fun i => f (x.2 i)) v μ (C ^ 2816) := fun u => by
  have := TiltAt.pi (B := fun _ : Coord => ℤ) (P := Sum.elim (fun _ => p1) fun _ => p2) (f := fun _ => f) (v := v) (μ := μ) (C := fun _ => C)
    (by rintro (i | i); exacts [h1 i, h2 i]) u
  rw [pi_sum, prod_const, card_univ, show Fintype.card Coord = 2816 by simp only [Fintype.card_sum, Fintype.card_fin]] at this
  simp only [mean_bind, mean_map, pi_eq_each, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
  simpa only [Gauss.mean_indep₂, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using this

theorem tilt_grid {g σ w μ : ℝ} (hg : 1 ≤ g) (hσ : 0 < σ) (hμ : 0 ≤ μ) (h : 1 + 2 * μ * (w ^ 2 * g * σ ^ 2) ≤ σ ^ 2) :
    TiltAt (gauss (1024 * √g * σ)) (fun z => w * (z / 1024)) (w ^ 2 * g * σ ^ 2) μ (.ofReal (1 + Gauss.delta 1024)) := by
  have s : √g ^ 2 = g := sq_sqrt (by linarith)
  have e : (w / 1024) ^ 2 * (1024 * √g * σ) ^ 2 = w ^ 2 * g * σ ^ 2 := by rw [mul_pow, mul_pow, s]; ring
  have := tiltAt_gauss (s := 1024 * √g * σ) (a := 1024) (w / 1024) (by norm_num) hμ (by have := sqrt_pos.2 (one_pos.trans_le hg); positivity)
    (by rw [e, mul_pow, mul_pow, s, mul_assoc (1024 ^ 2)]; nlinarith [sq_pos_of_pos hσ])
  rw [e] at this
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using this

theorem tilt_entry (F : Fit G κ ℓ) {i : Party G} {S : Signers G} (hi : i ∈ S.1) (j : Entry G) (μ : Coord → ℝ)
    (hμ : ∀ c, 0 ≤ μ c ∧ μ c ≤ both G.ρ.ϑ1 G.ρ.ϑ2 c) :
    Tilt (exact j) (fun x => coords (weight i S j • real x)) (fun c => weight i S j ^ 2 * scaleOf j * both (G.σ1 ^ 2) (G.σ2 ^ 2) c) μ
      (.ofReal (1 + Gauss.delta 1024) ^ 2816) := by
  obtain ⟨σ1, σ2, -, -, r⟩ := F.widths
  have h := F.pieces
  by_cases hs : G.stock
  · rw [if_pos hs] at h
    obtain ⟨v1, v2, γ, none, -, -, t1, t2⟩ := h
    rcases j with U | X
    swap
    · exact (eq_empty_iff_forall_notMem.1 none _ X.2).elim
    have nine (c : Coord) : TiltAt (interval (-4) 8) (fun z => weight i S (.inl U) * z)
        (weight i S (.inl U) ^ 2 * scaleOf (.inl U : Entry G) * both (G.σ1 ^ 2) (G.σ2 ^ 2) c) (μ c) (.ofReal (1 + Gauss.delta 1024)) := by
      have z : μ c = 0 := le_antisymm ((hμ c).2.trans_eq (by rcases c with c | c; exacts [t1, t2])) (hμ c).1
      have b : both (G.σ1 ^ 2) (G.σ2 ^ 2) c = nineVar (0 : ℝ) := by
        rw [show nineVar (0 : ℝ) = 20 / 3 by norm_num [nineVar]]; rcases c with c | c; exacts [v1, v2]
      rw [z, b, scaleOf, γ, mul_one]
      exact (tiltAt_nine le_rfl (by simp) (by norm_num)).mono (ENNReal.ofReal_le_ofReal (by simpa using Gauss.delta_nonneg 1024))
    have := tilt_indep₂ (v := fun c => weight i S (.inl U) ^ 2 * scaleOf (.inl U : Entry G) * both (G.σ1 ^ 2) (G.σ2 ^ 2) c) (μ := μ)
      (fun c => nine (.inl c)) fun c => nine (.inr c)
    rw [exact, exactPiece, if_pos hs, Ladder.key_eq]
    refine Tilt.map.2 ?_
    convert this using 2 with x
    funext c
    rcases c with c | c <;> simp [coords, real]
  · rw [if_neg hs] at h
    have e : exact j = indep₂ (fun _ => gauss (1024 * √(scaleOf j) * G.σ1)) fun _ => gauss (1024 * √(scaleOf j) * G.σ2) := by
      rcases j with U | X
      · rw [exact, exactPiece, if_neg hs]; rfl
      · rfl
    have step {σ σ' ϑ m : ℝ} (hr : σ' ^ 2 = restVar i S * σ ^ 2) (hm : 0 ≤ m ∧ m ≤ ϑ) (h : 1 + 2 * (ϑ * σ' ^ 2) ≤ σ ^ 2) :
        1 + 2 * m * (weight i S j ^ 2 * scaleOf j * σ ^ 2) ≤ σ ^ 2 := by
      have a := mul_le_mul_of_nonneg_right (entry_le F i S j) (sq_nonneg σ)
      have b := mul_le_mul hm.2 (a.trans_eq hr.symm) (by have := one_le_scaleOf F j; positivity) (hm.1.trans hm.2)
      linarith
    rw [e]
    have := tilt_indep₂ (v := fun c => weight i S j ^ 2 * scaleOf j * both (G.σ1 ^ 2) (G.σ2 ^ 2) c) (μ := μ)
      (fun c => tilt_grid (one_le_scaleOf F j) σ1 (hμ _).1 (step (r i S hi).1 (hμ (.inl c)) (h _ (.head _)).1))
      fun c => tilt_grid (one_le_scaleOf F j) σ2 (hμ _).1 (step (r i S hi).2 (hμ (.inr c)) (h _ (.tail _ (.head _))).1)
    convert this using 2 with x
    funext c
    rcases c with c | c <;> simp [coords, real]

/-- The factors of all entries and coefficients multiply to at most 2. -/
theorem factor_le {N n : ℕ} (hN : N ≤ 2 ^ 16) (hn : n ≤ 2 * 2 ^ N) : (ENNReal.ofReal (1 + Gauss.delta 1024) ^ 2816) ^ n ≤ 2 := by
  have N' : (N : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hN
  have n' : (n : ℝ) ≤ 2 * 2 ^ N := by exact_mod_cast hn
  have d : Gauss.delta 1024 ≤ (2 : ℝ) ^ (-((N + 20 : ℕ) : ℝ)) := Gauss.delta_le_rpow (by norm_num) (by linarith [Gauss.pi_sq_gt]) (by
    push_cast; nlinarith [Gauss.pi_sq_gt, log_two_lt_d9, log_pos one_lt_two])
  have d0 := Gauss.delta_nonneg 1024
  rw [rpow_neg zero_le_two, rpow_natCast, pow_add, inv_eq_one_div, le_div_iff₀ (by positivity)] at d
  rw [← pow_mul, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_ofNat 2]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith)
    (show _ ≤ exp (Gauss.delta 1024) by linarith [add_one_le_exp (Gauss.delta 1024)]) _).trans ?_)
  rw [← exp_nat_mul, ← exp_log two_pos]
  exact exp_le_exp.2 (by push_cast; nlinarith [log_two_gt_d9, mul_le_mul_of_nonneg_left n' d0])

theorem tilt_rest (F : Fit G κ ℓ) {i : Party G} {S : Signers G} (hi : i ∈ S.1) :
    Tilt (Subgaussian.pi exact) (fun z => coords ((keyOf z).rest i S)) (both (G.ρ.σ1 ^ 2) (G.ρ.σ2 ^ 2)) (both G.ρ.ϑ1 G.ρ.ϑ2) 2 := by
  obtain ⟨-, -, -, ϑ1, ϑ2, -⟩ := F.row.1.pieces
  have r := F.widths.2.2.2.2 i S hi
  have := Tilt.sum (fun j c => mul_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_scaleOf F j)))
    (by rcases c with c | c <;> exact sq_nonneg _)) (tilt_entry F hi) univ _ fun c => ⟨by rcases c with c | c; exacts [ϑ1, ϑ2], le_rfl⟩
  rw [prod_const, card_univ] at this
  convert this.mono (factor_le F.row.2.2.2 card_entry) using 2 with z
  · funext c
    rw [rest_eq, Finset.sum_apply]
    rcases c with c | c <;> simp only [coords, Sum.elim_inl, Sum.elim_inr, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  · funext c
    rw [Finset.sum_apply, ← sum_mul, ← restVar_eq]
    rcases c with c | c; exacts [r.1, r.2]

/-- All exponentials of linear forms, under the tilt by the test of norms. -/
theorem linear_of_tilt {ρ : Row} {X : Type} {P : PMF X} {φ : X → Centre} {C : ℝ≥0∞} (σ1 : 0 < ρ.σ1) (σ2 : 0 < ρ.σ2)
    (ϑ1 : 0 ≤ ρ.ϑ1) (ϑ2 : 0 ≤ ρ.ϑ2) (h : Tilt P (fun x => coords (φ x)) (both (ρ.σ1 ^ 2) (ρ.σ2 ^ 2)) (both ρ.ϑ1 ρ.ϑ2) C) (l : Centre →ₗ[ℝ] ℝ) :
    mean P (fun x => .ofReal (exp (-ρ.excess (φ x) + l (φ x)))) ≤
      C * ∫⁻ y, .ofReal (exp (-ρ.excess y + l y)) ∂(normal 5 ρ.σ1).prod (normal 6 ρ.σ2) := by
  obtain ⟨a, ha⟩ := linear_eq l
  have e (y : Centre) : ENNReal.ofReal (exp (-ρ.excess y + l y)) = .ofReal (exp ρ.B) *
      (.ofReal (exp (∑ i, (-ρ.ϑ1 * y.1 i ^ 2 + a.1 i * y.1 i))) * .ofReal (exp (∑ i, (-ρ.ϑ2 * y.2 i ^ 2 + a.2 i * y.2 i)))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, ha, excess, energy, energy,
      sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    congr 2; ring
  have block {n : ℕ} {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 ≤ μ) (a : Vec n ℝ) :
      ∫⁻ y, .ofReal (exp (∑ i, (-μ * y i ^ 2 + a i * y i))) ∂normal n σ = .ofReal (∏ i, normalTilt (σ ^ 2) μ (a i)) := by
    simp only [ofReal_exp_sum]
    rw [normal, lintegral_pi_prod _ (f := fun i y => .ofReal (exp (-μ * y ^ 2 + a i * y))) fun i => by fun_prop,
      ENNReal.ofReal_prod_of_nonneg fun i _ => normalTilt_nonneg ..]
    simp only [lintegral_tilt (sq_pos_of_pos hσ) hμ]
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_prod_mul
    (f := fun y : Vec 5 ℝ => .ofReal (exp (∑ i, (-ρ.ϑ1 * y i ^ 2 + a.1 i * y i))))
    (g := fun y : Vec 6 ℝ => .ofReal (exp (∑ i, (-ρ.ϑ2 * y i ^ 2 + a.2 i * y i)))) (by fun_prop) (by fun_prop), block σ1 ϑ1, block σ2 ϑ2, mean_mul,
    mul_left_comm C, ← ENNReal.ofReal_mul (prod_nonneg fun i _ => normalTilt_nonneg ..)]
  have := h (coords a)
  simp only [Fintype.sum_sum_type, Fintype.prod_sum_type, coords, both, Sum.elim_inl, Sum.elim_inr, exp_add, ENNReal.ofReal_mul (exp_pos _).le] at this
  exact mul_le_mul_right this _

theorem moment (F : Fit G κ ℓ) {i : Party G} {S : Signers G} (hi : i ∈ S.1) {I : Places G.ρ.m} {c : Challenge} (h : Admissible I c) :
    mean (Subgaussian.pi exact) (fun z => .ofReal (exp (G.ρ.χ * nu I c ((keyOf z).rest i S) ^ 2 - G.ρ.excess ((keyOf z).rest i S)))) ≤
      2 * .ofReal (exp G.ρ.Ω0) := by
  obtain ⟨σ1, σ2, -, ϑ1, ϑ2, -⟩ := F.row.1.pieces
  obtain ⟨L, hL⟩ := nu_squares F.row.1 I c
  have := squares (h := fun y => -G.ρ.excess y) (by unfold excess energy; fun_prop)
    (fun l => l.continuous_of_finiteDimensional.measurable) (linear_of_tilt σ1 σ2 ϑ1 ϑ2 (tilt_rest F hi)) L univ 0
  simp only [LinearMap.zero_apply, add_zero, ← hL, neg_add_eq_sub] at this
  exact this.trans (mul_le_mul_right h _)
end RimeCapped.Any.Check
