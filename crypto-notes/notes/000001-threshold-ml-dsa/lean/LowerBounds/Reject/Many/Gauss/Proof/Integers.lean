import LowerBounds.Reject.Many.Gauss.Statement
import LowerBounds.Reject.Many.Gauss.Proof.Chain
import LowerBounds.Reject.Discrete.Proof.TiltBound
/-! # Many challenges on the integers -/
noncomputable section
namespace LowerBounds.Reject.Many.Gauss.Integers
open Real Common Function
open LowerBounds.Reject.Gauss (Weights level rarity discount level_pos)
open LowerBounds.Reject.Discrete (Model honest gain blur drift prod_le_pow_of_sum_le)
open scoped ENNReal

variable {T R n K : ℕ} {D : Type} {M : MModel T R n K D}

/-- Bounds for one party at each challenge multiply along the chain, at `K` times the error. -/
theorem pass_le_prod (ht : ∀ k, (M.one k).TestOk) {ρ : Fin T → ℝ} {lam ε : ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hlam : 0 ≤ lam)
    (hε : 0 ≤ ε) (hlt : lam * (K * ε) < 1) (hk : M.KeyFree ε)
    (hstep : ∀ k j B G, (∀ i, (M.one k).Allowed i (B i)) → B j = honest →
      (M.one k).pass B ≤ ENNReal.ofReal (ρ j) * mean (M.one k).data ((M.one k).best B j) +
        ENNReal.ofReal lam * (M.one k).simError j B G) :
    M.passHonest ≤ K * ENNReal.ofReal (∏ j, ρ j / (1 - lam * (K * ε))) := by
  refine chain_many (fun j B => ∀ k, (M.one k).Allowed j B) honest (fun j k => (M.one k).allowed_honest j)
    (fun k B => (M.one k).pass B) (fun k B hB => Model.pass_le_one (ht k) fun i => hB i k) hρ hlam hε hlt
    fun j B hB hj k S hS => ?_
  obtain ⟨G, herr⟩ := hk j B hB hj
  refine (hstep k j B (G k) (fun i => hB i k) hj).trans (add_le_add (mul_le_mul_right ?_ _)
    (mul_le_mul_right ((Finset.single_le_sum (f := fun k => (M.one k).simError j B (G k)) (fun _ _ => zero_le)
      (Finset.mem_univ k)).trans herr) _))
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨y, hy, h⟩ := Model.reach_best j (ht k) (fun i => hB i k) (δ := δ) (by exact_mod_cast hδ.ne')
  exact h.trans (add_le_add_left (hS y fun _ => hy) _)

theorem lowerBound_holds : LowerBound := by
  intro T R n K D M k₀ ρ τ σ lo ε b₀ cut κ w hM hτ hw hlo hε hk hσ hσ2 hwid hK hx hκ0 hκ2 hκb
  have ht := fun k => (hM k).1
  have hK1 : (0 : ℝ) < K := by exact_mod_cast k₀.pos
  have hKε : 0 < K * ε := by positivity
  set M₀ := M.one k₀
  set x := gain (K * ε) cut (R * n) σ with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hKε) (by positivity)
  have hx1 : 0 < 1 - x := sub_pos.2 hx
  rcases hκ0.eq_or_lt with rfl | hκ
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((exp (M₀.extra τ σ - 0) / (1 - x) ^ 2) ^ T) := by
      refine ENNReal.one_le_ofReal.2 (one_le_pow₀ ?_)
      have : 1 ≤ exp (M₀.extra τ σ - 0) := one_le_exp (by rw [sub_zero]; unfold Model.extra; positivity)
      rw [one_le_div (by positivity)]; nlinarith
    exact sum_le_mul (fun k => (M.one k).passHonest) fun k => (Model.pass_le_one (ht k) (M.one k).allowed_honest).trans h1
  have hK0 : 0 < cut := (Model.drift_nonneg _ σ lo).trans_lt hK
  have hβ : 0 < 1 - drift (R * n) σ lo / cut := by rw [sub_pos, div_lt_one hK0]; exact hK
  have hL := level_pos hK0
  have hη : 0 < x / (1 - x) := by positivity
  have hkept : ∀ j, 0 ≤ M₀.kept ρ j τ σ lo cut κ w := fun j => by
    have := (M₀.smooth ρ σ).inverse_nonneg j hτ hw
    unfold Model.kept; positivity
  have hl : (1 + 1 / (x / (1 - x))) * (1 + √(rarity cut * blur (R * n) σ)) ^ 2 * (K * ε) = x := by
    have : (1 + √(rarity cut * blur (R * n) σ)) ^ 2 * (K * ε) = x ^ 2 := by
      rw [hxd, gain, mul_pow, sq_sqrt hKε.le]; ring
    rw [mul_assoc, this]; field_simp; ring
  have main := pass_le_prod ht (ρ := fun j => (1 + x / (1 - x)) * M₀.kept ρ j τ σ lo cut κ w)
    (fun j => mul_nonneg (by positivity) (hkept j)) (by positivity) hε.le (hl.trans_lt hx) hk
    fun k j B G hB hj => Model.step j (hM k).2.1
      ((M.one k).one_party ρ j (hM k).2.1 hτ (hM k).2.2.1 hw hσ hσ2 hlo ((hM k).2.2.2 j).1 ((hM k).2.2.2 j).2.1 hwid hK
        hκ hκ2 hη) hB hj G
  refine main.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
  have e : ∀ j, (1 + x / (1 - x)) * M₀.kept ρ j τ σ lo cut κ w / (1 - x) = M₀.kept ρ j τ σ lo cut κ w / (1 - x) ^ 2 :=
    fun j => by field_simp; ring
  simp_rw [hl, e]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
  exact div_le_div_of_nonneg_right (Model.prod_kept_le (hM k₀).2.1 hτ hw hσ hσ2 hlo (hM k₀).2.2.2 hK hκ hκ2 hκb)
    (by positivity)

theorem tiltBound_holds : TiltBound := by
  intro T R n K D M k₀ τ c ε b₀ l κ ρ w hM hτ hcol hw hw0 hρ hc0 hT hb hW hε hk hl hx hκ hκ2 hκb
  have ht := fun k => (hM k).1
  have hK1 : (0 : ℝ) < K := by exact_mod_cast k₀.pos
  have hKε : 0 < K * ε := by positivity
  set M₀ := M.one k₀
  have h := (hM k₀).2.1
  obtain ⟨x, hxd⟩ : ∃ x, x = √(K * ε) * (1 + exp (l ^ 2 / 2)) := ⟨_, rfl⟩
  rw [← hxd] at hx ⊢
  have hx0 : 0 < x := hxd ▸ mul_pos (sqrt_pos.2 hKε) (by positivity)
  have hx1 : 0 < 1 - x := sub_pos.2 hx
  have hη : 0 < x / (1 - x) := by positivity
  have ha := M₀.added_nonneg (ρ := ρ) (w := w) hτ hc0 hl
  have hm : ∀ j, 0 ≤ M₀.mainTerm j τ l κ ρ w := fun j => by
    have hd := Model.discount_pos hτ hw
    have hd1 : 0 ≤ 1 / discount n τ w - 1 := by
      rw [sub_nonneg, le_div_iff₀ hd, one_mul]; exact Model.discount_le_one hτ hw
    have : 0 < ∏ r, M₀.scale j τ ρ w r ^ w r :=
      Finset.prod_pos fun r _ => rpow_pos_of_pos (M₀.scale_pos j hτ hw hw0 hρ r) _
    unfold Model.mainTerm; positivity
  have hl' : (1 + 1 / (x / (1 - x))) * (1 + exp (l ^ 2 / 2)) ^ 2 * (K * ε) = x := by
    have : (1 + exp (l ^ 2 / 2)) ^ 2 * (K * ε) = x ^ 2 := by rw [hxd, mul_pow, sq_sqrt hKε.le]; ring
    rw [mul_assoc, this]; field_simp; ring
  have main := pass_le_prod ht
    (ρ := fun j => (1 + x / (1 - x)) * (M₀.mainTerm j τ l κ ρ w + M₀.added τ c l ρ w) * exp (R * n / 2 ^ 112))
    (fun j => by have := hm j; positivity) (by positivity) hε.le (hl'.trans_lt hx) hk
    fun k j B G hB hj => Model.step j (hM k).2.1 ((M.one k).one_party_tilt j (hM k).2.1 hτ (hM k).2.2
      (fun d => hcol d k) hw hw0 hρ hc0 (hT j) hW hl hκ hκ2 hη) hB hj G
  refine main.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
  have e : ∀ j, (1 + x / (1 - x)) * (M₀.mainTerm j τ l κ ρ w + M₀.added τ c l ρ w) * exp (R * n / 2 ^ 112) / (1 - x) =
      (M₀.mainTerm j τ l κ ρ w + M₀.added τ c l ρ w) * (exp (R * n / 2 ^ 112) / (1 - x) ^ 2) := fun j => by
    field_simp; ring
  simp_rw [hl', e]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Model.keeps,
    mul_div_assoc _ (exp _), mul_pow, add_assoc]
  refine mul_le_mul_of_nonneg_right (prod_le_pow_of_sum_le (add_pos_of_pos_of_nonneg (exp_pos _) ha)
    (fun j => add_nonneg (hm j) ha) ?_) (by positivity)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  refine add_le_add_left ((Finset.sum_le_sum fun j _ => M₀.mainTerm_le j h hτ hw hw0 hρ hb hl hκ hκ2 hκb).trans ?_) _
  rw [← Finset.mul_sum, exp_add (_ + _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (M₀.sum_shares_le h hw hκ hκ2) (exp_pos _).le

end LowerBounds.Reject.Many.Gauss.Integers
