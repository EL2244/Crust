import Ml87.Glaze.Game.Proof.Untested.StrictNearSums
import Ml87.Glaze.Game.Proof.Untested.Moment
import Ml87.Glaze.Game.Proof.Premises.Top
import Ml87.Glaze.Common.Tools.GaussReject
-- A copy of `Glaze.Game.Proof.Untested.StrictNearMass` at the constants of ML-DSA-87.
/-! # All rules: a release beside the simulated one -/
noncomputable section
namespace Glaze.Game.Untested.Proof.StrictNear
open Common hiding Vec
open Common.KeyOnly MeasureTheory Function Classical JointTest Glaze.Game.Run Glaze.Game.Prem Glaze.Game.Run.Passing Real
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {R : Rotation} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} (G : Gate ρ) (pick : Common.Vec 8 Fq → Option Chal)

/-- The moment of order 64 that a release is allowed. -/
def allowed : ℝ≥0∞ := .ofReal (exp (64 * releasePrice 64 (2 ^ (-40.5 : ℝ)) 1))
/-- The rest on the real scale. -/
abbrev onReals (ρ : Row) (x : Pair) : RealPair := (ρ.D : ℝ)⁻¹ • real x
/-- A pass of one signer is a rejection step, up to a weight with a small moment. -/
theorem release_one (r : ρ ∈ rows) {c : Chal} (s : Signer A ρ.B ρ.dev (partyAt ρ x κ c)) : ∃ Ξ : Pair → ℤ → ℝ≥0∞,
    (∀ t v, mean (coset ρ A (-shifted c (onReals ρ x)) t) (Ξ · v ^ (64 : ℝ)) ≤ allowed) ∧ ∀ (w : Twist R) y v,
      mean ρ.coin (fun E => ind (E.2 = true) * (Prem.drawn ρ A x κ w c).map (·.2.2) (y, v - E.1)) ≤
        .ofReal Numbers.es * inside (image A y) * top ρ 1 v * coset ρ A (-shifted c (onReals ρ x)) (image A y) y * Ξ y v := by
  obtain ⟨Ξ, h1, h2⟩ := release_mass (ι := Fin 1) (P := fun _ => partyAt ρ x κ c) (fun _ => s) (rowFacts r).B (m := 1) (by simp) (by norm_num)
    (α := 64) (by norm_num)
  refine ⟨fun y v => Ξ (fun _ => (Proof.partsEquiv ℤ).symm y) v, fun t v => le_trans (le_of_eq ?_) (h1 (fun _ => t) v), fun w y v => ?_⟩
  · rw [mean, mean, tsum_pair, ← (Equiv.funUnique (Fin 1) Coef).symm.tsum_eq]
    refine tsum_congr fun y => ?_
    rw [indep_apply, Fin.prod_univ_one, coset, coset_apply r s]
    exact congrArg (fun z => _ * Ξ (fun _ => z) v ^ (64 : ℝ)) ((Proof.partsEquiv ℤ).symm_apply_apply y)
  · obtain ⟨y, rfl⟩ := (Proof.partsEquiv ℤ).surjective y
    have := h2 (fun _ => y) v
    rw [sumMass_one, Fintype.card_fin, pow_one, Fin.prod_univ_one, Fin.prod_univ_one, ← show uncut ρ 1 = _ from uncut_eq (ι := Fin 1) ρ,
      ← coset_apply r s] at this
    dsimp only
    rw [Equiv.symm_apply_apply, mean_ind_snd _ true fun e => (Prem.drawn ρ A x κ w c).map (·.2.2) (Proof.partsEquiv ℤ y, v - e)]
    refine le_trans (le_of_eq ?_) ((terms_subset (Set.subset_univ (Set.Ico 0 (ρ.chain : ℤ))) _ v).trans this)
    rw [← coin_terms]
    exact tsum_congr fun e => congrArg _ (drawn_pair s.honest w y _)

/-- Score and coin of one attempt. A plain pass shows the nonce and the sum. -/
def step (A : Mat) (x : Pair) (z : Run.Listed × Drawn) : PMF (Option (Pair × ℤ)) :=
  (pick (image A z.2.2)).elim (.pure none) fun c => (scored ρ x z.1.1.κ z.2.1.2 c).bind fun θ => ρ.coin.map fun E =>
    if Plain G (E.1 + θ, E.2) then some (z.2.2, E.1 + θ) else none
/-- The attempt. -/
def shownAt (R : Rotation) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) : PMF (Option (Pair × ℤ)) :=
  R.twist.bind fun w => (Passing.front ρ A x κ w).bind (step G pick A x)
/-- The simulated attempt, where the sum has the distribution `V`. -/
def feignedAt (ρ : Row) (A : Mat) (x : Pair) (V : PMF ℤ) (a : ℝ≥0∞) : PMF (Option (Pair × ℤ)) :=
  inside.bind fun t => (pick t).elim (.pure none) fun c => (biased a).bind fun b =>
    if b then (coset ρ A (-shifted c (onReals ρ x)) t).bind fun y => V.map fun v => some (y, v) else .pure none
theorem mean_step (z) (φ : Option (Pair × ℤ) → ℝ≥0∞) : mean (step G pick A x z) φ = (pick (image A z.2.2)).elim (φ none) fun c =>
    mean (scored ρ x z.1.1.κ z.2.1.2 c) fun θ => mean ρ.coin fun E => φ (if Plain G (E.1 + θ, E.2) then some (z.2.2, E.1 + θ) else none) := by
  unfold step
  cases pick (image A z.2.2) <;> simp only [Option.elim_none, Option.elim_some, mean_pure, mean_bind, mean_map]
theorem mean_feignedAt {V : PMF ℤ} {a : ℝ≥0∞} (a1 : a ≤ 1) (φ : Option (Pair × ℤ) → ℝ≥0∞) : mean (feignedAt pick ρ A x V a) φ =
    mean inside fun t => (pick t).elim (φ none) fun c =>
      a * mean (coset ρ A (-shifted c (onReals ρ x)) t) (fun y => mean V fun v => φ (some (y, v))) + (1 - a) * φ none := by
  rw [feignedAt, mean_bind]
  refine congrArg _ (funext fun t => ?_)
  cases pick t <;> simp [mean_bind, mean_biased, mean_map, min_eq_left a1]

variable (r : ρ ∈ rows) (hA : Smooth A) (key : (ρ.checked x κ).Passes 60 54.9 0.0159925) (fit : ∀ t c, pick t = some c → Fit c)
include r hA key fit
omit G in
theorem at_pick (w : Twist R) (G : ℤ × Bool → Prop) : mean (Passing.front ρ A x κ w) (fun z => TwiceRate.atPick pick ρ A x z fun _ θ =>
    mean ρ.coin fun E => ind (G (E.1 + θ, E.2))) ≤
      .ofReal Numbers.es * (mean inside (fun t => ind (pick t ≠ none)) * mean (total ρ 1) fun v => ind (G v)) := by
  rw [mean_total]
  exact (TwiceRate.pick_within pick (fun t c e => signer r hA key (fit t c e)) w _).1
omit fit in
theorem void_le (w : Twist R) : mean (Passing.front ρ A x κ w) (fun z => ind (pick (image A z.2.2) = none)) ≤
    .ofReal Numbers.es * mean inside fun t => ind (pick t = none) := by
  obtain ⟨c, f⟩ := exists_fit
  have := at_pick (fun t => if pick t = none then some c else none) r hA key (fun t c' e => by split_ifs at e; cases e; exact f) w fun _ => True
  simp only [ind_pos trivial, mean_const, mul_one, TwiceRate.atPick] at this
  refine (le_of_eq (congrArg _ (funext fun z => ?_))).trans (this.trans_eq (congrArg _ (congrArg _ (funext fun t => ind_congr (by simp)))))
  by_cases h : pick (image A z.2.2) = none
  · rw [if_pos h, ind_pos h]; rfl
  · rw [if_neg h, ind_neg h]; rfl
theorem none_le {a Z : ℝ≥0∞} (a1 : a ≤ 1) (Z1 : 1 ≤ Z) (h : mean (total ρ 1) (fun v => ind ¬ Plain G v) ≤ Z * (1 - a)) (V : PMF ℤ) :
    shownAt G pick R A x κ none ≤ .ofReal Numbers.es * Z * feignedAt pick ρ A x V a none := by
  have e : feignedAt pick ρ A x V a none = mean inside (fun t => ind (pick t = none)) + mean inside (fun t => ind (pick t ≠ none)) * (1 - a) := by
    rw [← mean_ind_eq, mean_feignedAt pick a1, ← mean_mul_const, ← mean_add]
    refine congrArg _ (funext fun t => ?_)
    cases pick t <;> simp [ind]
  rw [e, ← mean_ind_eq, shownAt, mean_bind]
  refine mean_le _ fun w _ => ?_
  calc _ = mean (Passing.front ρ A x κ w) fun z => ind (pick (image A z.2.2) = none) + TwiceRate.atPick pick ρ A x z fun _ θ =>
        mean ρ.coin fun E => ind ¬ Plain G (E.1 + θ, E.2) := by
        rw [mean_bind]
        refine congrArg _ (funext fun z => ?_)
        rw [mean_step, TwiceRate.atPick]
        cases pick (image A z.2.2) with
        | none => simp [ind]
        | some c =>
          rw [ind_neg (Option.some_ne_none c), zero_add]
          exact mean_congr _ fun θ _ => mean_congr _ fun E _ => ind_congr ite_eq_right_iff |>.trans (ind_congr (by simp))
    _ ≤ .ofReal Numbers.es * mean inside (fun t => ind (pick t = none)) +
        .ofReal Numbers.es * (mean inside (fun t => ind (pick t ≠ none)) * (Z * (1 - a))) := by
        rw [mean_add]
        exact add_le_add (void_le pick r hA key w) ((at_pick pick r hA key fit w fun v => ¬ Plain G v).trans (by gcongr))
    _ ≤ _ := by
        rw [mul_assoc, ← mul_add, mul_add Z, mul_left_comm Z]
        gcongr
        exact le_mul_of_one_le_left' Z1
omit r hA key fit in
theorem some_eq (y : Pair) (v : ℤ) : shownAt G pick R A x κ (some (y, v)) ≤ (pick (image A y)).elim 0 fun c => ind (G.span (v - owed ρ)) *
    mean R.twist fun w => mean ρ.coin fun E => ind (E.2 = true) * (Prem.drawn ρ A x κ w c).map (·.2.2) (y, v - E.1) := by
  rw [← mean_ind_eq, shownAt, mean_bind]
  simp only [mean_bind, mean_step]
  cases e : pick (image A y) with
  | none =>
    refine mean_le _ fun w _ => mean_le _ fun z _ => ?_
    cases e' : pick (image A z.2.2) with
    | none => simp [ind]
    | some c =>
      refine mean_le _ fun θ _ => mean_le _ fun E _ => (ind_neg fun h => ?_).le
      split_ifs at h
      cases h
      rw [e] at e'; cases e'
  | some c =>
    rw [Option.elim_some, ← mean_mul]
    refine mean_mono _ fun w _ => ?_
    calc _ ≤ mean (Passing.front ρ A x κ w) fun z => mean (scored ρ x z.1.1.κ z.2.1.2 c) fun θ => mean ρ.coin fun E =>
          ind (G.span (v - owed ρ)) * (ind (E.2 = true) * ind ((z.2.2, θ) = (y, v - E.1))) := by
          refine mean_mono _ fun z _ => ?_
          cases e' : pick (image A z.2.2) with
          | none => simp [ind]
          | some c' =>
            by_cases same : z.2.2 = y
            · rw [same, e] at e'; cases e'
              refine mean_mono _ fun θ _ => mean_mono _ fun E _ => ?_
              rw [← ind_and, ← ind_and]
              refine ind_mono fun h => ?_
              split_ifs at h with p
              cases h
              exact ⟨p.2, p.1, by rw [add_sub_cancel_left]⟩
            · refine mean_le _ fun θ _ => (mean_le _ fun E _ => (ind_neg fun h => ?_).le).trans zero_le
              split_ifs at h
              cases h
              exact same rfl
      _ = _ := by
          simp only [← mean_ind_eq (PMF.map ..), Passing.front, Prem.drawn, mean_map, mean_bind, mean_bind', mean_pure', ← mean_mul]
          rw [mean_comm ρ.coin]
          refine congrArg _ (funext fun p => ?_)
          rw [mean_comm ρ.coin]
          exact congrArg _ (funext fun d => mean_comm ..)
/-- **The moment of one attempt.** -/
theorem moment_at {Z : ℝ≥0∞} (Z1 : 1 ≤ Z) (Zt : Z ≠ ⊤) (h : ideal G + mean (total ρ 1) (fun v => ind ¬ Plain G v) ≤ Z) (i0 : ideal G ≠ 0) :
    ∃ V : PMF ℤ, renyi 64 (shownAt G pick R A x κ) (feignedAt pick ρ A x V (ideal G / Z)) ≤ (.ofReal Numbers.es * Z) ^ (64 : ℝ) * allowed := by
  have Z0 : Z ≠ 0 := (one_pos.trans_le Z1).ne'
  have le : ideal G ≤ Z := le_self_add.trans h
  have it : ideal G ≠ ⊤ := ne_top_of_le_ne_top Zt le
  have a1 : ideal G / Z ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
  have one : 1 ≤ allowed := ENNReal.one_le_ofReal.2 (one_le_exp (by unfold releasePrice; positivity))
  let V : PMF ℤ := .normalize (fun v => top ρ 1 v * ind (G.span (v - owed ρ))) i0 it
  choose Ξ h1 h2 using fun c (f : Fit c) => release_one (R := R) r (signer r hA key f)
  let ξ (c : Option Chal) (y : Pair) (v : ℤ) : ℝ≥0∞ := c.elim 1 fun c => if f : Fit c then Ξ c f y v else 1
  refine ⟨V, (Nonce.moment_le (by norm_num) (ξ := fun o => o.elim 1 fun o => ξ (pick (image A o.1)) o.1 o.2) ?_).trans (mul_le_mul_right ?_ _)⟩
  · rintro (_ | ⟨y, v⟩)
    · rw [Option.elim_none, mul_one]
      refine none_le G pick r hA key fit a1 Z1 ?_ V
      rw [ENNReal.mul_sub fun _ _ => Zt, mul_one, ENNReal.mul_div_cancel Z0 Zt]
      exact ENNReal.le_sub_of_add_le_left it h
    · refine (some_eq G pick y v).trans ?_
      cases e : pick (image A y) with
      | none => exact zero_le
      | some c =>
        have f := fit _ _ e
        have low : inside (image A y) * (ideal G / Z * (coset ρ A (-shifted c (onReals ρ x)) (image A y) y * V v)) ≤
            feignedAt pick ρ A x V (ideal G / Z) (some (y, v)) := by
          rw [← mean_ind_eq (feignedAt ..), mean_feignedAt pick a1]
          refine le_trans ?_ (ENNReal.le_tsum (image A y))
          dsimp only
          rw [e, Option.elim_some]
          refine mul_le_mul_right (le_add_right (mul_le_mul_right (le_trans ?_ (ENNReal.le_tsum y)) _)) _
          refine mul_le_mul_right (le_trans ?_ (ENNReal.le_tsum v)) _
          exact le_mul_of_one_le_right' (ind_pos rfl).ge
        refine le_trans ?_ (mul_le_mul_right (mul_le_mul_left low _) _)
        simp only [Option.elim_some, e, ξ, dif_pos f]
        refine (mul_le_mul_right (mean_le _ fun w _ => h2 c f w y v) _).trans_eq ?_
        have u : Z * (ideal G / Z) * (ideal G)⁻¹ = 1 := by rw [ENNReal.mul_div_cancel Z0 Zt, ENNReal.mul_inv_cancel i0 it]
        rw [show V v = top ρ 1 v * ind (G.span (v - owed ρ)) * (ideal G)⁻¹ from rfl, ← mul_one (ind _ * _), ← u]
        ring
  · rw [mean_feignedAt pick a1]
    refine mean_le _ fun t _ => ?_
    cases e : pick t with
    | none => simpa using one
    | some c =>
      have f := fit _ _ e
      simp only [Option.elim_some, Option.elim_none, ENNReal.one_rpow]
      refine (add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right one _)).trans_eq (by rw [← add_mul, add_tsub_cancel_of_le a1, one_mul])
      rw [mean_comm]
      refine mean_le _ fun v _ => le_trans (mean_mono _ fun y hy => ?_) (h1 c f t v)
      simp only [Nonce.coset_image r hA hy, e, ξ, Option.elim_some, dif_pos f, le_refl]
omit r hA key fit in
theorem figure : (.ofReal Numbers.es * .ofReal (1 + 2⁻¹ ^ 73)) ^ (64 : ℝ) * allowed ≤ (1 + 2⁻¹ ^ 65 : ℝ≥0∞) := by
  have e0 : 0 ≤ Numbers.es := zero_le_one.trans one_le_es
  have a : Numbers.es * (1 + 2⁻¹ ^ 73) ≤ exp (2⁻¹ ^ 108 + 2⁻¹ ^ 73) := by
    rw [exp_add]
    exact mul_le_mul (es_le.trans ((add_comm ..).trans_le (add_one_le_exp _))) ((add_comm ..).trans_le (add_one_le_exp _)) (by positivity) (exp_pos _).le
  have b : releasePrice 64 (2 ^ (-40.5 : ℝ)) 1 ≤ 0.51 * 64 * (2⁻¹ ^ 40) ^ 2 + 3 * 2⁻¹ ^ 77 := by
    unfold releasePrice
    have := pow_le_pow_left₀ (by positivity) eps_le 2
    push_cast; linarith
  rw [← ENNReal.ofReal_mul e0, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), allowed, ← ENNReal.ofReal_mul (by positivity),
    ← Nonce.ofReal_half]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul (rpow_le_rpow (by positivity) a (by norm_num)) (exp_le_exp.2 (mul_le_mul_of_nonneg_left b (by norm_num)))
    (exp_pos _).le (by positivity)).trans ?_)
  rw [← exp_mul, ← exp_add]
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

end Glaze.Game.Untested.Proof.StrictNear
