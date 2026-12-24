import EarnedNearer.Proof.Defs
import RimeCapped.Proof.BasicsGrid
import Common.Smoothing.Proof.Law
/-! # Sums of Gaussians on cosets -/
noncomputable section
namespace EarnedNearer
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open Subgaussian (pi)
open scoped ENNReal Matrix
variable {k ι T β : Type} [Fintype k] [DecidableEq k] [Fintype ι] [Fintype T] {A : Matrix k ι Fq} {V U : ι → ℝ} {ε : ℝ}

theorem weighted_apply {α : Type} [Inhabited α] {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) (hs : Summable f) (hp : 0 < ∑' x, f x) (x : α) :
    weighted f x = .ofReal (f x / ∑' x, f x) := by
  have e := ENNReal.ofReal_tsum_of_nonneg h0 hs
  have h : (∑' x, ENNReal.ofReal (f x)) ≠ 0 ∧ (∑' x, ENNReal.ofReal (f x)) ≠ ⊤ :=
    e ▸ ⟨(ENNReal.ofReal_pos.2 hp).ne', ENNReal.ofReal_ne_top⟩
  rw [weighted, dif_pos h, PMF.normalize_apply, ← e, ENNReal.ofReal_div_of_pos hp, div_eq_mul_inv]

omit [DecidableEq k] in
theorem weight_eq (u : ι → ℝ) (w : k → Fq) (y : ι → ℤ) : weight A U u w y = if A *ᵥ red y = w then Smoothing.wt U (-u) y else 0 := by
  simp only [weight, phi, Smoothing.wt, Pi.neg_apply, sub_neg_eq_add]; rfl
omit [DecidableEq k] in
theorem summable_weight (hU : ∀ j, 0 < U j) (u : ι → ℝ) (w : k → Fq) : Summable (weight A U u w) :=
  (Smoothing.summable_wt hU (-u)).of_nonneg_of_le (weight_nonneg A U u w) fun y => by
    rw [weight_eq]; split_ifs; exacts [le_rfl, Smoothing.wt_nonneg _ _ _]
/-- The dual sum at half of the covariance is at most ε, and ε is under 1. -/
structure Half (A : Matrix k ι Fq) (V : ι → ℝ) (ε : ℝ) : Prop where
  pos : ∀ j, 0 < V j
  dual : epsM A (fun j => dualVar (V j / 2)) ≤ ε
  lt : ε < 1
theorem Half.above (h : Half A V ε) (hU : ∀ j, V j / 2 ≤ U j) : epsM A (fun j => dualVar (U j)) ≤ ε :=
  (Smoothing.epsM_mono _ (fun j => Smoothing.dualVar_pos ((half_pos (h.pos j)).trans_le (hU j)))
    fun j => Smoothing.dualVar_anti (half_pos (h.pos j)) (hU j)).trans h.dual
theorem Half.nonneg (h : Half A V ε) : 0 ≤ ε :=
  ((abs_nonneg _).trans (Smoothing.coset_bound A (fun j => half_pos (h.pos j)) 0 0)).trans h.dual
theorem Half.abs (h : Half A V ε) (hU : ∀ j, V j / 2 ≤ U j) (u : ι → ℝ) (w : k → Fq) : |vol k * ∑' y, weight A U u w y - 1| ≤ ε := by
  refine le_trans (le_of_eq ?_) ((Smoothing.coset_bound A (fun j => (half_pos (h.pos j)).trans_le (hU j)) (-u) w).trans (h.above hU))
  simp only [weight_eq, vol, Smoothing.cosetSum, Smoothing.wt]
theorem Half.mass_le (h : Half A V ε) (hU : ∀ j, V j / 2 ≤ U j) (u : ι → ℝ) (w : k → Fq) : ∑' y, weight A U u w y ≤ (1 + ε) / vol k := by
  rw [le_div_iff₀ vol_pos, mul_comm]; linarith [(abs_le.1 (h.abs hU u w)).2]
theorem Half.le_mass (h : Half A V ε) (hU : ∀ j, V j / 2 ≤ U j) (u : ι → ℝ) (w : k → Fq) : (1 - ε) / vol k ≤ ∑' y, weight A U u w y := by
  rw [div_le_iff₀ vol_pos, mul_comm]; linarith [(abs_le.1 (h.abs hU u w)).1]
theorem Half.self (h : Half A V ε) (j : ι) : V j / 2 ≤ V j := half_le_self (h.pos j).le
theorem Half.mass_pos (h : Half A V ε) (u : ι → ℝ) (w : k → Fq) : 0 < ∑' y, weight A V u w y :=
  (div_pos (sub_pos.2 h.lt) vol_pos).trans_le (h.le_mass h.self u w)
theorem Half.ideal_apply (h : Half A V ε) (u : ι → ℝ) (w : k → Fq) (y : ι → ℤ) :
    weighted (weight A V u w) y = .ofReal (weight A V u w y / ∑' y, weight A V u w y) :=
  weighted_apply (weight_nonneg A V u w) (summable_weight h.pos u w) (h.mass_pos u w) y
theorem Half.ideal_le (h : Half A V ε) (u : ι → ℝ) (w : k → Fq) (y : ι → ℤ) :
    weighted (weight A V u w) y ≤ .ofReal (vol k / (1 - ε) * weight A V u w y) := by
  rw [h.ideal_apply, ← inv_div (1 - ε), inv_mul_eq_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (weight_nonneg A V u w y) (div_pos (sub_pos.2 h.lt) vol_pos) (h.le_mass h.self u w))
theorem Half.le_ideal (h : Half A V ε) (u : ι → ℝ) (w : k → Fq) (y : ι → ℤ) :
    .ofReal (vol k / (1 + ε) * weight A V u w y) ≤ weighted (weight A V u w) y := by
  rw [h.ideal_apply, ← inv_div (1 + ε), inv_mul_eq_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (weight_nonneg A V u w y) (h.mass_pos u w) (h.mass_le h.self u w))

omit [DecidableEq k] in
/-- One summand against s others: the density of the sum, times the density of the summand given the sum. -/
theorem weight_mul (hV : ∀ j, 0 < V j) {s : ℝ} (hs : 0 < s) (v v' : ι → ℝ) (w w' : k → Fq) (Z y : ι → ℤ) :
    weight A V v w y * weight A (s • V) v' w' (Z - y) = weight A ((s + 1) • V) (v + v') (w + w') Z *
      weight A ((s / (s + 1)) • V) (fun j => v j - (Z j + (v + v') j) / (s + 1)) w y := by
  have r : red (Z - y) = red Z - red y := funext fun j => by simp [red]
  unfold weight
  by_cases c : A *ᵥ red y = w
  · rw [if_pos c, if_pos c, r, Matrix.mulVec_sub, c]
    by_cases c' : A *ᵥ red Z = w + w'
    · rw [if_pos c', if_pos (by rw [c', add_sub_cancel_left]), phi, phi, phi, phi, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      have p := hV j
      have e := dens_mul_dens p (mul_pos hs p) (Z j + (v + v') j) (y j + v j)
      rw [dens_sub_comm (s * V j)] at e
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Int.cast_sub] at e ⊢
      convert e.symm using 3
      · ring
      · ring
      · field_simp; ring
      · field_simp; ring
    · rw [if_neg c', if_neg fun g => c' (by rw [← g, add_sub_cancel]), mul_zero, zero_mul]
  · rw [if_neg c, if_neg c, zero_mul, mul_zero]
omit [DecidableEq k] in
theorem conv_eq (hV : ∀ j, 0 < V j) {s c c' : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hc' : 0 ≤ c') (v v' : ι → ℝ) (w w' : k → Fq) (Z : ι → ℤ)
    (F : (ι → ℤ) → ℝ≥0∞) : ∑' y, ENNReal.ofReal (c * weight A V v w y) * F y * .ofReal (c' * weight A (s • V) v' w' (Z - y)) =
      .ofReal (c * c' * weight A ((s + 1) • V) (v + v') (w + w') Z) *
        ∑' y, ENNReal.ofReal (weight A ((s / (s + 1)) • V) (fun j => v j - (Z j + (v + v') j) / (s + 1)) w y) * F y := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [mul_right_comm, ← ENNReal.ofReal_mul (mul_nonneg hc (weight_nonneg _ _ _ _ _)), mul_mul_mul_comm, weight_mul hV hs, ← mul_assoc,
    ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc hc') (weight_nonneg _ _ _ _ _))]

/-- The distribution of the sum over s. -/
def sumLaw [AddCommGroup β] (Q : T → PMF β) (s : Finset T) : PMF β := (fun y => ∑ j ∈ s, y j) <$> pi Q
theorem map_apply_mean {Ω L : Type} (μ : PMF Ω) (S : Ω → L) (Z : L) : (S <$> μ) Z = mean μ fun ω => ind (S ω = Z) := by
  rw [← mean_ind_eq]; exact mean_map _ _ _
theorem mean_cons [AddCommGroup β] (Q : T → PMF β) {s : Finset T} {i : T} (hi : i ∉ s) (F : β → ℝ≥0∞) (Z : β) :
    mean (pi Q) (fun y => ind (∑ j ∈ cons i s hi, y j = Z) * F (y i)) = ∑' b, Q i b * F b * sumLaw Q s (Z - b) := by
  have e (y : T → β) : ind (∑ j ∈ cons i s hi, y j = Z) * F (y i) = ∑' b, ind (y i = b) * F b * ind (∑ j ∈ s, y j = Z - b) := by
    rw [tsum_eq_single (y i) fun b hb => by rw [ind_neg hb.symm, zero_mul, zero_mul], ind_pos rfl, one_mul, mul_comm, sum_cons,
      ind_congr eq_sub_iff_add_eq'.symm]
  simp only [e, mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  have h := Subgaussian.mean_pi_apart Q i (fun x => ind (x = b) * F b) (fun y => ind (∑ j ∈ s, y j = Z - b)) fun y x => by
    rw [sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) x y]
  rw [mean_mul_const, mean_ind_eq] at h
  rw [sumLaw, map_apply_mean, ← h, mean]
theorem sumLaw_cons [AddCommGroup β] (Q : T → PMF β) {s : Finset T} {i : T} (hi : i ∉ s) (Z : β) :
    sumLaw Q (cons i s hi) Z = ∑' b, Q i b * 1 * sumLaw Q s (Z - b) := by
  rw [← mean_cons Q hi (fun _ => 1), sumLaw, map_apply_mean]; simp only [mul_one]
theorem sumLaw_one [AddCommGroup β] (Q : T → PMF β) (i : T) (Z : β) : sumLaw Q {i} Z = Q i Z := by
  have h := Subgaussian.mean_pi_apart Q i (fun x => ind (x = Z)) (fun _ => 1) fun _ _ => rfl
  simp only [mul_one, mean_const, mean_ind_eq] at h
  simp only [sumLaw, map_apply_mean, sum_singleton, h]

theorem Half.share (h : Half A V ε) {s : ℝ} (hs : 1 ≤ s) (j : ι) : V j / 2 ≤ ((s / (s + 1)) • V) j := by
  have := h.pos j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_le_div_iff₀ two_pos (by linarith)]
  nlinarith
theorem Half.tsum_share (h : Half A V ε) {s : ℝ} (hs : 1 ≤ s) (u : ι → ℝ) (w : k → Fq) :
    ∑' y, ENNReal.ofReal (weight A ((s / (s + 1)) • V) u w y) * 1 = .ofReal (∑' y, weight A ((s / (s + 1)) • V) u w y) := by
  simp only [mul_one]
  exact (ENNReal.ofReal_tsum_of_nonneg (weight_nonneg _ _ _ _)
    (summable_weight (fun j => (half_pos (h.pos j)).trans_le (h.share hs j)) u w)).symm
variable (v : T → ι → ℝ) (w : T → k → Fq)
/-- The sum of n ideal draws has at most e₁^n times the density of covariance n Σ on its coset. -/
theorem Half.sumLaw_le (h : Half A V ε) {s : Finset T} (hs : s.Nonempty) : ∀ Z, sumLaw (fun i => weighted (weight A V (v i) (w i))) s Z ≤
    .ofReal (vol k * ((1 + ε) / (1 - ε)) ^ #s * weight A ((#s : ℝ) • V) (∑ i ∈ s, v i) (∑ i ∈ s, w i) Z) := by
  have e0 := h.nonneg; have e1 := sub_pos.2 h.lt; have Q := vol_pos (k := k)
  induction hs using Nonempty.cons_induction with
  | singleton i =>
    intro Z
    rw [sumLaw_one, card_singleton, sum_singleton, sum_singleton, Nat.cast_one, one_smul, pow_one]
    refine (h.ideal_le _ _ _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _ _ _ _)))
    rw [← mul_div_assoc]; gcongr; nlinarith
  | cons i s hi hs ih =>
    intro Z
    have s1 : (1 : ℝ) ≤ #s := by exact_mod_cast hs.card_pos
    rw [sumLaw_cons, card_cons, sum_cons, sum_cons, Nat.cast_succ]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul' (mul_le_mul' (h.ideal_le _ _ b) le_rfl) (ih _)).trans ?_
    rw [conv_eq h.pos (by linarith) (by positivity) (by positivity) _ _ _ _ Z fun _ => 1, h.tsum_share s1,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (weight_nonneg _ _ _ _ _))]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (h.mass_le (h.share s1) _ _)
      (mul_nonneg (by positivity) (weight_nonneg _ _ _ _ _))).trans_eq ?_)
    rw [pow_succ]; field_simp
/-- It has at least e₁^-n times this density. -/
theorem Half.le_sumLaw (h : Half A V ε) {s : Finset T} (hs : s.Nonempty) : ∀ Z,
    .ofReal (vol k / ((1 + ε) / (1 - ε)) ^ #s * weight A ((#s : ℝ) • V) (∑ i ∈ s, v i) (∑ i ∈ s, w i) Z) ≤
      sumLaw (fun i => weighted (weight A V (v i) (w i))) s Z := by
  have e0 := h.nonneg; have e1 := sub_pos.2 h.lt; have Q := vol_pos (k := k)
  induction hs using Nonempty.cons_induction with
  | singleton i =>
    intro Z
    rw [sumLaw_one, card_singleton, sum_singleton, sum_singleton, Nat.cast_one, one_smul, pow_one]
    refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _ _ _ _))) (h.le_ideal _ _ _)
    rw [div_div_eq_mul_div]; gcongr; nlinarith
  | cons i s hi hs ih =>
    intro Z
    have s1 : (1 : ℝ) ≤ #s := by exact_mod_cast hs.card_pos
    rw [sumLaw_cons, card_cons, sum_cons, sum_cons, Nat.cast_succ]
    refine le_trans ?_ (ENNReal.tsum_le_tsum fun b => mul_le_mul' (mul_le_mul' (h.le_ideal _ _ b) le_rfl) (ih _))
    rw [conv_eq h.pos (by linarith) (by positivity) (by positivity) _ _ _ _ Z fun _ => 1, h.tsum_share s1,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (weight_nonneg _ _ _ _ _))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (h.le_mass (h.share s1) _ _)
      (mul_nonneg (by positivity) (weight_nonneg _ _ _ _ _))))
    rw [pow_succ]; field_simp
/-- The part of a function of one draw on a value of the whole sum. -/
theorem Half.part_le (h : Half A V ε) {s : Finset T} (hs : s.Nonempty) {i : T} (hi : i ∉ s) (all : cons i s hi = univ)
    (F : (ι → ℤ) → ℝ≥0∞) (Z : ι → ℤ) : part (pi fun i => weighted (weight A V (v i) (w i))) (fun y => ∑ j, y j) (fun y => F (y i)) Z ≤
      .ofReal (vol k / (1 - ε) * (vol k * ((1 + ε) / (1 - ε)) ^ #s) * weight A (((#s : ℝ) + 1) • V) (∑ i, v i) (∑ i, w i) Z) *
        ∑' y, ENNReal.ofReal (weight A (((#s : ℝ) / (#s + 1)) • V) (fun j => v i j - (Z j + (∑ i, v i) j) / (#s + 1)) (w i) y) * F y := by
  have e0 := h.nonneg; have e1 := sub_pos.2 h.lt; have Q := vol_pos (k := k)
  have s1 : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  rw [part, ← all, mean_cons, sum_cons, sum_cons, ← conv_eq h.pos s1 (by positivity) (by positivity)]
  exact ENNReal.tsum_le_tsum fun b => mul_le_mul' (mul_le_mul' (h.ideal_le _ _ b) le_rfl) (h.sumLaw_le v w hs _)
end EarnedNearer
