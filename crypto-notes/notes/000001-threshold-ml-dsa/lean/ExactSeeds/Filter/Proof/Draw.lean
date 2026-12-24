import ExactSeeds.Filter.Proof.Views
import ExactSeeds.Filter.Proof.Base
/-! # The thinned draw asks the signer with chance `1/(ϰ G(1 - a))` -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset ExactSeeds.Proof
open Common hiding law
open Online (Setting)
open LowerBounds.Exact (law Plain fixedHash simulate allFail law_bind law_pure law_map law_sample law_sample_bind pr_bind pr_unif_bind pr_pure pr_map pr_false)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (S : Setting) (ρ : Row) (t : Vec 6 Fq) (mu : Bytes)

/-- Both norm tests pass. -/
abbrev Norms (v : LowerBounds.Exact.View) : Prop := (∀ i, v.2.2.1 i = true) ∧ ∀ j, v.2.2.2 j ≠ none
theorem norms_rate : mean (law (simulate (fixedHash H) t mu)) (fun v => ind (Norms v)) = .ofReal a0 := by
  rw [← odds_pass (zero_short 6) (zero_short 5), show odds _ = pr middleDraw _ from rfl, ofReal_pr, One.mean_middle_draw]
  simp only [simulate, challengeOf_fixed, LowerBounds.Exact.prog_pure_bind, law_sample_bind, law_pure, mean_bind, mean_pure]
  refine mean_congr _ fun z hz => congrArg _ (funext fun u => ind_congr (and_comm.trans (and_congr (forall_congr' fun k => ?_) (forall_congr' fun i => ?_))))
  · have := (lowTest (u k) 0 (by norm_num)).1
    simp only [Int.cast_zero, sub_zero] at this
    simp only [LowerBounds.Exact.pattern, leakW, Pi.zero_apply, this, lowBits_form, not_not, ne_eq]
    exact ⟨fun h => by_contra fun c => h (if_neg c), fun h c => Option.some_ne_none _ ((if_pos h).symm.trans c)⟩
  · have r := nonce_range hz i
    have := nonceTest (z i) 0 r.1 r.2 (by norm_num)
    have b : (modq z i).valMinAbs = z i := Common.Regularity.centred_of rfl (by omega) (by omega)
    simp only [LowerBounds.Exact.pattern, leakY, Pi.zero_apply, this, not_not, b, decide_eq_true_eq, add_zero, ← Int.natCast_natAbs]
    omega
theorem rate_le : One.passRate H t mu ≤ a0 := by
  rw [← ENNReal.ofReal_le_ofReal_iff a0_pos.le, ← norms_rate H t mu, One.passRate, One.ofReal_chanceOf]
  exact mean_ind_mono _ fun v _ h => ⟨h.1, h.2.1⟩
theorem pr_view {α : Type} (f g h : Plain α) (z : α) :
    LowerBounds.Exact.pr (simulate (fixedHash H) t mu >>= fun v => if LowerBounds.Exact.Passes v.2.2 then f else if Norms v then g else h) z =
      One.passRate H t mu * LowerBounds.Exact.pr f z + (a0 - One.passRate H t mu) * LowerBounds.Exact.pr g z + (1 - a0) * LowerBounds.Exact.pr h z := by
  let p := law (simulate (fixedHash H) t mu)
  have e1 : pr p (fun v => LowerBounds.Exact.Passes v.2.2) = One.passRate H t mu :=
    pr_of_eq _ (LowerBounds.Exact.Pr'_range _).1 (One.ofReal_chanceOf _ _).symm
  have e2 : pr p Norms = a0 := pr_of_eq _ a0_pos.le (norms_rate H t mu)
  have e3 : pr p (fun v => Norms v ∧ ¬ LowerBounds.Exact.Passes v.2.2) = a0 - One.passRate H t mu := by
    rw [← e1, ← e2, pr_split p Norms fun v => LowerBounds.Exact.Passes v.2.2, pr_congr p (E' := fun v => LowerBounds.Exact.Passes v.2.2) fun v _ =>
      and_iff_right_of_imp fun h => ⟨h.1, h.2.1⟩, add_sub_cancel_left]
  have e4 : pr p (fun v => ¬ Norms v) = 1 - a0 := by
    have := pr_split p (fun _ => True) Norms
    simp only [true_and] at this
    rw [← e2, ← pr_of_eq p (E := fun _ => True) zero_le_one (by simp), this, add_sub_cancel_left]
  rw [← e3, ← e4, ← e1, pr_eq, pr_eq, pr_eq]
  simp only [LowerBounds.Exact.pr, ← ENNReal.toReal_mul, ← mean_mul_const]
  have fin (E : LowerBounds.Exact.View → Prop) (k : Plain α) : (mean p fun v => ind (E v) * law k z) ≠ ⊤ :=
    mean_ne_top _ fun _ => mul_le_one' (ind_le_one _) (PMF.coe_le_one _ _)
  rw [← ENNReal.toReal_add (fin _ _) (fin _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fin _ _, fin _ _⟩) (fin _ _), ← mean_add, ← mean_add,
    LowerBounds.Exact.law_bind_apply]
  refine congrArg _ (tsum_congr fun v => congrArg _ ?_)
  dsimp only
  split_ifs with a b
  · rw [ind_pos a, ind_neg fun c => c.2 a, ind_neg (not_not.2 ⟨a.1, a.2.1⟩)]; simp
  · rw [ind_neg a, ind_pos ⟨b, a⟩, ind_neg (not_not.2 b)]; simp
  · rw [ind_neg a, ind_neg fun c => b c.1, ind_pos b]; simp

variable (flip : ℝ → PMF Bool) (n : ℕ)
/-- A round stands by a coin. -/
def stands (p : ℝ) : Plain (Option Bool) := (fun b => if b then some false else none) <$> sample (flip p)
theorem pr_stands (p : ℝ) : LowerBounds.Exact.pr (stands flip p) (some true) = 0 ∧ LowerBounds.Exact.pr (stands flip p) (some false) = (flip p true).toReal := by
  simp only [stands, pr_map, Fintype.sum_bool]
  simp [LowerBounds.Exact.pr]
/-- The chance for a view that failed a norm test. -/
def thin : ℝ := (stays S.σ ρ * (2 - a0) - 1) / (1 - a0)
theorem thinned_eq : thinned (fixedHash H) S ρ flip (n + 1) t mu = sample (unif Bool) >>= fun b => if b then
    simulate (fixedHash H) t mu >>= fun v => if LowerBounds.Exact.Passes v.2.2 then pure (some true) else
      let k (p : ℝ) := allFail (fixedHash H) t mu 1 >>= fun b => if b then allFail (fixedHash H) t mu n >>= fun b =>
        if b then pure none else stands flip (stays S.σ ρ) else stands flip p
      if Norms v then k (stays S.σ ρ) else k (thin S ρ)
    else sample (unif (Fin (n + 2))) >>= fun i => if i.val = 0 then pure (some true) else if i.val = 1 then
      simulate (fixedHash H) t mu >>= fun v => if LowerBounds.Exact.Passes v.2.2 then pure none else
        if Norms v then stands flip (stays S.σ ρ) else stands flip (thin S ρ)
      else allFail (fixedHash H) t mu i >>= fun b => if b then stands flip (stays S.σ ρ) else pure none := by
  unfold thinned
  refine congrArg _ (funext fun b => if_congr Iff.rfl (congrArg _ (funext fun v => if_congr Iff.rfl rfl ?_))
    (congrArg _ (funext fun i => if_congr Iff.rfl rfl (if_congr Iff.rfl (congrArg _ (funext fun v => if_congr Iff.rfl rfl ?_)) rfl))))
  · by_cases h : Norms v
    · simp only [if_pos h]; rfl
    · simp only [if_neg h]; rfl
  · by_cases h : Norms v
    · simp only [if_pos h]; rfl
    · simp only [if_neg h]; rfl
theorem thinned_true : LowerBounds.Exact.pr (thinned (fixedHash H) S ρ flip (n + 1) t mu) (some true) = (One.passRate H t mu + 1 / (n + 2)) / 2 := by
  simp only [thinned_eq, pr_unif_bind, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, pr_view, pr_bind (allFail _ _ _ _), pr_pure,
    (pr_stands flip _).1, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add, Nat.add_eq_right,
    reduceCtorEq, mul_zero, add_zero, zero_div, sum_const_zero, Fintype.card_bool, Fintype.card_fin, mul_one]
  push_cast; ring
theorem thinned_false : LowerBounds.Exact.pr (thinned (fixedHash H) S ρ flip (n + 1) t mu) (some false) =
    (One.passRate H t mu + 1 / (n + 2)) / 2 * ((a0 - One.passRate H t mu) * (flip (stays S.σ ρ) true).toReal + (1 - a0) * (flip (thin S ρ) true).toReal +
      (flip (stays S.σ ρ) true).toReal * ∑ j ∈ range n, (1 - One.passRate H t mu) ^ (j + 2)) := by
  have all (m) : LowerBounds.Exact.pr (allFail (fixedHash H) t mu m) true = (1 - One.passRate H t mu) ^ m := LowerBounds.Exact.allFail_true H t mu m
  have geo := mul_neg_geom_sum (1 - One.passRate H t mu) n
  simp only [thinned_eq, pr_unif_bind, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, pr_view, pr_bind (allFail _ _ _ _), pr_pure,
    (pr_stands flip _).2, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add, Nat.add_eq_right,
    reduceCtorEq, mul_zero, add_zero, zero_div, Fintype.card_bool, Fintype.card_fin, pr_false, all, Option.some.injEq, ← sum_div, ← sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => (1 - One.passRate H t mu) ^ (j + 1 + 1)) n]
  have e : ∑ j ∈ range n, (1 - One.passRate H t mu) ^ (j + 2) = (∑ j ∈ range n, (1 - One.passRate H t mu) ^ j) * (1 - One.passRate H t mu) ^ 2 := by
    rw [sum_mul]; exact sum_congr rfl fun j _ => pow_add _ _ _
  rw [show ∑ j ∈ range n, (1 - One.passRate H t mu) ^ (j + 1 + 1) = _ from e]
  push_cast
  generalize ∑ j ∈ range n, (1 - One.passRate H t mu) ^ j = G at *
  generalize One.passRate H t mu = a at *
  linear_combination (-(1 - a) * (1 - a) * (flip (stays S.σ ρ) true).toReal / 2) * geo

theorem coin_true {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (coin p true).toReal = p := by
  simp only [coin, PMF.ofFintype_apply, if_true, min_eq_left (ENNReal.ofReal_le_one.2 h1), ENNReal.toReal_ofReal h0]
variable {S ρ} (F : Base S ρ)
include F
theorem thin_range : 0 ≤ thin S ρ ∧ thin S ρ ≤ 1 := by
  have := a0_lt; have := a0_pos; have := F.stays
  have : stays S.σ ρ ≤ 1 := pr_le_one _ _
  exact ⟨div_nonneg (by nlinarith) (by linarith), (div_le_one (by linarith)).2 (by nlinarith)⟩
/-- With exact coins a round ends with chance `ϰ G` times the chance that it gives 0. -/
theorem thinned_some : 1 - LowerBounds.Exact.pr (thinned (fixedHash H) S ρ coin (n + 1) t mu) none =
    (One.passRate H t mu + 1 / (n + 2)) / 2 * (stays S.σ ρ * ∑ j ∈ range (n + 2), (1 - One.passRate H t mu) ^ j) := by
  have s := LowerBounds.Exact.pr_sum (thinned (fixedHash H) S ρ coin (n + 1) t mu)
  have n0 : 1 - a0 ≠ 0 := by linarith [a0_lt]
  rw [Fintype.sum_option, Fintype.sum_bool, thinned_true, thinned_false, coin_true (p := stays S.σ ρ) (pr_nonneg _ _) (pr_le_one _ _),
    coin_true (thin_range F).1 (thin_range F).2, thin, mul_div_cancel₀ _ n0] at s
  rw [sum_range_succ', sum_range_succ', show ∑ j ∈ range n, (1 - One.passRate H t mu) ^ (j + 1 + 1) =
    ∑ j ∈ range n, (1 - One.passRate H t mu) ^ (j + 2) from rfl]
  generalize ∑ j ∈ range n, (1 - One.passRate H t mu) ^ (j + 2) = G at s ⊢
  linear_combination -s
theorem thinned_none : LowerBounds.Exact.pr (thinned (fixedHash H) S ρ coin (n + 1) t mu) none ≤ 0.6645 := by
  have s := thinned_some H t mu n F
  have geo := mul_neg_geom_sum (1 - One.passRate H t mu) (n + 2)
  have a0 : 0 ≤ One.passRate H t mu := (LowerBounds.Exact.Pr'_range _).1
  have a1 : 0 ≤ 1 - One.passRate H t mu := sub_nonneg.2 (LowerBounds.Exact.Pr'_range _).2
  have low : (1 - One.passRate H t mu) ^ (n + 2) ≤ 1 / (n + 2) * ∑ j ∈ range (n + 2), (1 - One.passRate H t mu) ^ j := by
    rw [one_div, le_inv_mul_iff₀ (by positivity)]
    have := card_nsmul_le_sum (range (n + 2)) (fun j => (1 - One.passRate H t mu) ^ j) _ fun j hj =>
      pow_le_pow_of_le_one a1 (by linarith) (mem_range.1 hj).le
    rwa [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at this
  have := F.stays
  generalize ∑ j ∈ range (n + 2), (1 - One.passRate H t mu) ^ j = G at *
  have : 1 ≤ (One.passRate H t mu + 1 / (n + 2)) * G := by linarith
  nlinarith
omit F in
theorem excess_coin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : excess (coin p) (cutCoin p) ≤ (2 ^ 320)⁻¹ := by
  have c : cutCoin p true = .ofReal (⌊p * 2 ^ 320⌋₊ / 2 ^ 320) := by
    have le : ⌊p * 2 ^ 320⌋₊ ≤ 2 ^ 320 := Nat.floor_le_of_le (by push_cast; exact mul_le_of_le_one_left (by positivity) h1)
    rw [← mean_ind_eq, cutCoin, mean_map', ← ofReal_pr, pr_unif _ {j | j.val < ⌊p * 2 ^ 320⌋₊} fun j => by simp, Fin.card_filter_val_lt,
      min_eq_right le, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have le : cutCoin p true ≤ coin p true := by
    rw [c, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (coin p) true), coin_true h0 h1]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity)))
  have f (P : PMF Bool) : P false = 1 - P true := ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) (by
    have := P.tsum_coe; rwa [tsum_fintype, Fintype.sum_bool, add_comm] at this)
  rw [excess, tsum_fintype, Fintype.sum_bool, f, f, tsub_eq_zero_of_le (tsub_le_tsub_left le _), add_zero, c,
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (coin p) true), coin_true h0 h1, ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sub_le_iff_le_add', ← one_div, ← add_div, le_div_iff₀ (by positivity)]
  exact (Nat.lt_floor_add_one _).le
theorem excess_thinned : excess (law (thinned (fixedHash H) S ρ coin (n + 1) t mu)) (law (thinned (fixedHash H) S ρ cutCoin (n + 1) t mu)) ≤ (2 ^ 320)⁻¹ := by
  have bnd {α : Type} (p : Plain α) {f f' : α → Plain (Option Bool)} (h : ∀ a, excess (law (f a)) (law (f' a)) ≤ (2 ^ 320)⁻¹) :
      excess (law (p >>= f)) (law (p >>= f')) ≤ (2 ^ 320)⁻¹ := by
    rw [law_bind, law_bind]; exact (excess_bind_right ..).trans (mean_le _ fun a _ => h a)
  have st {p : ℝ} (h : 0 ≤ p ∧ p ≤ 1) : excess (law (stands coin p)) (law (stands cutCoin p)) ≤ (2 ^ 320)⁻¹ := by
    rw [stands, stands, law_map, law_map, law_sample, law_sample]; exact (excess_map ..).trans (excess_coin h.1 h.2)
  have k := st ⟨pr_nonneg middleDraw (Stays S.σ ρ), pr_le_one _ _⟩
  have k' := st (thin_range F)
  have z (p : PMF (Option Bool)) : excess p p ≤ (2 ^ 320)⁻¹ := (excess_self _).trans_le zero_le
  rw [thinned_eq, thinned_eq]
  refine bnd _ fun b => ?_
  split_ifs
  · refine bnd _ fun v => ?_
    dsimp only
    split_ifs
    · exact z _
    all_goals
      refine bnd _ fun b => ?_
      split_ifs
      · refine bnd _ fun b => ?_
        split_ifs
        exacts [z _, k]
      · first | exact k | exact k'
  · refine bnd _ fun i => ?_
    split_ifs
    · exact z _
    · refine bnd _ fun v => ?_
      split_ifs
      exacts [z _, k, k']
    · refine bnd _ fun v => ?_
      split_ifs
      exacts [k, z _]
end ExactSeeds.Filter.Proof
