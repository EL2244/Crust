import Gyre.Online.Proof.RateLoop
import Gyre.Online.Proof.RateFail
/-! # The chance of asking the signer -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {H : Bytes → Out} {t : Vec 6 Fq} {mu : Bytes}

/-- Both tests on norms pass. -/
def Norms (p : LowerBounds.Exact.Pattern) : Prop := (∀ i, p.1 i = true) ∧ ∀ k, p.2 k ≠ none
/-- The distribution of a simulated stock pass. -/
abbrev sim (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) := law (LowerBounds.Exact.simulate (fixedHash H) t mu)

theorem norms_mean : mean (sim H t mu) (fun v => ind (Norms v.2.2)) = .ofReal normRate := by
  let E (z : ℤ) : Prop := ((z : ℤ) : Fq).valMinAbs.natAbs < 524288 - 196
  let F (u : Fq) : Prop := |lo u| < 261888 - 196
  have h1 : mean (boxInt 5 (-524287) 1048575) (fun z => ind (∀ i, E (z i))) = ((1048183 : ℕ) / (1048576 : ℕ)) ^ 1280 := by
    rw [Ladder.boxInt_eq, mean_each_all _ fun _ => E]
    simp only [E, z_rate, prod_const, card_univ, Fintype.card_fin]
  have h2 : mean (unif (Vec 6 Fq)) (fun u => ind (∀ k, F (u k))) = ((16 * 523383 : ℕ) / (q : ℕ)) ^ 1536 := by
    rw [unif_pi, mean_each_all _ fun _ => F]
    simp only [F, low_rate, prod_const, card_univ, Fintype.card_fin]
  calc mean (sim H t mu) (fun v => ind (Norms v.2.2))
      = mean (boxInt 5 (-524287) 1048575) fun z => mean (unif (Vec 6 Fq)) fun u =>
          ind (∀ i, E (z i)) * ind (∀ k, F (u k)) := by
        simp only [sim, LowerBounds.Exact.simulate, challengeOf_fixed, pure_bind, law_bind, law_sample, law_pure, mean_bind,
          mean_pure]
        refine congrArg _ (funext fun z => congrArg _ (funext fun u => ?_))
        rw [← ind_and]
        refine ind_congr (and_congr (forall_congr' fun i => ?_) (forall_congr' fun k => ?_))
        · simp only [LowerBounds.Exact.pattern, decide_eq_true_eq]; rfl
        · simp only [LowerBounds.Exact.pattern]
          by_cases h : |lowBits u k| < 261888 - 196
          · exact iff_of_true (by rw [if_pos h]; exact Option.some_ne_none _) h
          · exact iff_of_false (fun x => x (if_neg h)) h
    _ = ((1048183 : ℕ) / (1048576 : ℕ)) ^ 1280 * ((16 * 523383 : ℕ) / (q : ℕ)) ^ 1536 := by
        simp only [mean_mul, h2, mean_mul_const, h1]
    _ = .ofReal normRate := by
        rw [ofReal_ratio _ _ (by norm_num), ofReal_ratio _ _ (by norm_num [q]), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), normRate,
          show ((1048576 : ℕ) : ℝ) = 2 ^ 20 by norm_num, Nat.cast_mul]
        simp only [Nat.cast_ofNat]

theorem simRate_nonneg : 0 ≤ simRate H t mu := ENNReal.toReal_nonneg
theorem simRate_le : simRate H t mu ≤ normRate := by
  refine ENNReal.toReal_le_of_le_ofReal normRate_nonneg ?_
  rw [← norms_mean (H := H) (t := t) (mu := mu)]
  exact mean_mono _ fun v _ => ind_mono fun h => ⟨h.1, h.2.1⟩
theorem mean_not {α : Type} (p : PMF α) (E : α → Prop) {x : ℝ} (x0 : 0 ≤ x) (h : mean p (fun a => ind (E a)) = .ofReal x) :
    mean p (fun a => ind (¬ E a)) = .ofReal (1 - x) := by
  rw [ENNReal.ofReal_sub _ x0, ENNReal.ofReal_one, ← h]
  exact ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ((add_comm _ _).trans (mean_ind_add_not p E))
theorem fails_mean : mean (sim H t mu) (fun v => ind (¬ LowerBounds.Exact.Passes v.2.2)) = .ofReal (1 - simRate H t mu) :=
  mean_not _ _ simRate_nonneg (ENNReal.ofReal_toReal (mean_ind_ne_top _ _)).symm

theorem failures_succ (n : ℕ) (φ : Option Prop → ℝ≥0∞) : mean (law (failures (fixedHash H) t mu (n + 1))) φ =
    mean (sim H t mu) fun v => if LowerBounds.Exact.Passes v.2.2 then φ none else
      mean (law (failures (fixedHash H) t mu n)) fun o => φ (o.map (· ∧ ¬ Norms v.2.2)) := by
  rw [failures, law_bind, mean_bind]
  refine congrArg _ (funext fun v => ?_)
  dsimp only
  split_ifs
  · rw [law_pure, mean_pure]
  · rw [law_map, mean_map]; rfl

theorem failures_stand (n : ℕ) :
    mean (law (failures (fixedHash H) t mu n)) (fun o => ind (o ≠ none)) = .ofReal (1 - simRate H t mu) ^ n := by
  induction n with
  | zero => simp [failures, law_pure, ind]
  | succ n ih =>
    rw [failures_succ, pow_succ', ← fails_mean, ← mean_mul_const]
    refine congrArg _ (funext fun v => ?_)
    split_ifs with h
    · rw [ind_neg (not_not.2 rfl), ind_neg (not_not.2 h), zero_mul]
    · rw [ind_pos h, one_mul, fails_mean, ← ih]
      exact congrArg _ (funext fun o => ind_congr (by cases o <;> simp))

theorem failures_true (n : ℕ) :
    mean (law (failures (fixedHash H) t mu n)) (fun o => ind (o = some True)) = .ofReal (1 - normRate) ^ n := by
  induction n with
  | zero => simp [failures, law_pure, ind]
  | succ n ih =>
    rw [failures_succ, pow_succ']
    generalize ENNReal.ofReal (1 - normRate) ^ n = e at ih ⊢
    rw [← mean_not (sim H t mu) _ normRate_nonneg norms_mean, ← mean_mul_const]
    refine congrArg _ (funext fun v => ?_)
    split_ifs with h
    · rw [ind_false, ind_neg (not_not.2 (show Norms v.2.2 from ⟨h.1, h.2.1⟩)), zero_mul]
    · rw [← ih, ← mean_mul]
      refine congrArg _ (funext fun o => ?_)
      rw [← ind_and]
      exact ind_congr (by cases o <;> simp [and_comm])

theorem coin_true {x : ℝ≥0∞} (hx : x ≤ 1) : Ladder.coin x True = x := by
  have h : ∑ b : Prop, (if b then x else 1 - x) = 1 := by
    rw [Fintype.univ_Prop, sum_pair (by simp), if_pos trivial, if_neg id, add_tsub_cancel_of_le hx]
  rw [Ladder.coin, dif_pos h, PMF.ofFintype_apply, if_pos trivial]

/-- The mean of `(1 - x)^i` over a uniform `i < L`. -/
theorem mean_geo {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : x ≤ 1) :
    mean (unif (Fin (L - 1 + 1))) (fun i => ENNReal.ofReal (1 - x) ^ i.val) = .ofReal (geo L x / L) := by
  rw [mean_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range fun i => ENNReal.ofReal (1 - x) ^ i, Nat.sub_add_cancel hL,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast hL), ENNReal.ofReal_natCast, geo,
    ENNReal.ofReal_sum_of_nonneg fun i _ => pow_nonneg (by linarith) i]
  simp only [ENNReal.ofReal_pow (sub_nonneg.2 hx)]

theorem geo_le (L : ℕ) {x : ℝ} (x0 : 0 ≤ x) (hx : x ≤ 1) : geo L x ≤ L :=
  (geo_anti L hx x0).trans (by simp [geo])
theorem kappa_le_geo {L : ℕ} (hL : 6 ≤ L) : kappa ≤ geo L normRate := by
  have h6 : geo 6 (196 / 1000) ≤ geo L (196 / 1000) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hL) fun i _ _ => by positivity
  refine kappaRange.2.trans (le_trans ?_ (h6.trans (geo_anti L (by norm_num) normRate_le)))
  simp only [geo, sum_range_succ, range_zero, sum_empty]; norm_num

theorem asksLaw : AsksLaw := by
  intro H t mu L hL
  have L1 : 1 ≤ L := by omega
  have L0 : (0 : ℝ) < L := by exact_mod_cast L1
  have n1 : normRate ≤ 1 := normRate_le.trans (by norm_num)
  have a1 : simRate H t mu ≤ 1 := simRate_le.trans n1
  have g1 := one_le_geo L1 a1
  have gL := geo_le L (simRate_nonneg (H := H) (t := t) (mu := mu)) a1
  have k0 := kappa_le_geo hL
  have k1 := kappaRange.1
  refine ⟨k0.trans (geo_anti L n1 simRate_le), ?_⟩
  set g := geo L (simRate H t mu) with hg
  set p : Closed (Option Prop) := do failures (fixedHash H) t mu (← sample (unif (Fin (L - 1 + 1)))) with hp
  have x0 : 0 ≤ 1 - g / L := sub_nonneg.2 ((div_le_one L0).2 gL)
  have none_ : law p none = .ofReal (1 - g / L) := by
    rw [← mean_ind_eq, ← mean_not (law p) (· ≠ none) (by positivity)]
    · simp only [ne_eq, not_not]
    · simp only [hp, law_bind, law_sample, mean_bind, failures_stand]; exact mean_geo L1 a1
  have true_ : law p (some True) = .ofReal (geo L normRate / L) := by
    rw [← mean_ind_eq]
    simp only [hp, law_bind, law_sample, mean_bind, failures_true]; exact mean_geo L1 n1
  refine ⟨(1 - g / L) ^ (208 * L), pow_nonneg x0 _,
    rounds_fail L1 x0 (sub_le_sub_left (div_le_div_of_nonneg_right g1 L0.le) 1), ?_⟩
  have all : law (asks (fixedHash H) L t mu) True =
      law (firstSome p (208 * L)) (some True) * .ofReal (kappa / geo L normRate) := by
    rw [← mean_ind_true, ← mean_ind_eq, ← mean_mul_const, asks, law_bind, mean_bind]
    refine congrArg _ (funext fun f => ?_)
    rw [law_bind, law_sample, mean_bind]
    simp only [law_pure, mean_pure, ind_and, mean_mul]
    rw [mean_ind_true, coin_true]
    · rfl
    · exact ENNReal.ofReal_le_one.2 ((div_le_one (show 0 < geo L normRate by linarith)).2 k0)
  have sum : (∑ i ∈ range (208 * L), ENNReal.ofReal (1 - g / L) ^ i).toReal = geo (208 * L) (g / L) := by
    rw [ENNReal.toReal_sum fun i _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top, geo]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal x0]
  rw [all, (firstLaw _ p _).2, none_, true_, ENNReal.toReal_mul, ENNReal.toReal_mul, sum,
    ENNReal.toReal_ofReal (div_nonneg (by linarith) L0.le),
    ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith)), ← mul_geo]
  have : geo L normRate ≠ 0 := by linarith
  have : g ≠ 0 := by linarith
  field_simp
end Gyre.Online
