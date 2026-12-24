import Ogive.Proof.Attempt.OneParts
/-! # Lemma 4: one attempt -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (wide Good ec eps onCoset RealPair ix)
open AllLive (wt shift Filter)
open RimeCapped (coin sure)
namespace Three
variable {ρ : Row} {κ : Choice} {kit : PMF ℕ} {A : Mat} {c : Challenge} {h : ℕ} {X : Fin h → Pair} {n' : ℤ} {εE : ℝ}

theorem real_apply (x : Outcome ρ h) : realAttempt ρ κ kit A c X n' (some x) =
    mean (each h fun _ => ρ.exactNonce A) fun y => mean (each h fun g => ρ.exactCount (y g) c (X g)) fun n => mean kit fun E =>
      ind ((κ.low ≤ n' + ∑ g, n g ∧ n' + ∑ g, n g ≤ κ.high) ∧ (fun g => ρ.value (image A (y g))) = x.1 ∧
        (if ρ.verdict E 0 ((n' + ∑ g, n g : ℤ) + ρ.lo) = 1 then some y else none) = x.2) := by
  rw [← mean_ind_eq]
  simp only [realAttempt, mean_bind', mean_pure']
  refine mean_congr _ fun y _ => mean_congr _ fun n _ => mean_congr _ fun E _ => ind_congr ?_
  by_cases r : κ.low ≤ n' + ∑ g, n g ∧ n' + ∑ g, n g ≤ κ.high
  · rw [if_pos r, Option.some.injEq, Prod.ext_iff, and_iff_right r]
  · rw [if_neg r]; simp only [reduceCtorEq, r, false_and]
theorem ideal_apply (r0 : 0 ≤ ρ.rate h n') (r1 : ρ.rate h n' ≤ 1) (v : Fin h → ρ.Value) (z : Option (Fin h → Pair)) :
    idealAttempt ρ A c X n' (v, z) = (Fintype.card ρ.Value : ℝ≥0∞)⁻¹ ^ h * z.elim (.ofReal (1 - ρ.rate h n')) fun y =>
      .ofReal (ρ.rate h n') * ∏ g, onCoset A (wide 1 ρ.V (third c (X g))) (ρ.point (v g)) (y g) := by
  rw [← mean_ind_eq, ← unif_values v]
  simp only [idealAttempt, mean_bind', mean_pure']
  rw [mean, tsum_eq_single v fun v' e => by simp [ind, e], RimeCapped.mean_coin r0 r1]
  congr 1
  cases z with
  | none => simp [ind]
  | some y => simp only [if_true, Prod.mk.injEq, true_and, Option.some.injEq, mean_ind_eq, each_apply, Bool.false_eq_true, if_false,
      reduceCtorEq, ind_neg not_false, mean_const, mul_zero, add_zero, Option.elim, third]
variable (F : Fit ρ κ) (K : Ogive.Kits) (e0 : 0 ≤ εE) (hk : ∀ k, kit k ≤ .ofReal ((1 + εE) * ρ.idealKit k))
include F K e0 hk
theorem pass_le (v : Fin h → ρ.Value) (y : Fin h → Pair) : realAttempt ρ κ kit A c X n' (some (v, some y)) ≤
    ind ((fun g => ρ.value (image A (y g))) = v) * (.ofReal ((1 + εE) * ρ.ϱ ^ n') *
      ∏ g, ρ.exactNonce A (y g) * mean (ρ.exactCount (y g) c (X g)) fun n => .ofReal (ρ.ϱ ^ n)) := by
  rw [real_apply, mean, tsum_eq_single y fun y' e => ?_, prod_mul_distrib, mul_left_comm (ENNReal.ofReal _), ← mean_total _ (by linarith),
    each_apply, mul_left_comm]
  · refine mul_le_mul_right ((mean_mono _ fun n _ => ?_).trans_eq (mean_mul ..)) _
    by_cases r : κ.low ≤ n' + ∑ g, n g ∧ n' + ∑ g, n g ≤ κ.high
    · refine le_trans ?_ (mul_le_mul_right (K ρ kit εE _ F.sizes.2.1 e0 hk (F.range.1.trans r.1) (r.2.trans F.range.2.1)).1 _)
      rw [← mean_mul]
      refine mean_mono _ fun E _ => ?_
      rw [← ind_and]
      refine ind_mono fun a => ⟨a.2.1, by_contra fun b => ?_⟩
      have := a.2.2
      rw [if_neg b] at this; cases this
    · simp [ind, r]
  · refine mul_eq_zero_of_right _ (nonpos_iff_eq_zero.1 (mean_le _ fun n _ => mean_le _ fun E _ => (ind_neg fun a => ?_).le))
    have := a.2.2
    split_ifs at this
    exact e (Option.some.inj this)
theorem miss_le (v : Fin h → ρ.Value) : realAttempt ρ κ kit A c X n' (some (v, none)) ≤ .ofReal (1 + εE) *
    mean (each h fun _ => ρ.exactNonce A) fun y => ind ((fun g => ρ.value (image A (y g))) = v) *
      mean (each h fun g => ρ.exactCount (y g) c (X g)) fun n => .ofReal (1 - ρ.ϱ ^ (n' + ∑ g, n g)) := by
  rw [real_apply, ← mean_mul]
  refine mean_mono _ fun y _ => ?_
  rw [mul_left_comm, ← mean_mul, ← mean_mul]
  refine mean_mono _ fun n _ => ?_
  by_cases r : κ.low ≤ n' + ∑ g, n g ∧ n' + ∑ g, n g ≤ κ.high
  · refine le_trans ?_ (mul_le_mul_right (K ρ kit εE _ F.sizes.2.1 e0 hk (F.range.1.trans r.1) (r.2.trans F.range.2.1)).2 _)
    rw [← mean_mul]
    refine mean_mono _ fun E _ => ?_
    rw [← ind_and]
    exact ind_mono fun a => ⟨a.2.1, fun b => by have := a.2.2; rw [if_pos b] at this; cases this⟩
  · simp [ind, r]
omit F K e0 hk in
/-- **Lemma 4.** -/
theorem oneAttempt_of (P : Points) (T : Tilts) (J : Joints) (S : Shorts) (K : Ogive.Kits) (D : DitherMean) (W : Weights) : OneAttempt := by
  intro ρ κ F h n'
  obtain ⟨w, p0, m0, w1, r0, r1, mm⟩ := (W ρ h).2.2 n'
  refine ⟨w, fun kit εE A o X e0 hk hA hc hX ⟨v, z⟩ => ?_⟩
  have V0 : 0 < ρ.V := by have := F.wide; omega
  have e1 := one_le_ec
  have short (g) := S ρ (X g) o V0 (hX g) hc
  have ζ0 : 0 ≤ ρ.ζ := by unfold Row.ζ; positivity
  set c := sampleInBall o
  set N := (Fintype.card ρ.Value : ℝ≥0∞)⁻¹
  have split : ENNReal.ofReal ((1 + εE) * ec ^ h * ρ.weight h n') = .ofReal (1 + εE) * .ofReal ec ^ h * .ofReal (ρ.weight h n') := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  rw [ideal_apply r0.le r1, split]
  cases z with
  | none =>
    refine (miss_le F K e0 hk v).trans ((mul_le_mul_right (joint_le X v (fun g n =>
      J ρ A c (X g) (v g) n F.wide F.grid hA F.B_pos (short g)) _) _).trans_eq ?_)
    have : ENNReal.ofReal (ρ.miss h n') = .ofReal (ρ.weight h n') * .ofReal (1 - ρ.rate h n') := by
      rw [← ENNReal.ofReal_mul (by positivity), Row.rate, mul_sub, mul_div_cancel₀ _ (by positivity), ← w]; congr 1; ring
    rw [Row.normalCount, mean_map'] at mm
    rw [show mean (each h fun _ => ρ.single) _ = _ from mm, this, Option.elim, mul_pow]; ring
  | some y =>
    refine (pass_le F K e0 hk v y).trans ?_
    by_cases e : (fun g => ρ.value (image A (y g))) = v
    swap
    · rw [ind_neg e, zero_mul]; exact zero_le
    have one (g) : ρ.exactNonce A (y g) * mean (ρ.exactCount (y g) c (X g)) (fun n => .ofReal (ρ.ϱ ^ n)) ≤
        .ofReal (exp (-(ρ.Λ / 3))) * (.ofReal ec * N * onCoset A (wide 1 ρ.V (third c (X g))) (ρ.point (v g)) (y g)) := by
      rw [mean_count D ((short g).trans (by nlinarith [sq_nonneg ρ.B])), mul_left_comm]
      refine mul_le_mul_right ?_ _
      by_cases z : ρ.exactNonce A (y g) = 0
      · rw [z, zero_mul]; exact zero_le
      · rw [← congrFun e g, (P ρ F.grid).2 _ (onGrid_of_exact V0 z)]
        exact T ρ A c (X g) (y g) F.wide F.grid hA
    have : ENNReal.ofReal (ρ.weight h n') * .ofReal (ρ.rate h n') = .ofReal (ρ.ϱ ^ n') * .ofReal (exp (-(ρ.Λ / 3))) ^ h := by
      rw [← ENNReal.ofReal_mul (by positivity), Row.rate, mul_div_cancel₀ _ (by positivity), Row.pass, ← ENNReal.ofReal_pow (exp_pos _).le,
        ← exp_nat_mul, ← ENNReal.ofReal_mul (zpow_pos ρ.ϱ_pos _).le]
      congr 3; ring
    rw [ind_pos e, one_mul, ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right (prod_le_prod' fun g _ => one g) _).trans_eq ?_
    simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Option.elim]
    calc _ = .ofReal (1 + εE) * .ofReal ec ^ h * (.ofReal (ρ.ϱ ^ n') * .ofReal (exp (-(ρ.Λ / 3))) ^ h) * (N ^ h *
          ∏ g, onCoset A (wide 1 ρ.V (third c (X g))) (ρ.point (v g)) (y g)) := by ring
      _ = _ := by rw [← this]; ring
end Three
end Ogive
