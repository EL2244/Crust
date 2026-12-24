import Glaze.Committees.Proof.Attempt.Masses
import Ogive.Proof.Attempt.Top
/-! # Lemma 5: one attempt -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Real Ogive
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (wide Good ec onCoset)
variable {ρ : Row} {τ : Test} {number : PMF ℕ} {A : Mat} {c : Challenge} {h : ℕ} {X : Fin h → Pair} {n' : ℤ} {εE : ℝ}

theorem Fit.wide (F : Fit ρ τ) : 1183 ^ 2 < ρ.V := by have := F.sizes.2.1; omega
theorem Fit.grid (F : Fit ρ τ) : ρ.Gridded := .inl F.sizes.1
theorem Fit.B_pos (F : Fit ρ τ) : 0 < ρ.B := by
  refine lt_of_le_of_ne (by unfold Row.B; positivity) fun e => ?_
  have := F.pad.1
  rw [← e] at this; nlinarith [sq_nonneg Row.D₂]
theorem real_apply (w v z) : realAttempt ρ τ n' number A c X (some (w, v, z)) =
    mean (each h fun _ => ρ.exactNonce A) fun y => ind ((fun g => ρ.value (image A (y g))) = w ∧ (if τ.Inside v then some y else none) = z) *
      mean (each h fun g => ρ.exactCount (y g) c (X g)) fun n => mean number fun E => ind (E - (n' + ∑ g, n g) = v ∧ τ.InRange (n' + ∑ g, n g)) := by
  rw [← mean_ind_eq]
  simp only [realAttempt, mean_bind', mean_pure', ← mean_mul, ← ind_and]
  refine mean_congr _ fun y _ => mean_congr _ fun n _ => mean_congr _ fun E _ => ind_congr ?_
  by_cases r : τ.InRange (n' + ∑ g, n g)
  · simp only [r, if_true, Option.some.injEq, Prod.mk.injEq, and_true]
    exact ⟨fun ⟨a, b, d⟩ => ⟨⟨a, b ▸ d⟩, b⟩, fun ⟨⟨a, d⟩, b⟩ => ⟨a, b, b ▸ d⟩⟩
  · simp only [r, if_false, reduceCtorEq, and_false]
theorem ideal_apply (w v z) : idealAttempt ρ τ n' A c X (some (w, v, z)) = (Fintype.card ρ.Value : ℝ≥0∞)⁻¹ ^ h * (shownLaw ρ τ h n' (some v) *
    mean (each h fun g => onCoset A (wide 1 ρ.V (third c (X g))) (ρ.point (w g))) fun y => ind ((if τ.Inside v then some y else none) = z)) := by
  rw [← mean_ind_eq, ← unif_values w]
  simp only [idealAttempt, mean_bind', mean_pure']
  rw [mean, tsum_eq_single w fun w' e => by simp [ind, e], mean, tsum_eq_single (some v) fun v' e => by
    rcases v' with _ | u
    · simp [ind]
    · simp [ind, show u ≠ v from fun x => e (congrArg _ x)]]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, third]
variable (e0 : 0 ≤ εE) (hk : RatioLe (.ofReal (1 + εE)) number (ideal ρ τ))
include e0 hk
theorem hit_le (R : Ranged ρ τ) {v : ℤ} (i : τ.Inside v) (m : ℤ) :
    mean number (fun E => ind (E - m = v ∧ τ.InRange m)) ≤ .ofReal ((1 + εE) * (1 - ρ.ϱ) * ρ.ϱ ^ (v + m)) := by
  by_cases r : τ.InRange m
  · simp only [r, and_true, mean_at]
    split_ifs with s
    · rw [mul_assoc, ENNReal.ofReal_mul (by linarith), ← Int.toNat_of_nonneg s, zpow_natCast, ← ideal_at (below_chain R r i s), Int.toNat_natCast]
      exact hk _
    · exact zero_le
  · simp [r]
omit e0 hk in
/-- **Lemma 5.** -/
theorem oneAttempt : OneAttempt := by
  intro ρ τ F h n' number εE A o X e0 hk hA hc hX ⟨w, v, z⟩
  have w1 := ρ.one_le_weight h n'
  have V0 : 0 < ρ.V := by have := F.wide; omega
  have e1 := one_le_ec
  have r0 := ρ.ϱ_pos; have r1 := sub_pos.2 ρ.ϱ_lt_one
  have short (g) := shorts ρ (X g) o V0 (hX g) hc
  have ζ0 : 0 ≤ ρ.ζ := by unfold Row.ζ; positivity
  set c := sampleInBall o
  set N := (Fintype.card ρ.Value : ℝ≥0∞)⁻¹
  have split : ENNReal.ofReal ((1 + εE) * ec ^ h * ρ.weight h n') = .ofReal (1 + εE) * .ofReal ec ^ h * .ofReal (ρ.weight h n') := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  have back : ENNReal.ofReal (ρ.weight h n') * shownLaw ρ τ h n' (some v) = .ofReal (mass ρ τ h n' v) := by
    rw [shown_some F.ranged, ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
  rw [real_apply, ideal_apply, split, mul_assoc (_ * _), mul_left_comm (ENNReal.ofReal (ρ.weight h n')), ← mul_assoc (ENNReal.ofReal (ρ.weight h n')), back, mass]
  by_cases i : τ.Inside v
  swap
  · simp only [if_neg i, mean_const]
    by_cases e : none = z
    swap
    · simp [e]
    simp only [e, and_true, ind_true, mul_one]
    refine (mean_mono _ fun y _ => mul_le_mul_right ((mean_mono _ fun n _ => hk.mean_le _).trans_eq (mean_mul ..)) _).trans ?_
    simp only [mul_left_comm _ (ENNReal.ofReal (1 + εE)), mean_mul]
    refine (mul_le_mul_right (joint_le X w (fun g n => joints ρ A c (X g) (w g) n F.wide F.grid hA F.B_pos (short g)) _) _).trans_eq ?_
    rw [offWindow_eq, Row.normalCount_eq, mean_map', mul_pow]; ring
  simp only [if_pos i]
  rcases z with _ | y
  · simp
  simp only [Option.some.injEq, mean_ind_eq, each_apply]
  rw [mean, tsum_eq_single y fun y' e => by simp [e], each_apply]
  by_cases e : (fun g => ρ.value (image A (y g))) = w
  swap
  · simp [e]
  have one (g) : ρ.exactNonce A (y g) * mean (ρ.exactCount (y g) c (X g)) (fun n => .ofReal (ρ.ϱ ^ n)) ≤
      .ofReal (exp (-(ρ.Λ / 3))) * (.ofReal ec * N * onCoset A (wide 1 ρ.V (third c (X g))) (ρ.point (w g)) (y g)) := by
    rw [mean_count ditherMean ((short g).trans (by nlinarith [sq_nonneg ρ.B])), mul_left_comm]
    refine mul_le_mul_right ?_ _
    by_cases z : ρ.exactNonce A (y g) = 0
    · rw [z, zero_mul]; exact zero_le
    · rw [← congrFun e g, (points ρ F.grid).2 _ (onGrid_of_exact V0 z)]
      exact tilts ρ A c (X g) (y g) F.wide F.grid hA
  have m : ENNReal.ofReal ((1 + εE) * (1 - ρ.ϱ) * ρ.ϱ ^ (v + n')) * .ofReal (exp (-(ρ.Λ / 3))) ^ h = .ofReal (1 + εE) * .ofReal (onWindow ρ h n' v) := by
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), onWindow]
    congr 1; rw [show h * -(ρ.Λ / 3) = -(h * ρ.Λ / 3) by ring]; ring
  rw [ind_pos ⟨e, rfl⟩, one_mul]
  refine (mul_le_mul_right (mean_mono _ fun n _ => (hit_le e0 hk F.ranged i _).trans_eq (by rw [← add_assoc])) _).trans ?_
  rw [mean_total _ (by positivity), mul_left_comm, ← prod_mul_distrib]
  refine (mul_le_mul_right (prod_le_prod' fun g _ => one g) _).trans_eq ?_
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [← mul_assoc, m]; ring
end Glaze.Committees
