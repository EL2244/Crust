import RoomLocal.Statement.Signer
import AllLive.Proof.Facts.Smooth
import RoomLocal.Proof.SmoothRows
import Rime.Proof.Lemmas.Gaussian.HintGoodNum
import Common.Smoothing.Proof.Image
/-! # Most matrices are good -/
noncomputable section
namespace RoomLocal.Proof
open Classical Common Real Finset
open scoped ENNReal
open AllLive (εs es)
open AllLive.Proof (Ix stacked reorder smoothing_eq stacked_reorder)
open Common.Smoothing (epsA)

/-- The deviations at which a good matrix smooths. -/
def floors : Ix → ℝ := Sum.elim (fun _ => √(5 * V₀ / 2)) fun _ => √(2 * V₀)
theorem sq₁ : √(5 * V₀ / 2 : ℝ) ^ 2 = 5 * V₀ / 2 := sq_sqrt (by positivity)
theorem sq₂ : √(2 * V₀ : ℝ) ^ 2 = 2 * V₀ := sq_sqrt (by positivity)
theorem pos₁ : 0 < √(5 * V₀ / 2 : ℝ) := sqrt_pos.2 (by norm_num [V₀])
theorem pos₂ : 0 < √(2 * V₀ : ℝ) := sqrt_pos.2 (by norm_num [V₀])
theorem εs_cast : ENNReal.ofReal εs = 1 / 2 ^ 110 := Smoothing.ofReal_half_pow 110

/-- Goodness is that of the masked sum, on the stacked index. -/
theorem good_iff (A : Mat) : Good A ↔ MomentMatching.Good (stacked A) floors εs := by
  have mem (ξ : Vec 5 ℝ × Vec 6 ℝ) : (∀ z : Pair, Common.image A z = 0 → ∃ n : ℤ, ∑ j, z.1 j * ξ.1 j + ∑ j, z.2 j * ξ.2 j = n) ↔
      Sum.elim ξ.1 ξ.2 ∈ MomentMatching.dualLat (stacked A) :=
    ⟨fun h x hx => by simpa [Fintype.sum_sum_type] using h (fun j => x (.inl j), fun j => x (.inr j)) hx,
      fun h z hz => by simpa [Fintype.sum_sum_type] using h (Sum.elim z.1 z.2) hz⟩
  let F : {ξ : Vec 5 ℝ × Vec 6 ℝ // ξ ≠ 0 ∧ ∀ z : Pair, Common.image A z = 0 → ∃ n : ℤ, ∑ j, z.1 j * ξ.1 j + ∑ j, z.2 j * ξ.2 j = n} ≃
      {ξ : Ix → ℝ // ξ ∈ MomentMatching.dualLat (stacked A) ∧ ξ ≠ 0} :=
    { toFun ξ := ⟨Sum.elim ξ.1.1 ξ.1.2, (mem _).1 ξ.2.2, fun z => ξ.2.1 (Prod.ext (funext fun j => congrFun z (.inl j))
        (funext fun j => congrFun z (.inr j)))⟩
      invFun ξ := ⟨(fun j => ξ.1 (.inl j), fun j => ξ.1 (.inr j)), fun z => ξ.2.2 (funext fun i => by
        cases i
        · exact congrFun (congrArg Prod.fst z) _
        · exact congrFun (congrArg Prod.snd z) _), (mem _).2 (by
          have : (Sum.elim (fun j => ξ.1 (.inl j)) fun j => ξ.1 (.inr j)) = ξ.1 := by funext i; cases i <;> rfl
          simpa only [this] using ξ.2.1)⟩
      left_inv _ := rfl
      right_inv ξ := Subtype.ext (by funext i; cases i <;> rfl) }
  unfold Good MomentMatching.Good MomentMatching.smoothing
  rw [εs_cast, ← F.tsum_eq]
  refine iff_of_eq (congrArg (· ≤ _) (tsum_congr fun ξ => ?_))
  simp only [Fintype.sum_sum_type, floors, Sum.elim_inl, Sum.elim_inr, sq₁, sq₂, ← mul_sum]; rfl

theorem good_iff_blk (A : Mat) : Good A ↔ Rime.Lemmas.GaussianHints.Good (Rime.Constants.abar A)
    (Rime.Lemmas.Ring.blk 6 5 √(5 * V₀ / 2) √(2 * V₀)) (2 ^ (-((110 : ℕ) : ℤ))) := by
  have e1 : floors ∘ reorder = Rime.Lemmas.Ring.blk 6 5 √(5 * V₀ / 2) √(2 * V₀) := by funext i; cases i <;> rfl
  have e2 : εs = (2 : ℝ) ^ (-((110 : ℕ) : ℤ)) := by unfold εs; norm_num
  rw [good_iff, MomentMatching.Good, smoothing_eq reorder (stacked A) (Rime.Constants.abar A)
    (fun z => by rw [stacked_reorder]; exact AddEquiv.map_eq_zero_iff _), e1, e2]
  rfl
theorem good_iff_eps (A : Mat) : Good A ↔ epsA A (5 * V₀ / 2) (2 * V₀) ≤ εs := by
  have e1 : (2 : ℝ) ^ (-((110 : ℕ) : ℤ)) = εs := by unfold εs; norm_num
  have e2 : (fun i => Smoothing.dualVar (Rime.Lemmas.Ring.blk 6 5 √(5 * V₀ / 2 : ℝ) √(2 * V₀ : ℝ) i ^ 2)) =
      fun i => Smoothing.dualVar (Smoothing.blocks (5 * V₀ / 2) (2 * V₀) i) := by
    funext i; cases i
    · exact congrArg _ sq₁
    · exact congrArg _ sq₂
  rw [good_iff_blk, Rime.Lemmas.GaussianHints.Good, Rime.Lemmas.GaussianHints.Good.eps_eq (k := 6) (l := 5) A
    (Rime.Lemmas.Ring.blk_pos pos₁ pos₂), e1, e2, ENNReal.ofReal_le_ofReal_iff (by unfold εs; positivity)]
  rfl

theorem fewBad : (unif Mat).toOuterMeasure {A | ¬ Good A} ≤ 1 / 2 ^ 219 := by
  have h := Rime.Lemmas.GaussianHints.Good.share_of_cert (k := 6) (l := 5) pos₁ pos₂ le_rfl le_rfl
    (sq₁.trans (by norm_num [V₀])) (sq₂.trans (by norm_num [V₀])) first_ok second_ok total_le (a := 219) (b := 110) (by norm_num)
  rw [← mean_ind, one_div, ENNReal.inv_pow]
  refine le_of_eq_of_le (tsum_congr fun A => congrArg _ ?_) h
  simp only [good_iff_blk]; unfold ind Rime.Lemmas.Binding.ind; congr

/-- A good matrix smooths from these deviations on, at all centres. -/
theorem Good.smooths {A : Mat} (h : Good A) : Smoothing.Smooths εs √(5 * V₀ / 2) √(2 * V₀) A :=
  Smoothing.smooths_of_eps pos₁ pos₂ (by rw [sq₁, sq₂]; exact (good_iff_eps A).1 h) (by unfold εs; norm_num)

theorem goodMatrices : GoodMatrices := by
  refine ⟨fewBad, fun t A hV hA => ?_⟩
  have v : (V₀ : ℝ) < t.V := by exact_mod_cast hV
  have v0 : (0 : ℝ) ≤ V₀ := by positivity
  exact ((Good.smooths hA).gauss₂ (sqrt_le_sqrt (by linarith)) (sqrt_le_sqrt (by linarith))).1
end RoomLocal.Proof
