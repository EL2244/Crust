import QuantumEngine.QueryLayers
import QuantumEngine.CollapsingConstants
/-! Layers of queries: the two forms of a, and an instance. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
namespace Deep
variable (𝒟 : Deep W X Y) {c p : ℝ} {w : ℕ} (c0 : 0 ≤ c) (p0 : 0 ≤ p) (hw : ∀ j < 𝒟.q, 𝒟.wd j ≤ w)
include c0 p0 hw
theorem a_one : ∑ j ∈ range 𝒟.q, √(c * 𝒟.wd j * (𝒟.tot j + 2 * 𝒟.wd j) * p) ≤ √(c * 𝒟.σ ^ 2 * (𝒟.tot 𝒟.q + w) * p) := by
  have σ0 : 0 ≤ 𝒟.σ := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [show c * 𝒟.σ ^ 2 * (𝒟.tot 𝒟.q + w) * p = 𝒟.σ ^ 2 * (c * (𝒟.tot 𝒟.q + w) * p) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq σ0, σ, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have a : 𝒟.tot (j + 1) ≤ 𝒟.tot 𝒟.q := Finset.sum_le_sum_of_subset (range_subset_range.2 (mem_range.1 hj))
  rw [tot, Finset.sum_range_succ, ← tot] at a
  have b : (𝒟.tot j + 2 * 𝒟.wd j : ℝ) ≤ 𝒟.tot 𝒟.q + w := by
    have := hw j (mem_range.1 hj); exact_mod_cast (by omega : 𝒟.tot j + 2 * 𝒟.wd j ≤ 𝒟.tot 𝒟.q + w)
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt ((show _ ≤ c * 𝒟.wd j * (𝒟.tot 𝒟.q + w) * p by gcongr).trans_eq (by ring))
theorem a_two : ∑ j ∈ range 𝒟.q, √(c * 𝒟.wd j * (𝒟.tot j + 2 * 𝒟.wd j) * p) ≤ √(4 / 9 * c * w ^ 2 * (𝒟.q + 2) ^ 3 * p) := by
  have s := sqrt_sum (𝒟.q + 2)
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at s
  have s' : ∑ j ∈ range 𝒟.q, √((j + 1 + 1 : ℕ) : ℝ) ≤ 2 / 3 * √((𝒟.q + 2 : ℕ) : ℝ) ^ 3 := by
    linarith [Real.sqrt_nonneg ((0 + 1 : ℕ) : ℝ), Real.sqrt_nonneg ((0 : ℕ) : ℝ)]
  refine (Finset.sum_le_sum (g := fun j => √((j + 1 + 1 : ℕ) : ℝ) * √(c * w ^ 2 * p)) fun j hj => ?_).trans
    (Real.le_sqrt_of_sq_le ?_)
  · have a : 𝒟.tot j ≤ j * w := (Finset.sum_le_card_nsmul _ _ w fun m hm =>
      hw m ((mem_range.1 hm).trans (mem_range.1 hj))).trans_eq (by simp)
    have a' : (𝒟.tot j : ℝ) ≤ j * w := by exact_mod_cast a
    have b : (𝒟.wd j : ℝ) ≤ w := by exact_mod_cast hw j (mem_range.1 hj)
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt ((show _ ≤ c * w * (j * w + 2 * w) * p by gcongr).trans_eq (by push_cast; ring))
  · rw [← Finset.sum_mul, mul_pow, Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s' 2) (by positivity)).trans_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
end Deep
theorem two_more {σ m p : ℝ} (σ0 : 0 ≤ σ) (m0 : 0 ≤ m) (p0 : 0 ≤ p) :
    (√(3 * σ ^ 2 * m * p) + 4 * √(p / 2)) ^ 2 ≤ 3 * (σ + √2) ^ 2 * (m + 2) * p := by
  have a : √(3 * σ ^ 2 * m * p) ≤ σ * √(3 * (m + 2) * p) := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [mul_nonneg (sq_nonneg σ) p0]⟩
  have b : 4 * √(p / 2) ≤ √2 * √(3 * (m + 2) * p) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg m0 p0]
  refine (pow_le_pow_left₀ (by positivity) (add_le_add a b) 2).trans_eq ?_
  rw [← add_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
/-- One layer of width q: at the distinct addresses a j x, add the answers to the registers j. -/
def par {Z : Type} [Fintype Z] [AddGroup Y] (q : ℕ) (a : ℕ → Z → X) : Stage (Z × (Fin q → Y)) X Y where
  q := q
  v _ := pm fun w => w
  ad j w := a j w.1
  n j y := pm fun w => (w.1, fun l => if l.1 = j then y + w.2 l else w.2 l)
  uv _ := pm_uni fun _ _ e => e
  un j := qm_uni _ (σ := fun y (w : Z × (Fin q → Y)) => (w.1, fun l => if l.1 = j then y + w.2 l else w.2 l))
    (fun _ _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (funext fun l => by
      have := congrFun (Prod.ext_iff.1 e).2 l
      by_cases c : l.1 = j <;> simpa [c] using this)) fun _ _ => rfl
theorem par_works {Z : Type} [Fintype Z] [AddGroup Y] (q : ℕ) (a : ℕ → Z → X)
    (h : ∀ z, ∀ j < q, ∀ j' < q, a j z = a j' z → j = j') : (par (Y := Y) q a).Lay ∧ (par (Y := Y) q a).Grp := by
  refine ⟨⟨fun t w w' ne j => ?_, fun t H w w' ne j => ?_, fun w => h w.1⟩,
    grp_of_add (fun j y w => (w.1, fun l => if l.1 = j then y + w.2 l else w.2 l)) (fun _ _ => rfl) (fun _ _ _ => rfl)
      fun t y y' w => Prod.ext rfl (funext fun l => by by_cases c : l.1 = t <;> simp [c, add_assoc])⟩
  · obtain rfl : w = w' := by by_contra c; exact ne (if_neg c)
    rfl
  · simp only [par, qm, pm, Matrix.of_apply] at ne
    refine congrArg (a j) (by_contra fun n => ne ?_)
    by_cases c : a t w.1 = a t w'.1
    · exact (if_pos c).trans (if_neg fun e => n (by rw [e]))
    · exact if_neg c

end QueryEngine
