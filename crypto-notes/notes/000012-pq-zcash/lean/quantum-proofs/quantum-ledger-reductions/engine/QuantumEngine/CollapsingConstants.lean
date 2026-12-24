import QuantumEngine.CollapsingSessions
import QuantumEngine.HistoryReading
/-! The collapsing bound: constants, the standard oracle, an instance. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

theorem col_arith {c t p : ℝ} (c1 : 1 ≤ c) (t0 : 0 ≤ t) (p0 : 0 ≤ p) :
    (√(c * t ^ 3 * p) + 4 * √(p / 2)) ^ 2 ≤ c * (t + 2) ^ 3 * p := by
  have c0 : 0 ≤ c := by linarith
  have a : √(c * t ^ 3 * p) * √(p / 2) ≤ c * (3 * t ^ 2 + 6 * t) * p / 4 := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have x : 0 ≤ c * t ^ 3 * p ^ 2 := by positivity
    have y : 0 ≤ c ^ 2 * t ^ 4 * p ^ 2 := by positivity
    have z : 0 ≤ c ^ 2 * t ^ 2 * p ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right c1 x]
  rw [add_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right c1 p0]
theorem r_arith {c ρ e ϱ : ℝ} (ϱ0 : 0 ≤ ϱ) (ϱ1 : ϱ ≤ 1 / 2 ^ 16) (c3 : 3 ≤ c) (e0 : 0 ≤ e) (he : c ≤ e ^ 2)
    (h : c + 9 / 2 ^ 16 + 3 * e / 2 ^ 8 ≤ ρ ^ 2) :
    3 * ϱ ≤ (ρ * √ϱ) ^ 2 ∧ c * ϱ + (3 * ϱ) ^ 2 + √(c * ϱ) * (3 * ϱ) ≤ (ρ * √ϱ) ^ 2 := by
  have a : √(c * ϱ) ≤ e / 2 ^ 8 := Real.sqrt_le_iff.2 ⟨by positivity,
    (mul_le_mul he ϱ1 ϱ0 (sq_nonneg e)).trans_eq (by ring)⟩
  have b := mul_le_mul_of_nonneg_right h ϱ0
  rw [mul_pow, Real.sq_sqrt ϱ0]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right a ϱ0, mul_le_mul_of_nonneg_right ϱ1 ϱ0, mul_nonneg e0 ϱ0,
    mul_le_mul_of_nonneg_right c3 ϱ0]
theorem sum_arith {a k p t ρ m : ℝ} (a0 : 0 ≤ a) (k0 : 0 ≤ k) (p0 : 0 ≤ p) (t0 : 0 ≤ t) (h : 21 * ρ ^ 2 + 3 ≤ m) {β u : ℝ}
    (hβ : β = √((a + 2 * k) * p)) (hu : u = (t + 1) * (ρ * √(k * p))) :
    β ^ 2 + 6 * β * u + 3 * u ^ 2 ≤ (3 / 2 * a + m * k * (t + 1) ^ 2) * p := by
  have b : β ^ 2 = (a + 2 * k) * p := by rw [hβ, Real.sq_sqrt (by positivity)]
  have c : u ^ 2 = ρ ^ 2 * ((t + 1) ^ 2 * (k * p)) := by rw [hu, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have d := mul_le_mul_of_nonneg_right h (show 0 ≤ (t + 1) ^ 2 * (k * p) by positivity)
  have e := mul_le_mul_of_nonneg_right (show 1 ≤ (t + 1) ^ 2 by nlinarith) (mul_nonneg k0 p0)
  nlinarith [sq_nonneg (β - 6 * u)]
theorem p_small {k : ℕ} {p : ℝ} (k0 : 0 < k) (p0 : 0 ≤ p) (h : k * p ≤ 1 / 2 ^ 16) : p ≤ 1 / 6 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast k0
  nlinarith [mul_le_mul_of_nonneg_right this p0]
theorem pm_mul (σ τ : W → W) : pm σ * pm τ = pm fun w => σ (τ w) := by
  ext w w'; simp [pm, Matrix.mul_apply]
theorem grp_of_add [AddGroup Y] {𝒮 : Stage W X Y} (σ : ℕ → Y → W → W) (e : ∀ t y, 𝒮.n t y = pm (σ t y))
    (k : ∀ t y w, 𝒮.ad t (σ t y w) = 𝒮.ad t w) (a : ∀ t y y' w, σ t y (σ t y' w) = σ t (y + y') w) : 𝒮.Grp := fun t H => by
  rw [show 𝒮.n t = fun y => pm (σ t y) from funext (e t), Finset.mul_sum]
  simp only [qm_pm _ (k t), pm_mul, k, a]
  ext w w'
  simp only [Matrix.sum_apply, pm, Matrix.of_apply]
  exact Equiv.sum_comp (Equiv.addLeft (H (𝒮.ad t w'))) fun y => if w = σ t y w' then (1 : ℂ) else 0
theorem flat_fst {Dg R : Type} [Fintype Dg] [Fintype R] [DecidableEq (Dg × R)] [Nonempty (Dg × R)] :
    Flat (Prod.fst : Dg × R → Dg) (1 / Fintype.card Dg) := fun d => by
  have c : (0 : ℝ) < Fintype.card Dg := by exact_mod_cast Fintype.card_pos_iff.2 ⟨d⟩
  rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc, one_div_mul_cancel c.ne', one_mul]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (t := univ) Prod.snd (fun _ _ => by simp) fun y a y' a' e => ?_)
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at a a'
  exact Prod.ext (a.trans a'.symm) e
/-- One standard query: (x, y) ↦ (x, H x + y). -/
def ask (X Y : Type) [Fintype X] [Fintype Y] [AddGroup Y] : Stage (X × Y) X Y where
  q := 1
  v _ := pm fun w => w
  ad _ := Prod.fst
  n _ y := pm fun w => (w.1, y + w.2)
  uv _ := pm_uni fun _ _ e => e
  un _ := qm_uni _ (σ := fun y (w : X × Y) => (w.1, y + w.2))
    (fun _ _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (add_left_cancel (Prod.ext_iff.1 e).2)) fun _ _ => rfl
theorem ask_works [AddGroup Y] {Dg : Type} (cut : Y → Dg) (i : X × Y → ℂ) (hi : ∀ w, i w ≠ 0 → w.2 = 0) :
    (ask X Y).Grp ∧ Pre cut ((ask X Y).out i) (fun w (_ : Fin 1) => cut w.2) fun w _ => w.1 := by
  refine ⟨grp_of_add (fun _ y w => (w.1, y + w.2)) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => by simp [add_assoc],
    fun H w ne _ => ?_⟩
  simp only [Stage.out, ask, Stage.mat] at ne
  rw [qm_pm Prod.fst (σ := fun y (w : X × Y) => (w.1, y + w.2)) fun _ _ => rfl, pm_mul, pm_mul] at ne
  obtain ⟨w', -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  rw [mul_ne_zero_iff] at n
  obtain rfl : w = (w'.1, H w'.1 + w'.2) := by
    by_contra c; exact n.1 (if_neg c)
  simp [hi w' n.2]

end QueryEngine
