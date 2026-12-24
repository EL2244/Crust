import LowerBounds.Leak.Statement.Reuse
import Common.Tools.Mean
/-! # Preprocessing that two sessions share -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal
variable {Y β : Type}

theorem mean_point (p : PMF β) (x : β) (E : β → Prop) [DecidablePred E] (f : β → ℝ≥0∞) (h : ∀ y, E y ↔ y = x) :
    mean p (fun y => if E y then f y else 0) = p x * f x := by
  rw [mean, tsum_eq_single x fun y hy => by simp [h, hy], if_pos ((h x).2 rfl)]

theorem apply_le_map {γ : Type} (p : PMF β) (f : β → γ) (x : β) : p x ≤ p.map f (f x) := by
  rw [PMF.map_apply]
  exact le_trans (by simp) (ENNReal.le_tsum x)

theorem reuse : Reuse := by
  intro Y _ p a1 a2 u1 u2 z1 z2
  rw [shownTwice, shownOnce, shownOnce,
    mean_point p (z1 - u1, z2 - u2) (fun y => y.1 + u1 = z1 ∧ y.2 + u2 = z2) (fun y => a1 y.1 * a2 y.2)
      fun y => by simp [Prod.ext_iff, eq_sub_iff_add_eq],
    mean_point _ (z1 - u1) (fun y => y + u1 = z1) a1 fun y => eq_sub_iff_add_eq.symm,
    mean_point _ (z2 - u2) (fun y => y + u2 = z2) a2 fun y => eq_sub_iff_add_eq.symm]
  have h1 := apply_le_map p Prod.fst (z1 - u1, z2 - u2)
  have h2 := apply_le_map p Prod.snd (z1 - u1, z2 - u2)
  have t1 := (p.map Prod.fst).apply_ne_top (z1 - u1)
  have t2 := (p.map Prod.snd).apply_ne_top (z2 - u2)
  dsimp only at h1 h2 ⊢
  generalize p.map Prod.fst (z1 - u1) = m1 at *
  generalize p.map Prod.snd (z2 - u2) = m2 at *
  generalize p (z1 - u1, z2 - u2) = x at *
  by_cases h : m1 * m2 = 0
  · have : x = 0 := by rcases mul_eq_zero.1 h with rfl | rfl <;> simpa using ‹x ≤ 0›
    simp [this]
  · calc x * (a1 (z1 - u1) * a2 (z2 - u2)) = a1 (z1 - u1) * a2 (z2 - u2) * (m1 * m2 * (x / (m1 * m2))) := by
          rw [ENNReal.mul_div_cancel h (ENNReal.mul_ne_top t1 t2), mul_comm]
      _ = _ := by ring

theorem mean_interval (lo : ℤ) (w : ℕ) (g : ℤ → ℝ≥0∞) :
    mean (interval lo w) g = mean (unif (Fin (w + 1))) fun v => g (lo + v.val) := mean_map' _ _ _

theorem interval_hit {lo x : ℤ} {w : ℕ} (h1 : lo ≤ x) (h2 : x ≤ lo + w) (E : ℤ → Prop) [DecidablePred E] (h : ∀ y, E y ↔ y = x) (k : ℝ≥0∞) :
    mean (interval lo w) (fun y => if E y then k else 0) = ((w + 1 : ℕ) : ℝ≥0∞)⁻¹ * k := by
  rw [mean_interval, mean_point _ (⟨(x - lo).toNat, by omega⟩ : Fin (w + 1)) (fun v => E (lo + v.val)) (fun _ => k)
    fun v => by rw [h, Fin.ext_iff]; dsimp only; omega]
  simp

theorem reuseBoxes : ReuseBoxes := by
  intro wide narrow r u1 u2 z1 z2 h1 h2 test
  have hu1 := abs_le.1 h1
  have hu2 := abs_le.1 h2
  simp only [shownTwice, boxes, mean_bind', mean_pure']
  split_ifs with hz
  · have hz1 := abs_le.1 (show |z1| ≤ wide - narrow - r by omega)
    have hz2 := abs_le.1 (show |z2| ≤ wide - narrow - r by omega)
    rw [mean_interval, ← mean_const (unif (Fin (2 * narrow + 1))) (1 / _)]
    refine congrArg _ (funext fun v => ?_)
    have hv := v.2
    generalize hx : -(narrow : ℤ) + v.val = x
    have e : ∀ x1 x2 : ℤ, (if x1 + x + u1 = z1 ∧ x2 + x + u2 = z2 then test u1 (x1 + x) * test u2 (x2 + x) else 0) =
        if x2 + x + u2 = z2 then (if x1 + x + u1 = z1 then 1 else 0) else 0 := fun x1 x2 => by
      by_cases a : x1 + x + u1 = z1 <;> by_cases b : x2 + x + u2 = z2 <;> simp [test, a, b, hz.1, hz.2]
    simp only [e]
    have e2 : ∀ k, mean (interval (-wide) (2 * wide)) (fun x2 => if x2 + x + u2 = z2 then k else 0) = _ :=
      interval_hit (x := z2 - u2 - x) (by omega) (by push_cast; omega) (fun y => y + x + u2 = z2) fun y => by omega
    simp only [e2, mean_mul]
    rw [interval_hit (x := z1 - u1 - x) (by omega) (by push_cast; omega) (fun y => y + x + u1 = z1) (fun y => by omega), mul_one, one_div,
      ENNReal.inv_pow, sq]
    push_cast; rfl
  · have e : ∀ x x1 x2 : ℤ, (if x1 + x + u1 = z1 ∧ x2 + x + u2 = z2 then test u1 (x1 + x) * test u2 (x2 + x) else 0) = 0 :=
      fun x x1 x2 => by
        split_ifs with a
        · simp only [test, a.1, a.2]
          rcases not_and_or.1 hz with b | b <;> simp [b]
        · rfl
    simp only [e, mean_const]

end LowerBounds.Leak
