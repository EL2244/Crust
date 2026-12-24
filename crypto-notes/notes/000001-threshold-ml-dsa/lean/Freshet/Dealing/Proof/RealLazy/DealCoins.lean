import Freshet.Dealing.Proof.RealLazy.Steps
import Freshet.Dealing.Proof.RealLazy.Read
/-! # The coins of an honest deal, from their hidden part and the rest

A dealer's coins are uniform, part by part. So they have the law of `merge` applied to independent uniform seeds, a
uniform master, the values at 0 of another uniform draw of rows, and a uniform rest (`coins_law`). -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting}
/-- Seven independent draws, in two orders. -/
theorem mean_reorder {A1 A2 A3 A4 A5 A6 A7 : Type} (pσ : PMF A1) (p1 : PMF A2) (p2 : PMF A3) (p3 : PMF A4) (pm : PMF A5)
    (p4 : PMF A6) (pr : PMF A7) (K : A1 → A2 → A3 → A4 → A5 → A6 → A7 → ℝ≥0∞) :
    (mean pσ fun σ => mean p1 fun x1 => mean p2 fun x2 => mean p3 fun x3 => mean pm fun m => mean p4 fun x4 =>
      mean pr fun r => K σ x1 x2 x3 m x4 r) =
    mean pr fun r => mean pσ fun σ => mean pm fun m => mean p1 fun x1 => mean p2 fun x2 => mean p3 fun x3 =>
      mean p4 fun x4 => K σ x1 x2 x3 m x4 r := by
  simp only [mean_comm p4 pr, mean_comm pm pr, mean_comm p3 pr, mean_comm p2 pr, mean_comm p1 pr, mean_comm pσ pr,
    mean_comm p3 pm, mean_comm p2 pm, mean_comm p1 pm]

/-- Rows by their values at 0 and their other coefficients. -/
def rowsEquiv (G : Setting) :
    (Fin G.V → Fin 4 → G.F) × (Fin G.V → Fin 4 → Fin G.f → G.F) ≃ (Fin G.V → Fin 4 → Row G) where
  toFun p := fun v k => Fin.cons (p.1 v k) (p.2 v k)
  invFun R := (fun v k => R v k 0, fun v k => Fin.tail (R v k))
  left_inv _ := rfl
  right_inv R := by funext v k; exact Fin.cons_self_tail (R v k)
theorem mean_rows (Φ : (Fin G.V → Fin 4 → Row G) → ℝ≥0∞) :
    mean (unif (Fin G.V → Fin 4 → Row G)) Φ = mean (unif (Fin G.V → Fin 4 → G.F)) fun r0 =>
      mean (unif (Fin G.V → Fin 4 → Fin G.f → G.F)) fun x => Φ fun v k => Fin.cons (r0 v k) (x v k) := by
  rw [← mean_unif_congr (rowsEquiv G), mean_unif_prod]; rfl
theorem mean_seeds (Φ : (Lot G → Op × (Fin G.f → Op)) → ℝ≥0∞) :
    mean (unif (Lot G → Op × (Fin G.f → Op))) Φ = mean (unif (Lot G → Op)) fun σ =>
      mean (unif (Lot G → Fin G.f → Op)) fun x => Φ fun a => (σ a, x a) := by
  rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow (Lot G) (fun _ => Op) (fun _ => Fin G.f → Op)).symm,
    mean_unif_prod]; rfl
/-- The values at 0 of the coins' rows are uniform. -/
theorem mean_rows_zero (κ : Fin G.U) (l : Party G) (Φ : (Fin G.V → Fin 4 → G.F) → ℝ≥0∞) :
    mean (Point.law (G := G) (.coins κ l)) (fun c => Φ fun v k => c.rows v k 0) = mean (unif (Fin G.V → Fin 4 → G.F)) Φ := by
  simp only [Point.law, mean_bind', mean_pure', mean_const]
  rw [mean_rows]
  simp only [Fin.cons_zero, mean_const]

/-- **The law of the coins.** -/
theorem coins_law (κ : Fin G.U) (l : Party G) : Point.law (G := G) (.coins κ l) =
    (Point.law (G := G) (.coins κ l)).bind fun c' => (each G.Λ fun _ => unif Op).bind fun σ => (unif Op).bind fun m =>
      (restLaw G).map (merge σ m fun v k => c'.rows v k 0) := by
  refine ext_mean fun Φ => ?_
  rw [mean_bind, ← unif_pi]
  simp only [mean_bind, mean_map]
  rw [mean_rows_zero κ l fun r0 => mean (unif (Lot G → Op)) fun σ => mean (unif Op) fun m =>
    mean (restLaw G) fun x => Φ (merge σ m r0 x)]
  simp only [Point.law, restLaw, mean_bind', mean_pure', merge]
  rw [mean_seeds]
  simp only [mean_unif_prod (α := Op) (β := Fin G.f → Op), mean_rows]
  exact mean_reorder _ _ _ _ _ _ _ _
end Freshet.Dealing.RealLazy
