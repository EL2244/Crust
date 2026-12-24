import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.PlantBox
import Glaze.Game.Quantum.Proof.Argument.PlantTree
/-! # A tree from the nodes on one path and their siblings -/
namespace Glaze.Game.At228.Quantum.Argument.Plant
export Glaze.Game.Quantum.Argument.Plant (Pair Sides build build_congr build_top entries full point sided tops)
end Glaze.Game.At228.Quantum.Argument.Plant
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Plant
open Common hiding Vec box
open Common.Hop Function Classical Tables
open scoped ENNReal
variable {Γ : Setting} (f : Pair → Dig)

/-- The trees beside the way to leaf `p`, by height, each with the side of the way. -/
def sides : ℕ → (ℕ → Dig) → ℕ → Code₃ Γ Sides
  | 0, _, _ => pure fun _ => (true, .leaf 0)
  | d + 1, x, p => let grow := HashTree.grow (fun l r => ora₃ (.tree l r)) d
    if p < 2 ^ d then do let t ← grow fun i => x (2 ^ d + i); (update · d (true, t)) <$> sides d x p
    else do let t ← grow x; (update · d (false, t)) <$> sides d (fun i => x (2 ^ d + i)) (p - 2 ^ d)
variable {f} {b b' : Sides} {c c' x x' : ℕ → Dig} {d p : ℕ}

variable (Φ : (z : Ora₃ Γ) → z.Ans)
/-- The table of the tree. -/
def nodes (y : Pair) : Dig := Φ (.tree y.1 y.2)
theorem fixed_grow (d x) : fixed Φ (HashTree.grow (fun l r => ora₃ (.tree l r)) d x) = .pure (full (nodes Φ) d x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp only [HashTree.grow, Hop.fixed_bind, ih, PMF.pure_bind]; exact PMF.pure_bind ..
theorem fixed_sides (d x p) : fixed Φ (sides d x p) = .pure (sided (nodes Φ) d x p) := by
  induction d generalizing x p with
  | zero => rfl
  | succ d ih =>
    simp only [sides, sided]
    split_ifs <;> simp only [Hop.fixed_bind, Hop.fixed_map, ih, fixed_grow, PMF.pure_bind, PMF.pure_map]
/-- The tree with drawn nodes and its list. -/
def planting (d : ℕ) (x : ℕ → Dig) (p : ℕ) (c : ℕ → Dig) : HashTree Dig × List (ℕ × Pair × Dig) :=
  (build (sided (nodes Φ) d x p) (update c 0 (x p)) d, entries (sided (nodes Φ) d x p) (update c 0 (x p)) d)
theorem plant_step (l : d < 17) (ih : ∀ x p ψ, p < 2 ^ d → mean (Common.unif Dig) (fun top => mean (fixed Φ (plant d x p top)) ψ) =
      mean drawn fun c => ψ (planting Φ d x p c)) (lp : p < 2 ^ (d + 1)) (ψ : Dig → _ → ℝ≥0∞) :
    mean (Common.unif Dig) (fun top => mean (fixed Φ (plant (d + 1) x p top)) (ψ top)) =
      mean drawn fun c => ψ (c (d + 1)) (planting Φ (d + 1) x p c) := by
  rw [drawn_update (h := d + 1) (by omega), child, if_neg d.succ_ne_zero]
  refine congrArg _ (funext fun top => ?_)
  have low (c : ℕ → Dig) (a) (r : Sides) (y) := build_congr (d := d) (b := update r d y) (b' := r)
    (c := update (update c (d + 1) top) 0 a) (c' := update c 0 a) (fun h l => update_of_ne l.ne ..) fun h l => by
      simp [update_apply, show h ≠ d + 1 by omega]
  have mid (c : ℕ → Dig) (a) : update (update c (d + 1) top) 0 a d = update c 0 a d := by simp [update_apply]
  simp only [plant, Hop.fixed_bind, KeyOnly.fixed_sample, mean_bind, planting, sided]
  split_ifs with a
  · simp only [Hop.fixed_bind, mean_bind, fixed_grow, mean_pure, KeyOnly.fixed_pure]
    rw [ih x p _ a]
    simp [build, entries, low, mid, planting, build_top, tops, point]
  · simp only [Hop.fixed_bind, mean_bind, fixed_grow, mean_pure, KeyOnly.fixed_pure]
    rw [ih _ (p - 2 ^ d) _ (by omega)]
    simp [build, entries, low, mid, planting, build_top, tops, point, show 2 ^ d + (p - 2 ^ d) = p by omega]
theorem plant_law (l : d ≤ 17) (x p ψ) (lp : p < 2 ^ d) : mean (Common.unif Dig) (fun top => mean (fixed Φ (plant d x p top)) ψ) =
    mean drawn fun c => ψ (planting Φ d x p c) := by
  induction d generalizing x p ψ with
  | zero => simp [plant, KeyOnly.fixed_pure, planting, build, entries, show p = 0 by omega]
  | succ d ih => exact plant_step Φ l (ih (by omega)) lp fun _ => ψ

end Glaze.Game.At228.Quantum.Argument.Plant
