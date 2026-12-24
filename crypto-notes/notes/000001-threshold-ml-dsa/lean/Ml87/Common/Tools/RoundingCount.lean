import Ml87.Common.Tools.Rounding
import Ml87.Common.Tools.Mean
import Common.Laws
-- A copy of `Common.Tools.RoundingCount` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Masses of images, and symmetric distributions under rotations -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {n : ℕ}

/-! ## Images with a unique preimage -/
/-- The mass of an image with one preimage. -/
theorem map_apply_of_unique {α β : Type} (p : PMF α) (f : α → β) {a : α} {b : β} (h : f a = b) (u : ∀ x, f x = b → x = a) :
    p.map f b = p a := by
  rw [PMF.map_apply, tsum_eq_single a fun x hx => if_neg fun e => hx (u x e.symm), if_pos h.symm]
/-! ## Rotations -/
open Negacyclic in
/-- Independent draws from a symmetric distribution keep their distribution under a rotation. -/
theorem each_rot_of_symm {p : PMF ℤ} (hp : ∀ x, p (-x) = p x) (g : ZMod 512) :
    (each (n * 256) fun _ => p).map (rot g) = each (n * 256) fun _ => p := by
  ext y
  rw [map_apply_of_unique _ _ (rot_rot_neg g y) fun x e => by rw [← e, rot_neg_rot]]
  simp only [each_apply, rot_apply]
  exact Fintype.prod_equiv (shiftE (-g) n) _ _ fun i => by split_ifs <;> simp [hp]
theorem gauss_neg_zero (s : ℝ) (x : ℤ) : gauss s 0 (-x) = gauss s 0 x := by
  unfold gauss
  dsimp only
  split_ifs with h
  · simp only [PMF.normalize_apply, Int.cast_neg, sub_zero, neg_sq]
  · show PMF.pure _ _ = PMF.pure _ _
    by_cases hx : x = 0 <;> simp [hx]
theorem each_rot (g : ZMod 512) (s : ℝ) :
    (each (n * 256) fun _ => gauss s).map (rot g) = each (n * 256) fun _ => gauss s := each_rot_of_symm (gauss_neg_zero s) g
theorem gauss₂_rot (s1 s2 : ℝ) (g : ZMod 512) : (gauss₂ s1 s2).map (fun x => (rot g x.1, rot g x.2)) = gauss₂ s1 s2 := by
  show PMF.map _ ((each (7 * 256) fun _ => gauss s1).bind fun a => (each (8 * 256) fun _ => gauss s2).bind
      fun b => PMF.pure (a, b)) =
    ((each (7 * 256) fun _ => gauss s1).bind fun a => (each (8 * 256) fun _ => gauss s2).bind fun b => PMF.pure (a, b))
  calc _ = ((each (7 * 256) fun _ => gauss s1).map (rot g)).bind fun a =>
        ((each (8 * 256) fun _ => gauss s2).map (rot g)).bind fun b => PMF.pure (a, b) := by
          simp only [PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
    _ = _ := by rw [each_rot, each_rot]
end Common
