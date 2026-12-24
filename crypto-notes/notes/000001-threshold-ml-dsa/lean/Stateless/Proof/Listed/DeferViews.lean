import Stateless.Proof.Listed.Defer
import Stateless.Proof.Listed.Late
/-! # Views as means

Facts about views as means, for the modules that draw a lacking nonce piece afresh: on a uniform sample and dither the
early part `(w₁, ψ')` of a view is uniform whatever the pieces (`mean_hides`, from `Hides`); the early part of a uniform view
is uniform (`mean_early`); and on a uniform sample, with the lacking piece drawn given the rounding, the whole view is
uniform (`mean_uniform`, from `prep.Uniform`). -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

/-- The early part `(w₁, ψ')` of a view. -/
abbrev Early := Vec 6 (ZMod 16) × Vec 6 Fq

/-- On a uniform sample and dither the early part of a view is uniform, whatever the pieces. -/
theorem mean_hides (hh : Hides) (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece)
    (P : Party → AttemptPiece) (mu : Bytes) (f : Early → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun b => mean (unif (Vec 6 (Fin 16))) fun u =>
      f ((viewOn H A s J X P mu b u).1, (viewOn H A s J X P mu b u).2.1)) = mean (unif Early) f := by
  have e := congrArg (fun p => mean p f) (hh H A s J X P mu)
  dsimp only at e
  rw [mean_map, mean_unif_prod] at e
  exact e

/-- The early part of a uniform view is uniform. -/
theorem mean_early (f : Early → ℝ≥0∞) : mean (unif View) (fun v => f (v.1, v.2.1)) = mean (unif Early) f := by
  show mean (unif (Vec 6 (ZMod 16) × Vec 6 Fq × Vec 5 Fq)) _ = _
  simp only [mean_unif_prod, mean_const]

/-- On a uniform sample and dither, with the lacking piece drawn given the rounding, the view is uniform. -/
theorem mean_uniform (hu : prep.Uniform) (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece)
    (P : Party → AttemptPiece) (mu : Bytes) (f : View → ℝ≥0∞) :
    mean (drawGiven J X (gOf X)) (fun x => mean (unif (Vec 6 Fq)) fun b => mean (unif (Vec 6 (Fin 16))) fun u =>
      f (viewOn H A s J (update X J x) P mu b u)) = mean (unif View) f := by
  have e : mean ((unif (Vec 6 Fq)).bind fun b => (drawGiven J X (gOf X)).bind fun x =>
      (unif (Vec 6 (Fin 16))).map fun u => viewOn H A s J (update X J x) P mu b u) f = mean (unif View) f :=
    congrArg (fun p => mean p f) (hu H A s (J, X) (gOf X) P mu)
  simp only [mean_bind, mean_map] at e
  rw [← e, mean_comm]

theorem law_idealLate (X : Party → NoncePiece) :
    law (idealLate X : Gyre.Online.Closed Res) = (unif View).map fun v => (X, ((v, none), none), false) := by
  unfold idealLate
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun v => Gyre.Online.law_pure _)
end Stateless.Listed
