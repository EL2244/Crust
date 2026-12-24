import NistP.Small.Across.PiecesFields
import NistP.Small.Across.Fitting
/-! # Keys, peers and init over the calls that fit a piece -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open Isa NistP.Edge Prep
variable {env : Isa.Core.Env} {C : Curve} {D R} {X : Format C.p} {p As at' stack call free st pace P control place Y} {R' : C.S}
  (M : Assembly env p As at' stack call C D R X free) (W : Writers env p As call C D R' X free st pace) (s : allSmall D)
include M W s

theorem Readies.whole_on {i} (h : ∀ u, ForeignOn (Built D free [i]) env p at' stack As "fastp_code" [u] control place Y) (hi : i ∈ [0, 3]) (k : Readies C X D free pace P i) : PreparesFrom Y C X D P i := by
  simp only [allSmall, Bool.and_eq_true] at s
  exact k.crossed_on M W hi (by simp at hi; rcases hi with rfl | rfl <;> simp [s]) h
theorem Starts.whole_on {head known} (h : ∀ u, ForeignOn (Built D free [0, 1]) env p at' stack As "fastp_code" [u] control place Y) (k : Starts C X D free pace P head known) : MakesFrom Y C X D P head known := by
  simp only [allSmall, Bool.and_eq_true] at s
  exact k.crossed_on M W s.1.2 s.2 h

end NistP.Small.Across
