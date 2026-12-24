import Rime.Estimates.Statement.Grid
import Rime.Proof.EndProblems
/-! # Suites 7 and 11: the problem that hides the piece

For Gaussian pieces with estimates (suite 7) the problem is grid MLWE, reached by the map of Statement.Grid at a
factor. For stock pieces (suite 11) there are no estimates, the problem is ML-DSA-65's own MLWE, the map passes the
instance on, and the factor is 1. -/
noncomputable section
namespace Rime.Estimates.Piece
open Common
variable (d : PieceDist) (l : List (ℕ × ℕ))
/-- The bare estimates with the hidden piece, for either law of a piece. -/
def hinted : PMF (List Pair × Pair) := do
  let s ← d.exact; let z ← each l.length fun k => gauss₂ √l[k].1 √l[k].2
  pure (.ofFn fun k => z k + scaled s, s)
/-- The advantage in the problem that hides the piece: grid MLWE for a Gaussian piece, and ML-DSA-65's own MLWE for a
stock piece, where the residue is 0. -/
def problem (D : Grid.Instance → Closed Bool) : ℝ := match d with
  | .gauss v₁ v₂ => Grid.gm (Grid.widths v₁ v₂ l) D
  | .uniform => mlweAt stockKey fun x => D (x.1, 0, x.2)
/-- The map from an instance to the estimates and the image. For a stock piece it passes the vector on. -/
def toHints (x : Grid.Instance) : PMF (List Pair × Vec 6 Fq) := match d with
  | .gauss v₁ v₂ => Grid.toHints v₁ v₂ l x
  | .uniform => pure ([], x.2.2)
/-- The law of the estimates on a uniform instance. A stock piece has none. -/
def blind : PMF (List Pair) := match d with
  | .gauss v₁ v₂ => Grid.blind v₁ v₂ l
  | .uniform => pure []
/-- The factor of the map. It is 1 for a stock piece. -/
def factor : ℝ := match d with
  | .gauss v₁ v₂ => Grid.factor v₁ v₂ l
  | .uniform => 1
/-- The premise of the step. A stock piece has no estimates. -/
def Sound : Prop := match d with
  | .gauss v₁ v₂ => Grid.Sound v₁ v₂ l
  | .uniform => l = []
/-- The step to the problem, for a program that reads A, the estimates and the image. -/
def Reduces (F : ℝ) : Prop := ∀ D : Mat × List Pair × Vec 6 Fq → Closed Bool,
  odds (do let A ← sample (unif Mat); let h ← sample (hinted d l); D (A, h.1, image A h.2)) ≤
    F * (problem d l (fun x => do D (x.1, ← sample (toHints d l x))) +
      odds (do let A ← sample (unif Mat); let y ← sample (blind d l); D (A, y, ← sample (unif _))))
/-- The step holds at each law and family that are sound. -/
def Lemmas : Prop := ∀ d l, Sound d l → 0 ≤ factor d l ∧ Reduces d l (factor d l)
end Rime.Estimates.Piece
