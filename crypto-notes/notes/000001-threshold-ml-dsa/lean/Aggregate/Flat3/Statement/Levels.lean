import Aggregate.Flat3.Statement.Opening
import Aggregate.Flat3.Statement.Words
open Aggregate.Iop.Fields

/-! # Flat Moraine at category 3: the opening of a system -/

noncomputable section
namespace Aggregate.Flat3
open Finset Aggregate.Circuit.Rounds Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fields (K E4)

/-- The code of each tree, from the one with code `c` on. -/
def codes : Code → List Level → List Code
  | c, [] => [c]
  | c, lv :: rest => c :: codes (lv.code c.n) rest
/-- The round that commits each level, if the first is committed in round `r`. -/
def starts : ℕ → List Level → List ℕ
  | _, [] => []
  | r, lv :: rest => r :: starts (r + 2 + lv.fold) rest
/-- The grinding value of each run of draws in the boundaries. -/
def boundaryGrinds : List ℕ → List Level → ℕ → List ℕ
  | gs, [], n => gs.headD 0 :: List.replicate n 0
  | gs, lv :: rest, n => 0 :: gs.headD 0 :: List.replicate lv.fold 0 ++ boundaryGrinds gs.tail rest (n - lv.fold)

variable (y : Sys)
/-- The code of the table. -/
def Sys.code : Code := ⟨y.group.logMsg, y.group.rate, y.queries, y.group.agree, y.mp⟩
/-- The opening of the claim `c` on the table of `s` signers, its steps, and its grinding values. -/
def opening (s : ℕ) (c : PointClaim E4) : Iop (ℕ → E4) Unit :=
  openingOf cm β y.group y.queries y.mp (range (y.cols s)) y.levels y.pow c
@[inherit_doc opening]
def openSteps : List Step :=
  openingSteps el list4 (WordReading.map (Decode.pi 6 Decode.word) fun _ => ()) y.group y.queries y.mp y.levels
@[inherit_doc opening]
def openGrinds : List ℕ := 0 :: List.replicate y.group.kappa 0 ++ boundaryGrinds y.pow y.levels y.group.logMsg
/-- The trees of the opening, after `r₀` rounds. -/
def plan (s r₀ : ℕ) : Plan where
  trees := y.levels.length + 1
  depth i := (codes y.code y.levels)[i]?.elim 0 fun c => c.n + c.rate
  width i := if i = 0 then y.cols s else y.levels[i - 1]?.elim 0 fun lv => 4 * 2 ^ lv.fold
  queries i := (codes y.code y.levels)[i]?.elim 0 Code.queries
  round i := if i = 0 then 0 else (starts (r₀ + 1 + y.group.kappa) y.levels).getD (i - 1) 0

end Aggregate.Flat3
