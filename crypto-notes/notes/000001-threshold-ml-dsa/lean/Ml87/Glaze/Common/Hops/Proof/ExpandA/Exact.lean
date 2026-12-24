import Ml87.Glaze.Common.Hops.Proof.PassMeets
import Common.Hops.Game
import Ml87.Common.MLDSA
import Common.OracleGames.Proof.RelayComp
import Common.Hops.Statement.Reduction
import Common.OracleGames.Proof.Chains
import Ml87.Glaze.Common.Hops.Proof.Eval
import Ml87.Glaze.Common.Tools.Prog
import Ml87.Glaze.Common.Tools.RingSlots
import Ml87.Glaze.Common.Tools.Mean
import Common.OracleGames.Proof.Move
-- A copy of `Common.Hops.Proof.ExpandA.Exact`, cut to what is used here, with no constant changed.
/-! # Lazy sampling of a program beside a second oracle -/
noncomputable section
namespace Common.ExpandA.Swap
open Classical Function Hop
variable {I Q α Z Z' S β σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {VS : S → Type}
theorem lazy_aside (u : (z : S) → PMF (VS z)) (ν : (z : Z) → PMF (V z)) (p : Prog (S ⊕ Z) (Two VS V) β) :
    lazy u (aside ν p) (fun _ => none) = lazy (laws u ν) p fun _ => none := by
  refine (moved _ _ _ _ _ u ν p _ _).trans ?_
  congr 1 <;> funext c <;> cases c <;> rfl
end Common.ExpandA.Swap
