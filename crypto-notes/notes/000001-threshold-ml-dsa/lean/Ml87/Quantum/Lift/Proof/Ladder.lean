import Quantum.Lift.Statement.Lift
import Quantum.Statement.Model
import Common.Hops.Game
import Ml87.Common.Dist
import Common.Layer
import Ml87.Common.Hardness
import Quantum.Lift.Statement.Circuits
import Ml87.Common.Ladder.Statement.Convolve
import Ml87.Common.Ladder.Statement.Forgery
import Ml87.Common.Regularity.Statement
import Common.Hops.Gains
import Quantum.Lift.Statement.Gains
import Quantum.Lift.Proof.Serve
import Quantum.Lift.Proof.Blocks
import Quantum.Lift.Proof.Weights
import Quantum.Lift.Proof.Mixture
import Quantum.Proof.IndependentClosed
import Quantum.Proof.RangeTop
import Quantum.Lift.Proof.Growth
import Ml87.Common.Ladder.Proof.Law
import Ml87.Common.Ladder.Proof.Ring
import Ml87.Common.Tools.Mean
import Common.Tools.ChallengeUniform
import Common.Tools.ChallengeCountAll
import Ml87.Common.Tools.StatDist
import Ml87.Common.Hops.Proof.PassMeets
import Quantum.Proof.LooksTop
import Quantum.Hybrid.Proof.Three
import Quantum.Textbook.Proof.Basic
import Ml87.Quantum.Proof.SearchTop
import Ml87.Quantum.Proof.RangeDepthTop
import Common.OracleGames.Proof.RuleTop
import Quantum.Witness.Grover
import Ml87.Common.Ladder.Main
-- A copy of `Quantum.Lift.Proof.Ladder` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # `aside` commutes with a map on the result -/
noncomputable section
namespace Quantum.Lifting
open Classical Common Common.Ladder Finset Function
variable {I J Q G α β σ : Type} {R : Q → Type} {RG : G → Type}

section Stock
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (L : ℕ)
variable {q d h qs : ℕ} {A : Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes)
  (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Sig)} {enc} (c : A.Usual Sum.isLeft enc q d h)
  (hs : Sends Sum.isLeft A.shadow qs)
include c hs
end Stock
theorem aside_map {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (f : α → β) :
    (aside ν p >>= fun a => pure (f a)) = aside ν (p >>= fun a => pure (f a)) := by
  simp only [aside, bind_eq, Law.serve_bind, Law.map_eq, Law.bind_assoc]
  rfl
end Quantum.Lifting
