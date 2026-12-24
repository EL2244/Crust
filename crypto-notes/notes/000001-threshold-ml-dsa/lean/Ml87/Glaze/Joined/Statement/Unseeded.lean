import Ml87.Glaze.Joined.Statement.Programmed
-- A copy of a part of `Glaze.Joined.Statement.Unseeded` at the constants of ML-DSA-87.
/-! # The joined form with a dealer that draws directly

The games of `Statement/Secure` and `Statement/Programmed` below the layer of seeds: the protocol with its argument, files and names, under the stricter win of `Statement/Refused`. The dealer draws
pieces, noises, pair keys and the matrix from their distributions and deals until its check passes, so no call makes a solver draw a deal and no term pays for a missing deal. -/
noncomputable section
namespace Glaze.Game.Joined.Unseeded
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest
variable {Γ : Setting} {S : Session Γ} (n : Numbers) (C : Finset (Party Γ.ρ))

/-- The chance of a forgery, where a command to move the key counts for nothing. -/
def strict {P : Below Γ} (A : Adversary (scheme₇ P) (Forgery (types Γ))) : ℝ :=
  let M := model₇ P n.Qa n.Qs; M.adv (.random (laws₇ P)) C (M.unapproved 0).voided A
/-- The adversary over the board, behind the swap. -/
def lowered (A : Adversary (scheme₇ (argued Γ S)) (Forgery (types Γ))) : Adversary (scheme₂ Γ realTest S) (Forgery (types Γ)) :=
  extracting C n.Qa n.Qs (unnamed C n.Qa n.Qs ((scheme₇ (argued Γ S)).swap.run A))
/-- The same for the draws `D`, beside exact draws. -/
def loweredFrom {D : Draws Γ.R} (A : Adversary (scheme₇ (D.argued S)) (Forgery (types Γ))) : Adversary (scheme₂ Γ realTest S) (Forgery (types Γ)) :=
  extracting C n.Qa n.Qs (D.recast (unnamed C n.Qa n.Qs ((scheme₇ (D.argued S)).swap.run A)))
/-- The bound in print with the term for collisions, where `x` is the sum of the lattice advantages. -/
def wide (x : ℝ) : ℝ := n.inPrint x + 3.1 * (n.total : ℝ) ^ 2 / 2 ^ 384

end Glaze.Game.Joined.Unseeded
