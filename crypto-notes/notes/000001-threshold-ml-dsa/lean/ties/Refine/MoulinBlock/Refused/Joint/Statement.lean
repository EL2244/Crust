import Refine.MoulinBlock.Statement.Joint
import Block.Refused.Joined.Statement
/-! # The joined game on the code of blocks, for the win that commands to reshare do not void

The claims of Statement/Joint on forgery, for the win of Block/Refused/Joined, in which a forgery counts under each
key that an honest party generated, whatever commands were given. Each definition is the original one with the same name,
with the goal of Model.bearing in place of the goal of the model. The code and the limits of the original claims stay. The
engine's solvers run the same code and judge the run by the larger win.

The engine runs sessions only on the committees of a list that is fixed before the game, each with fewer than T corrupt
parties (Members.Ok). This list is the guard. It is a premise on the deployment, which parties can keep but cannot check
for fitness, and which the specification does not make. Under it the test of the ideal preprocessing on the corrupt set,
which stands at the hand-over after the final check, refuses no task for its corrupt parties (Block.Refused.Blind). No game plays
a move off the list. In the protocol a true move to a committee with T corrupt parties or more hands over the key, and
this win counts the forgery, unless an honest new party ends the move with the key. A holding of the line with T corrupt
parties still excuses each message (Bearing). By reading, the list keeps the line fit, which no claim states.
By reading, the crate keeps no such list. The games run the calls of moulin-unaided that form the messages of a resharing, but not its module
reshare, whose test of a new committee does not read who is fit, so the caller carries this premise.

Only the claims below are restated. The witness Playable is not restated. No witness shows that the new chance is strictly
larger, and no control shows that the list is needed. The comments of the definitions are the original
ones. A name in them means the definition here where there is one, and else the original one. -/
noncomputable section
section
namespace Refine.MoulinBlock.Joint
open Aeneas Aeneas.Std Result Common Common.Threshold _root_.Moulin moulin_mpc moulin_block Classical Function
open Refine.MoulinUnaided (Setup Words)
open Refine.MoulinUnaided.Wire (Wide calls coinOf)
open _root_.Block (τ Caps scheme capped reduction hashed)
open _root_.Block.Joined
open _root_.Block.Joined.Layout (opened)
open _root_.MoulinBlock.Engine (Form Cell Results After Rest Layout)
open MoulinTracked.Signer (Loss bound toLattices toForgery)
variable [g : Grade] (σ : Setup) (T : Tossing) {G : Engine.Setup}
variable {Z : Members} {C : Finset ℕ} {R : ℕ}
variable (Q : Caps)
namespace Refused
/-- The chance of a forgery. -/
def forged (n : ℕ) (A : Attacker Q Z C R) : ℝ := chance σ T Q ((capped _ Q).bearing.unanswered 4) n A
omit g in
/-- **The game on the code has the value of the joined game**, if the set-up is lenient. -/
def SameGame : Prop := Wide → ∀ [Grade] σ T Q Z C R n (A : Attacker Q Z C R), σ.lenient → forged σ T Q n A = Block.Joined.Refused.forgery Q n A
def Bounded (N : ℕ) (l : Loss) : Prop := ∀ σ T Q Z C R n (A : Attacker Q Z C R) α k M, Counted σ Q A N k M → 1 < α → α ≤ 2 ^ 16 →
  k + 510 * M ≤ 2 ^ 256 → let B := reduction Q C (reduce Q n A)
  forged σ T Q n A ≤ Block.Joined.Refused.total Q n A (bound l Q.resharings α (toLattices Q.signer B) + Q.extra k M) ∧
  forged σ T Q n A ≤ Block.Joined.Refused.total Q n A (bound l Q.resharings α (toForgery Q.signer B + hashed k M / 2 ^ 512) + Q.extra k M)
def Figured (N : ℕ) (κ e : ℝ) (r : ℕ) (f : ℝ) (d : ℕ) : Prop := ∀ σ T Q Z C R n (A : Attacker Q Z C R) k M, Counted σ Q A N k M →
  n ≤ 2 ^ r → Q.resharings ≤ 2 ^ 22 → k + M ≤ 2 ^ 180 → let K := Block.Joined.Refused.drawn Q false Z C R; let B := reduction Q C (reduce Q n A)
  let sum (x : ℝ) := K.trapdoorTerms (rules n) (admitted A) + f * (K.hidingTerms (rules n) (admitted A) + κ * x ^ e) + 1 / 2 ^ d
  forged σ T Q n A ≤ sum (toLattices Q.signer B + 1 / 2 ^ 4000) ∧ forged σ T Q n A ≤ sum (toForgery Q.signer B + 1 / 2 ^ 300)
omit g in
/-- **The bounds of the joined game carry over**, at each set as the only set under the key, and in numbers. -/
def Carried : Prop := Wide →
  ((@Bounded ⟨.small⟩ (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Bounded ⟨.small⟩ (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
    @Bounded ⟨.large⟩ (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Bounded ⟨.large⟩ (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩) ∧
  (@Figured ⟨.small⟩ (2 ^ 60) 1.06 0.9991 60 1.0001 69 ∧ @Figured ⟨.small⟩ (2 ^ 64) 1.24 0.9982 64 1.0012 66) ∧
    @Figured ⟨.large⟩ (2 ^ 60) 1.09 0.999 60 1.0001 69 ∧ @Figured ⟨.large⟩ (2 ^ 64) 1.37 0.9976 64 1.0012 66
end Refused
end Refine.MoulinBlock.Joint
end

namespace Refine.MoulinBlock.Joint.Refused
open _root_.Block.Joined in
/-- In a lenient set-up the chance on the code is at least that of the game as it stands. -/
def Larger : Prop := Refine.MoulinUnaided.Wire.Wide → ∀ [Grade] σ T Q Z C R n (A : Attacker Q Z C R), σ.lenient →
  Joint.forged σ T Q n A ≤ forged σ T Q n A
end Refine.MoulinBlock.Joint.Refused
