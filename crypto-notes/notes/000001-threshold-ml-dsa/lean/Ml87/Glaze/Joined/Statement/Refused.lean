import Ml87.Glaze.Joined.Statement.Secure
import Common.Threshold.Refused.Statement.Deaf
-- A copy of `Glaze.Joined.Statement.Refused` at the constants of ML-DSA-87.
/-! # The joined form: Theorem A when commands to move the key count for nothing

The joined form has no resharing, and each party refuses a command to move the key. The common game logs such a command, and one command to one honest party, with nobody corrupt, makes the key count as lost.
Here the win is read on the log in which each such command names a void committee (`Common/Threshold/Refused/Statement/Deaf`). The bounds are those of `Statement/Dealt` and `Statement/Secure`, for the adversary
behind the swap, which writes the void committee into these commands, passes all moves on, keeps no state and keeps the counts. Nothing is left of the loss: by `SwapPlain` the key is protected exactly if at
most `T - 1` parties are corrupt. Such a command still uses its run and counts as a move. The limits of the two files hold. -/
noncomputable section
namespace Glaze.Game.Joined.Refused
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine
variable {Γ : Setting} {S : Session Γ} {oneKey : Bool} {d : ℕ} (n : Numbers) (C : Finset (Party Γ.ρ))

/-- The laws of all oracles, the model of the game, and the adversary behind the swap. -/
def laws (Γ : Setting) (S : Session Γ) : (z : Hash₇ (argued Γ S) ⊕ Ora₄ Γ.ρ) → PMF (Two (Hashes₇ (argued Γ S)) Ora₄.Ans z) | .inl z => laws₇ _ z | .inr z => z.law
def model : Model (protocol Γ S oneKey d) := sameModel (model₇ (argued Γ S) n.Qa n.Qs)
def swapped (A : Adversary (protocol Γ S oneKey d) (Forgery (types Γ))) : Adversary (protocol Γ S oneKey d) (Forgery (types Γ)) := (protocol Γ S oneKey d).swap.run A
/-- **The chance of a forgery under the stricter win.** -/
def strict (A : Adversary (protocol Γ S oneKey d) (Forgery (types Γ))) : ℝ := (model n).adv (.random (laws Γ S)) C ((model n).unapproved 0).voided A

/-- **The condition holds over each session**, and no committee bears `T` corrupt parties. The stricter chance is the chance of the adversary behind the swap, with the same counts. -/
def Swaps : Prop := ∀ (Γ : Setting) (S : Session Γ) oneKey d (n : Numbers) C, let M : Model (protocol Γ S oneKey d) := model n
  M.Deaf ∧ (∀ c B, M.tolerates c B → B.card < c.T) ∧ ∀ A : Adversary (protocol Γ S oneKey d) _, strict n C A = forgery n C (swapped A) ∧ (Moves n A → Moves n (swapped A))
/-- `ForLists` of `Statement/Dealt`, under the stricter win. -/
def OverLists (cap : ℕ) (claim : ∀ (_ : Numbers) (_d _N : ℕ) (_win _x : ℝ), Prop) : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more,
  let Γ := L.written cut more
  ∀ oneKey d (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (protocol Γ (early Γ) oneKey d) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ cap →
  claim n d ρ.N (strict n C A) (hardness U (solverOver n C U j (swapped A)))
/-- **Over the ideal session**, for the setting of a list and in numbers. -/
def Closed : Prop := OverLists (2 ^ 180) fun n d N win x => win ≤ seedLoss n d N + n.inPrint x
def InNumbers : Prop := OverLists (2 ^ 128) fun n d _ win x => d ≤ 2 ^ 100 →
  win ≤ 1 / 2 ^ 64 + n.R / 2 ^ 127 + (1 - 1 / n.R) ^ d + 2 ^ (0.528 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199)
/-- `ForLists` of `Statement/Secure`, under the stricter win. -/
def OnLists (cap : ℕ) (claim : ∀ (_ : Numbers) (_d _N _r : ℕ) (_win _other _x : ℝ), Prop) : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more,
  let Γ := L.written cut more
  ∀ oneKey d r (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (protocol Γ (engine Γ C r) oneKey d) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ cap →
  let n' := n.unnamed.extracted; let B := lowered n C (swapped A)
  claim n d ρ.N r (strict n C A) (otherTerms n' B) (hardness U (solver n'.delayed C U j (reduce B)))
/-- **On the engine**, for the setting of a list and in numbers. -/
def EngineClosed : Prop := OnLists (2 ^ 180) fun n d N r win other x =>
  win ≤ seedLoss n d N + other + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * n.inPrint x
def EngineInNumbers : Prop := OnLists (2 ^ 128) fun n d _ r win other x => d ≤ 2 ^ 100 → r ≤ 2 ^ 64 →
  win ≤ 1 / 2 ^ 64 + n.R / 2 ^ 127 + (1 - 1 / n.R) ^ d + other + 2 ^ (0.529 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199)

end Glaze.Game.Joined.Refused
