import Graupel.Statement.Release.Claim
import Graupel.Turns.Crew.Statement.Claim
import Graupel.Turns.Crew.Statement.Pass.Game
/-! # Graupel by turns: unforgeability counted at a pass

A message counts as signed only once each honest party of one signer set has approved it on one batch and one attempt on
it has passed: all honest members of the crew have sent their last messages on the same view, openers and values and on
the same inputs of the pads, with the true value (v' = v) and an accepting bit (b = 1). Pass/OnRequest takes the step to the response on request, and
Pass/Dealers the step to v and b read in the clear, at one more ε.

The claims reduce the scheme by turns to Graupel at threshold f + 1, counted at a true release, so they carry all terms,
premises and limits of Graupel/Statement/Release/Claim. The wrapper, the caps and the form of the bound are those of
Crew/Statement/Claim, whose claim FromGraupel counts the wrapper's calls. The two reductions to the PRF keep the game's
record. As there, the PRF enters four times, collisions of the hash twice, and the term on openers is doubled.

Take 2 ^ 128 oracle calls, up to 2 ^ 100 messages, ε = 2 ^ (-130.9) and all advantages at zero. The bound is then under
2 ^ (-125.55) on ciphertexts and under 2 ^ (-125.5) in the clear.
With the dealer that expands the key from 128 seeds or fewer and 2 ^ 128 further calls on seeds, both are under 2 ^ (-125.2). Four terms of 2 ^ (-128) on the
PRF raise this to 2 ^ (-124.5), and key-only forgery leads: at these calls a search among
challenges has 2 ^ (-98.3), which adds 2 ^ (-96.3). At 2 ^ 100 calls and 2 ^ 64 messages the bound is at its floor, near 2 ^ (-130.8) on
ciphertexts and 2 ^ (-129.8) in the clear. All figures are computed, at the proved rate 3 / 4 of the key test.

An attempt that passed need not give a signature. The tests on the norm of z and on the hints come later and may fail. No
party checks the sum of the bodies, so a coordinator alone can make an attempt pass on a challenge that gives no valid
signature (read from the protocol). The message counts as signed in each case. An evaluator that passes no block meets the
premise, so no rate of signing follows.

Not covered: a count at the release of a share of z on request, quantum calls, the smaller bound with no approvers,
tampered dealers, parties that forget a batch's identifier (the proofs use this memory), the
strong and one-more forms, key generation and resharing. -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-- The reduction to the PRF under the pairs' keys. It holds the shares of all parties, keeps the game's record and
returns the game's verdict. The goal barred fills an argument that the form with the record does not read. -/
def toPairPrf : Layer (Given E) (Moves F Z) (Forgery types) Unit PairCall.Ans Bool :=
  Release.recorded (Crew.toPairPrf F Z C (barred F Z)) [] (fun x s r l => entries F Z s.1.state x r.1 ++ l)
    fun f s l => (fun b => decide b) <$> (goal F Z l f s.1).via fun z => call (Sum.inr z)
/-- The reduction to the PRF for approvals, changed in the same way. -/
def toApprovalPrf : Layer (Given E) (Moves F Z) (Forgery types) Unit (fun _ : Approval => Key) Bool :=
  Release.recorded (Crew.toApprovalPrf F Z C (barred F Z)) [] (fun x s r l => entries F Z s.1.state x r.1 ++ l)
    fun f s l => (fun b => decide b) <$> (goal F Z l f s.1).via fun z => call (Sum.inr (Sum.inl z))
/-- The two advantages against the PRF. -/
def advPrfs (A : Adversary F Z (Forgery types)) : ℝ :=
  advantage (pairPrf F) ((toPairPrf F Z C).run A ()) + advantage (approvalPrf F) ((toApprovalPrf F Z C).run A ())

/-- Each forger gives a forger of Graupel at a true release, by the wrapper of the earlier counts. -/
def FromGraupel : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party)
  (A : Adversary F Z (Forgery types)) (qH M : ℕ), Bounded F Z A qH M → let B := wrapped F Z C A
  forge F Z C A ≤ advPrfs F Z C A + advCollision F Z C A + search qH M +
    Release.advPrf F.toPrimitives (Z.f + 1) Z.N C B + Release.forge F.toPrimitives (Z.f + 1) Z.N C B
/-- The bound for A, with Graupel's terms read at the wrapped adversary. -/
def limit (ε : ℝ) (A : Adversary F Z (Forgery types)) (qH M : ℕ) : ℝ :=
  let B := wrapped F Z C A; let G := F.toPrimitives; let t := Z.f + 1
  bound (calls (qH + 2 ^ 15 * (M + 1)) M) ε
    (advPrfs F Z C A + advCollision F Z C A + search qH M + 2 * Release.advPrf G t Z.N C B + Graupel.advCollision G t Z.N C B)
    (Release.machinery G t Z.N C B) (2 ^ (1.21 : ℝ) * Release.advForgery G t Z.N C B)
/-- Unforgeability at a pass. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ)
  (A : Adversary F Z (Forgery types)) (qH M : ℕ), Z.f + 1 ≤ Z.T → Z.T ≤ Z.N → Z.N ≤ 128 → #C ≤ Z.f → 0 ≤ ε → E.Correct ε →
  Bounded F Z A qH M → forge F Z C A ≤ limit F Z C ε A qH M
end Graupel.Turns.Crew.Pass
