import Graupel.Turns.Whole.Statement.Claim
import Graupel.Turns.Whole.Statement.Opening.Solvers
/-! # Graupel with tokens: the count at the opening, for keys that allow no approvers

If no approver is allowed, a message may count as signed once each honest member of one crew has opened its commitments on
one view, which holds the signer set and the message. At this count the bound has no factor on key-only forgery, as in
Graupel's count at its first online round. The count is no earlier than that of approvals, so the bound also covers that
count. It does not cover the count at the locks. -/
noncomputable section
namespace Graupel.Turns.Whole.Opening
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two.Whole.Wide Graupel.Reductions
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

section
variable (w : Log (scheme F Z)) (rid view : Digest) (A S : Finset Party) (msg : Bytes)
/-- Member c sent its openers on the batch rid with the crew A, for the signers S and the message msg, under the view. -/
def Opened (c : Party) : Prop := ∃ run cmd I masked gates, asked cmd = some (S, msg, rid, I) ∧
  .step c run (.inl cmd) (Output.openers view A masked gates) [] ∈ w.events
/-- Some member opened, and so did each honest member of the crew. -/
def AllOpened : Prop := (∃ c, Opened F Z w rid view A S msg c) ∧ ∀ c ∈ A, ¬ w.Corrupt c → Opened F Z w rid view A S msg c
end
/-- A valid signature on a message for which no request was approved by its honest signers and opened by its crew. -/
def goal : Goal (scheme F Z) (Forgery types) := (model F Z).forged 4 fun w f => ∀ rid view A,
  (model F Z).New w (fun c r => Approved F Z w rid c r ∧ AllOpened F Z w rid view A r.signers r.msg) false 4 f

variable (A : Adversary F Z (Forgery types))
/-- The adversary against the signer with tokens. -/
def central := Two.Up.Tokens.Held.caller (rosters E Z C) caps 0 ((Tokens.toHanded (rosters E Z C) (links F Z C) caps _).run
  ((Tokens.control (rosters E Z C) (links F Z C) caps _).run ((toWide F Z C).run A)))
/-- The same against Graupel's ideal signer, with the output raised if the flag is up. -/
def carried (raised : Sign.Output) :=
  (Sign.Tokens.toTokens engine raised).run ((Sign.Tokens.ownMasks engine).run (central F Z C A))
/-- The same, once the table is uniform. -/
def tableless (raised : Sign.Output) := (toCore engine.toEngine).run (carried F Z C A raised)
/-- The same, once the blocks are fresh. -/
def freshBlocks (raised : Sign.Output) := toInner.run (tableless F Z C A raised)
/-- The terms on the lattice problems of the evaluation and the lock, and the price of guesses at tokens. -/
def machinery : ℝ :=
  advantage openingLwe (Sign.Tokens.Listed.toOpening.run (carried F Z C A Sign.Tokens.flag) ()) +
  advantage circular (Sign.Tokens.Listed.toCircular.run (carried F Z C A Sign.Tokens.flag) ()) +
  advantage generator ((Sign.Tokens.Listed.toBlocks caps engine).run (tableless F Z C A Sign.Tokens.flag) ()) +
  ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Tokens.Listed.toLock caps engine).run (freshBlocks F Z C A Sign.Tokens.flag)) ()) + 2 ^ (-131.9 : ℝ)
/-- Key-only forgery against the stock verifier of ML-DSA-65, by Graupel's forger. -/
def advForgery : ℝ := World.rom.nma65 true ((toForger caps engine).run (freshBlocks F Z C A none))
/-- The terms on the PRF under the pairs' keys and on the hash. -/
def outer : ℝ := advPairPrf F Z C (goal F Z) A + advCollision F Z C A

/-- Unforgeability at the opening, against classical and quantum adversaries. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ),
  Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Z.approvers = false →
  (∀ (A : Adversary F Z (Forgery types)) qH M, Bounded F Z A qH M → chance F Z (goal F Z) C A ≤
    tokensBound (calls qH M) ε (outer F Z C A) (machinery F Z C A) (advForgery F Z C A)) ∧
  ∀ (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) q d h M,
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    let A : Adversary F Z (Forgery types) := B.shadow
    chance F Z (goal F Z) C A ≤ quantumTokensBound (d * q + calls (q + h) M) ε
      (outer F Z C A) (machinery F Z C A) (advForgery F Z C A)
/-- A forgery at the count of approvals is one at the opening. -/
def Later : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types)),
  chance F Z (Whole.goal F Z .approved) C A ≤ chance F Z (goal F Z) C A
end Graupel.Turns.Whole.Opening
