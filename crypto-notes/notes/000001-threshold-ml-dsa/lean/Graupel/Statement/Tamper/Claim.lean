import Graupel.Statement.Quantum
import Graupel.Statement.Tamper.Layers
/-! # Graupel after a tampered key generation: the claims of unforgeability

The bounds are those of the claims on signing. The premise on the evaluator is wider: it covers each changed table whose
errors are short. A message counts as signed once it is opened (first online round). The call that names the change
counts as a message. The model, the caps and the floor ε + 2 ^ (-136.6) are those of Claim. At ε = 2 ^ (-130.91), the
figure for the circuit with alike builds, the floor is near 2 ^ (-130.88) (computed). An evaluator that passes no block
meets the premise. The rejection step covers each Γ within 109,000 of its centre, so the bound 11,900 is not tight there.

Tamper.Release.Claim counts at a true release, Tamper.Corollaries puts standard problems in place of two terms, and
Tamper.Strong.Claim has the strong form by points. Not covered: the other strong forms, the one-more form, resharing, and
the hints on errors that a real key generation leaks. -/
noncomputable section
namespace Graupel.Tamper
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

/-! ## The reductions
Each is a chain of layers around the adversary, which it runs once. -/
/-- The adversary against the game in which one ideal party answers for all honest parties. -/
def central := (toSign E T N C).run ((toHeld E T N C).run ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run A))))
/-- The same, once the table is uniform. -/
def tableless := toCore.run (central F T N C A)
/-- The same, once the blocks are fresh as well. -/
def freshBlocks := toInner.run (tableless F T N C A)
/-- The advantage against the PRF, and the chance of a collision of the hash. -/
def outer (moment : Moment) : ℝ :=
  advantage (prf F) ((toPrf F T N C moment).run A ()) + collision F ((toCollision F T N C).run A ())
/-- The advantages against ring-LWE under the opening key, circular security, the generator and the lock's module-LWE. -/
def machinery : ℝ := advantage openingLwe (toOpening.run (central F T N C A) ()) +
  advantage circular (toCircular.run (central F T N C A) ()) + advantage generator (toBlocks.run (tableless F T N C A) ()) +
  ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run (toLock.run (freshBlocks F T N C A)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65. -/
def core : ℝ := World.rom.nma65 true (toForger.run (freshBlocks F T N C A))

/-! ## The claims -/
/-- Marks the calls of oracles. -/
abbrev isOracle : Move (scheme F T N) ⊕ Change → Bool := onBelow Move.isOracle
/-- A makes at most qH oracle calls and sends at most M messages. -/
def Bounded (qH M : ℕ) : Prop := ∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M
/-- Unforgeability against a classical adversary that changes the dealt values. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Bounded F T N A qH M →
  forge F T N C .opened A ≤ bound (calls qH M) ε (outer F T N C A .opened) (machinery F T N C A) (core F T N C A)
/-- A quantum program in the game's interface. -/
abbrev QuantumAdversary := Quantum.Attacker (Given E) (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) (Forgery types)
/-- The same against an adversary that makes q calls in superposition in d layers and h classical oracle calls, before and
after the change. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  forge F T N C .opened A ≤
    quantumBound (d * q + calls (q + h) M) ε (outer F T N C A .opened) (machinery F T N C A) (core F T N C A)
end Graupel.Tamper
