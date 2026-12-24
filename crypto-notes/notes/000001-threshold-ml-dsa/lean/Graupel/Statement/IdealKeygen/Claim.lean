import Graupel.Statement.IdealKeygen.Layers
/-! # Graupel after the ideal key generation: unforgeability (Lemma 0 of proofs/graupel-keygen.md)

The bounds are those of Tamper.Release.Claim, with its limits, over the two problems on the table at width 3.2. A forgery
counts only if the changed table has short errors, and an evaluator that passes no block meets the premise. The choice and
the change count as messages. The reductions to the PRF, the hash and the two problems on the table draw from the sampler
that the adversary names, so these terms have content only where the sampler is code. A message counts as signed at a true
release, read under the opening key, so the bounds cover the count by answered attempts too. Opened has the count at
opened attempts, with the factor 1. With all advantages at zero, ε = 2 ^ (-131) and 2 ^ 64 messages, the bound is 2 ^ (-125.8) at
2 ^ 128 oracle calls, and the quantum bound is 2 ^ (-123.8) at q = d = 2 ^ 64 (computed). -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
open Graupel.Tamper.Release (Opens Test)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
/-- The adversary against one ideal signer, then with a uniform table, and then with fresh blocks. -/
def central := (toSign E T N C).run ((toHeld E T N C).run ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run A))))
def tableless := toCore.run (central F T N C A)
def freshBlocks := toInner.run (tableless F T N C A)
/-- The advantage against the PRF, and the chance of a collision of the hash. -/
def outer : ℝ := advantage (prf F) ((toPrf F T N C).run A ()) + collision F ((toCollision F T N C).run A ())
set_option exponentiation.threshold 600 in
/-- The advantages against ring-LWE under the opening key, circular security, the generator and the lock's module-LWE. -/
def machinery : ℝ := advantage openingLwe (toOpening.run (central F T N C A) ()) +
  advantage circular (toCircular.run (central F T N C A) ()) + advantage generator (toBlocks.run (tableless F T N C A) ()) +
  ∑ m, advantage lockLwe ((Lock.reduction (Proof.Sign.setup caps engine) m).run (toLock.run (freshBlocks F T N C A)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65, with its factor. -/
def core : ℝ := 2 ^ (1.21 : ℝ) * World.rom.nma65 true (toForger.run (freshBlocks F T N C A))
/-- Marks the calls of oracles. -/
abbrev isOracle : Call F T N → Bool := onBelow (onBelow Move.isOracle)
/-- The classical bound, for qH calls of oracles and M messages. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) →
  forge F T N C Opens A ≤ bound (calls qH M) ε (outer F T N C A) (machinery F T N C A) (core F T N C A)
/-- The quantum bound, for q calls in superposition in d layers, h classical calls and M messages. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : Quantum.Attacker (Given E) (Call F T N) (Reply F T N) (Forgery types)) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε →
  Correct E ε → B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  forge F T N C Opens A ≤ quantumBound (d * q + calls (q + h) M) ε (outer F T N C A) (machinery F T N C A) (core F T N C A)
/-- The classical bound for the game with random functions under the keys of honest pairs, with no term on the PRF. It
counts at a true release. -/
def Random : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) →
  (prf F false).chance (fun _ => (toPrf F T N C).run A ()) ≤
    bound (calls qH M) ε (collision F ((toCollision F T N C).run A ())) (machinery F T N C A) (core F T N C A)
/-- The count by answered attempts, where each last message is noted, is the earliest of these counts. -/
def Answered : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N) test,
  forge F T N C (fun _ _ _ _ _ => True) A ≤ forge F T N C test A
end Graupel.IdealKeygen
