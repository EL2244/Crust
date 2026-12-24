import MoulinUnaided.Carries.Statement.Solvers
import MoulinUnaided.Refused.Joined.Statement
/-! # The lattice engine with products by carries

In the engine of `MoulinUnaided.Statement.Engine` a party sends its whole term of each product under a mask. With carries
(`proofs/engine-carries.md`, section 1) it keeps the term as its share. It sends the top digit in base `T` of each coefficient
and its share of each opened slot, and one party takes the carry off. `Statement/Party` has these steps, and
`Statement/Solvers` has the simulator and the solvers. A name that ends in `C` stands for the definition without this
letter, read on the new steps.

* `ClaimC` and `ClaimDrawnC` are Lemma 2 of that file, in the form in which Lean has the engine's theorem. The functionality,
  the five LWE problems, the soundness term and the factor are those of this theorem. Section 9 of `proofs/moulin-unaided-engine.md`
  lists how this form differs from Theorem C, and `MoulinUnaided.Engine.Numbers` gives its figures.
* The claims on `Joined` are a part of Lemma 1 (a) of `proofs/engine-carries-forms.md`: four online rounds, one key, static
  corruption and a classical adversary, in the games of `MoulinUnaided.Statement.Joined` and `MoulinUnaided.Refused.Joined.Statement`
  with their ideal parts and limits. `MoulinUnaided.Joined.Small` gives the figures.
* The other files of `Statement` repeat claims of `MoulinUnaided` on the new steps, with no other change: shared escrow matrices
  (`Engine`, `EngineSharedDrawn`), the engine on real messages (`EngineOuter`, `EngineWhole`), all rounds on real messages
  with an active network (`Active`), quantum forgers and many keys over the ideal board (`JoinedQuantum`, `JoinedMany`), and
  the win that commands to reshare do not void (`RefusedJoined`, `RefusedActive`, `RefusedSolvers`, `Larger`). `Main` lists
  them. Not repeated are the claims on real messages after the final check alone (`JoinedWire`, `JoinedKeys`) and in
  all rounds under one key for both parties of a pair (`JoinedReal`, `JoinedWhole`, `OneKey`, `MadeKeys`), those on keys in
  use, written or drawn first and at a stock of attempts, the steps `many_to_scheme` and `padded_compiles`, and the witnesses
  `whole_forges`, `whole_made`, `EngineWire.Witness.relayed` and `begins`. No witness plays the game of
  `padded_realizes` or that of shared matrices, and Born's rule is stated for one key, as in the files with no carries. No claim gives
  correct products on real messages.

*More than the protocol gives.* The shares of opened slots go with no pad, as all openings of this model do. A party takes
any value modulo `P` for each coefficient of a carry. So the coordinator can move the hidden shares of a pair by any vector.
No test reads the carry itself. E7 tests the values that were opened before it, and the functionality takes the rest of the
move as a part of the adversary's share. The claims need no true digit or carry and do not say that hidden shares add up
to the true products, which the witnesses show for honest runs.
*A device of the model.* A program may name in its outputs a cell of a pair that its layout lacks. The functionality gives
such a cell a value, so a party holds a uniform share there, as in the model with no carries. No message reads this draw, and by
reading no output of unaided Moulin's programs does. For other programs the claims speak of a share that the written steps lack.
For the pairs of the layout no mask `hw` is drawn.
*Left out.* The pad of round 3 and its own input are not here, and no term pays for them. Openings without pads cover the
padded view only if the streams of honest pairs are random and serve this field alone. Digits are exact, so the build from
fractions in 64 bits is not covered. The packing of digits, the count of bytes, the name of the form in the task, histories with sessions of both forms, and erasures are outside. So are the two
further changes of section 1, the constants of the pooled pick, the remark that a party may send all of `X`, and the
engine of blocks. No claim here has three rounds, late approval, quantum queries on real messages, adaptive corruption,
copies, restored state, identification or the strong form, and no code is tied to these steps. -/
noncomputable section
namespace MoulinUnaided.Engine
open Classical Moulin.Engine Common

/-- **Lemma 2: the engine's theorem stays.** The functionality, the soundness term and the factor are those of
`MoulinUnaided.Engine.Claim`. The real game, the simulator and the solvers run Multiply by carries. -/
def ClaimC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G)
  (A : K.I × Crs G → Prog (Move K.face) Move.Reply α), G.Ok → ρ.Ok → let P := K.after ρ.lay
  (P.realC ρ).chance A ≤ P.trapdoorTermsC ρ A + soundnessError ρ.nb +
    factor ρ.nb * (P.hidingTermsC ρ A + P.ideal.chance ((simulatorC ρ).run A))
/-- The same, with solvers and an ideal game that run a written program for the functionality's draw. -/
def ClaimDrawnC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (R : Draw K) (ρ : Rules G)
  (A : K.I × Crs G → Prog (Move K.face) Move.Reply α), G.Ok → ρ.Ok → R.Right ρ.lay → let P := R.after ρ.lay
  (P.realC ρ).chance A ≤ P.trapdoorTermsC ρ A + soundnessError ρ.nb +
    factor ρ.nb * (P.hidingTermsC ρ A + P.ideal.chance ((simulatorC ρ).run A))
end MoulinUnaided.Engine

namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin
variable {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)
/-- The chance of a forgery against unaided Moulin on the engine with carries. -/
def forgeryC (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((after Q Z C R).realC (rules n)).chance A
/-- The bound, if `x` bounds the chance in the scheme's game. -/
def totalC (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := (drawn Q Z C R).trapdoorTermsC (rules n) A + Engine.soundnessError n +
  Engine.factor n * ((drawn Q Z C R).hidingTermsC (rules n) A + x)
/-- The adversary against the scheme: the engine's simulator around `A`, under the translator. -/
def reduceC (n : ℕ) (A : Attacker Q Z C R) : Adversary (scheme Q) (Forgery τ) :=
  translate Q (Z := Z) (C := C) (R := R) ((Engine.simulatorC (F := (rest Q Z C R).face) (rules n)).run A)
/-- A forger against the joined protocol is a forger against the scheme, but for the engine's terms. -/
def ToSchemeC : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgeryC Q n A ≤ totalC Q n A (MoulinUnaided.forgery Q C (reduceC Q n A))
/-- Down to the ideal signer. -/
def ToSignerC : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C → Q.names = 1 →
  forgeryC Q n A ≤ totalC Q n A ((IdealSigner.game Q.signer .message).chance (reduction Q C (reduceC Q n A)) + Q.checks)
/-- The reduction makes no more calls of the oracles and no more other moves than the adversary. -/
def CountedC : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M,
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  (∀ i, Law.Calls Move.isOracle (reduceC Q n A i) k) ∧ Sends Move.isOracle (reduceC Q n A) M
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS or key-only forgery against ML-DSA-65**, for an
adversary with `k` calls of the oracles and `M` other moves. -/
def SecureC : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C → Q.names = 1 →
  IdealSigner.Range Q.signer α → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + 558 * M ≤ 2 ^ 256 →
  let B := reduction Q C (reduceC Q n A)
  forgeryC Q n A ≤ totalC Q n A (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + Q.extra k M) ∧
  forgeryC Q n A ≤ totalC Q n A (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + hashed k M / 2 ^ 512) + Q.extra k M)

namespace Refused
/-- The chance of a forgery, for the win that commands to reshare do not void. -/
def forgeryC (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((after Q Z C R).realC (rules n)).chance A
/-- The bound for this win. -/
def totalC (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := (drawn Q Z C R).trapdoorTermsC (rules n) A + Engine.soundnessError n +
  Engine.factor n * ((drawn Q Z C R).hidingTermsC (rules n) A + x)
/-- The step to the scheme for this win. -/
def ToSchemeC : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgeryC Q n A ≤ totalC Q n A (MoulinUnaided.Refused.forgery Q C (reduceC Q n A))
/-- **The bounds of `Joined.SecureC` for this win.** -/
def SecureC : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C → Q.names = 1 →
  IdealSigner.Range Q.signer α → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + 558 * M ≤ 2 ^ 256 →
  let B := reduction Q C (reduceC Q n A)
  forgeryC Q n A ≤ totalC Q n A (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + Q.extra k M) ∧
  forgeryC Q n A ≤ totalC Q n A (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + hashed k M / 2 ^ 512) + Q.extra k M)
end Refused
end MoulinUnaided.Joined
