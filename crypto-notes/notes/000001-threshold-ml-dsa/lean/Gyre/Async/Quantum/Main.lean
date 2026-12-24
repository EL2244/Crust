import Gyre.Async.Quantum.Proof.Attackers.Claims
import Gyre.Async.Quantum.Proof.Attackers.Whole
import Gyre.Async.Quantum.Proof.Attackers.Wit
import Gyre.Async.Quantum.Proof.Hashed.Top
import Gyre.Async.Quantum.Proof.Rule.Box
import Gyre.Async.Witness.Digests.Ok
import Quantum.Proof.HideTop
import Quantum.Proof.LooksTop
/-! # Gyre without a synchronous network: the theorems on quantum adversaries -/
open Gyre.Async.Digests.Wit Common Quantum
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async.Game
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
theorem ideal_claims : Ideal.Unforgeable L ∧ Ideal.Enters L ∧ _root_.Quantum.Reaches :=
  ⟨Ideal.unforgeable_of hideOn Rule.Box.claims.1, Ideal.enters, reaches⟩
theorem real_claims : Real.Unforgeable L ∧ Real.Enters L :=
  ⟨Real.unforgeable_of hideOn looks_rules.2.1 Hashed.claims.2.1, Real.enters⟩
-- Not in the index: Its solvers draw a hash table of about 2^276 entries whole, so the assumptions bound none of its terms; the seeded forms replace it.
theorem whole : Ideal.Whole L ∧ Real.Whole L := ⟨Ideal.whole_of ideal_claims.1, Real.whole_of real_claims.1⟩
theorem witnesses : Ideal.Lives ∧ Real.Lives ∧ Wit.Parity ∧ Wit.OneChance :=
  ⟨Ideal.lives_of ⟨_, encryptSetup_ok _, Digests.Wit.blind_const 0⟩, Real.lives_of ⟨_, encryptSetup_ok fun _ => 0⟩,
    Wit.parity_holds, Wit.oneChance⟩
end Gyre.Async.Quantum
