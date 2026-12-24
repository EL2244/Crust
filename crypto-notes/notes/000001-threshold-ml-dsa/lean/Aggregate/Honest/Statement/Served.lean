import Aggregate.Honest.Statement.Registration
import Aggregate.Honest.Statement.Sample
import Aggregate.Honest.Statement.ServedData

/-! # One sample in the built scheme -/

noncomputable section
namespace Aggregate.Honest.Sample
open Aggregate.Iop Aggregate.Reader Aggregate.Hashed Aggregate.Built Fips204
open Aggregate.Iop.KeyLists (Salt addr)
open Aggregate.Iop.Mod.Fidelity.End (fixed)

/-- The salt of the list, and what is submitted beside the words of the outer proof. -/
def salt : Salt := fun i => .ofNat _ i
@[inherit_doc salt] def sub : Built.Sub := ⟨[(key0, 1), (key1, 1), (key2, 1)], salt, claim.shown, claim.call, claim.bytes⟩

/-- The submission with the words of the outer proof, as the game sees it. -/
def whole (π : List Word) : Built.Sub := { sub with bytes := sub.bytes ++ Outer.bytesOf π }
/-- The key of the empty places: the first 1,952 bytes of SHAKE256 of its label. -/
def absent : Common.Bytes := (Reg.squeeze 136 ("aggregate/absent-key".toList.map fun c => .ofNat _ c.toNat) 1952).toList

/-- **The sample is admitted and accepted.** Keys 0 and 2 have valid signatures on the message, with no premise. Let
registration run ExpandA with the absent key, let the sample have a witness, and let the test on registration pass with the
streams `x`. Then tables with these streams exist. On each of them the submission with any proof words is admitted, asserts
these two pairs and states the sample's claim, and some prover writes proof words that the check accepts.

This is a control at one point and no bound on an error: the salt is 0, 1, ..., 55 and the streams are fixed. The premises hold in two runs,
run/aggregate-sample.sh and run/aggregate-registered.sh, both in the kernel, where the streams are hashes of the addresses. Their records are
run/aggregate-sample.last and run/aggregate-registered.last. Nothing ties the witness or its digest to the two signatures, and the prover is not the
code's. -/
def Served : Prop :=
  (∀ b, Valid (mldsa65 real b) key0 message signature0 ∧ Valid (mldsa65 real b) key2 message signature2) ∧
  ∀ F₀ file P sol b w (x : Fin 3 → Digest.Stream), let F := fixed F₀ file P sol
  F₀.eA = expand → F₀.absent = absent → Outer.Relation F claim w →
  Reg.test [(key0, x 0), (key1, x 1), (key2, x 2)] absent salt (header.map (·.toFin)) = true →
  let G := form F b onRequest
  let Given (T : KeyLists.Addr → Digest.Stream) := T (addr key0) = x 0 ∧ T (addr key1) = x 1 ∧ T (addr key2) = x 2
  (∃ T, Given T) ∧ Completes (Outer.opened F) claim (2 ^ 34) (1 / 2 ^ 35) ∧
  ∀ T s₀ π, Given T → G.admitted T [(.inl sub.list, salt)] (whole π) ∧
    G.asserts (whole π) = [(key0, message), (key2, message)] ∧ G.stmt T s₀ (whole π) = claim.proved π

end Aggregate.Honest.Sample
