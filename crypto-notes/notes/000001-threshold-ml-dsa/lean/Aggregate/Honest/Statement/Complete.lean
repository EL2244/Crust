import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Flat.Statement.Prover
import Aggregate.More.Statement.Outer
import Digest.Ring
open Aggregate.Reader.Mod

/-!
# The outer verifier accepts proofs for witnesses

If the outer relation has a witness, some prover is accepted by the check on the random oracle. The claim and its witness
are fixed before the hash is drawn. The proof's prover makes one pass, but the claims name no prover, so they bound no pass of the specified one. One call stands for all SHA-512 blocks of a round. Lean
counts its calls and not its time: it is shown to exist, and it is not the prover of the code. The model leaves out tests
that only refuse more, such as the verifier's threshold, and these may still refuse the proof.

That valid signatures give a witness at the built matrices is not proved. It fails for some: the circuit cuts SampleInBall at 264 bytes, or at 136 for
messages of 72 bytes or more, and it takes no message above 207 bytes and no two keys with one address. Theorems meet the premise at toy matrices. Runs meet
it on one sample of each of four forms: the module digest, the ring digest, the form near category 3 and unregistered keys, in the kernel
(run/aggregate-sample*.sh) and as compiled code (run/aggregate-forms.sh). The inner hash is fixed, so for a prover with no bound on time the relation may also
hold where no valid signature exists.
-/

noncomputable section
namespace Aggregate
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Hashed
open Aggregate.Iop.Mod.Scheme (Fixed closedForm cz build Refuses SolverOk)
open Aggregate.Iop.Mod.Compiled (kindOf)

/-- A check that finds its proof inside the statement, with the proof words apart: `g x π` is the statement `x` with the
words `π`. -/
def ProofSystem.apart {St : Type} (S : ProofSystem St) (u : S.Pf) (g : St → List Word → St) : ProofSystem St :=
  { S with
    Pf := List Word
    rel x w := ∃ π, S.rel (g x π) w
    verify x π := S.verify (g x π) u
    extract log x π := S.extract log (g x π) u }
open Classical in
/-- The check with one more test on the proof. -/
def ProofSystem.within {St : Type} (S : ProofSystem St) (ok : St → S.Pf → Prop) : ProofSystem St :=
  { S with verify x π := if ok x π then S.verify x π else .ret False }

namespace Outer
/-- Eight bytes for each word, low byte first. -/
def bytesOf (π : List Word) : Entries.Bytes := π.flatMap fun w => (List.range 8).map fun i => Fin.ofNat 256 (w.val / 256 ^ i)
/-- The claim whose aggregate ends with the words of `π`, and the check on it. -/
def Claim.proved (x : Claim) (π : List Word) : Claim := { x with bytes := x.bytes ++ bytesOf π }
@[inherit_doc Claim.proved] def opened (F : Fixed Nw) : ProofSystem Claim := (system F).apart () Claim.proved
/-- The commitment passes the tests on its form, and the bytes are the aggregate up to the proof: the system's byte, the
entries and the accumulated claim. -/
def Claim.Formed (x : Claim) : Prop := Mod.Opens x.com ∧
  x.bytes.length = 1 + Mod.Scheme.innerCount x.cls * Mod.entryLen (KeyLists.listSize x.com) + 32 * (cz x.cls + 24)
/-- **Completeness on the hash,** at the twelve systems of the module digest and for all matrices. If the relation has a
witness, some prover makes at most 2^34 calls and writes proof words that the check accepts with chance at least
`1 - 2^-35`. -/
def Complete : Prop := ∀ F sol (x : Claim) w, x.Formed → Relation (closedForm F sol) x w →
  Completes (opened (closedForm F sol)) x (2 ^ 34) (1 / 2 ^ 35)
/-- Three controls. The hypotheses hold together at toy matrices, each registered commitment passes the tests on its form,
and this check keeps the extraction error. Here the proof words may also supply entries and the accumulated claim, and
`Outer.Apart` and `Outer.Refused` give the form for formed claims. -/
def Controls : Prop := (∃ F sol x w, x.Formed ∧ Relation (closedForm F sol) x w) ∧
  (∀ (F : Fixed Nw) l ms σ, ¬ Refuses l → Mod.Opens (build F l ms σ)) ∧
  ∀ F sol, SolverOk sol → (opened (closedForm F sol)).Extracts error
end Outer

/-- The most words of a proof at each of the 40 systems, as the code pins them, and the check with that cap. -/
def More.most (b : Cls) : ℕ := (List.lookup b.val [
  (17, 7333), (19, 8267), (21, 9034), (23, 9768), (113, 7463), (115, 8451), (117, 9316), (119, 10092), (25, 7727),
  (27, 8315), (121, 9414), (123, 10250), (109, 7358), (111, 8301), (13, 7463), (15, 8451), (29, 9290), (31, 10062),
  (141, 7617), (143, 8647), (169, 9573), (171, 10344), (157, 5971), (159, 6591), (161, 6748), (163, 7685),
  (165, 7705), (167, 8767), (173, 5996), (175, 6621), (177, 6775), (179, 7719), (181, 7727), (183, 8797),
  (205, 6014), (207, 6645), (209, 6594), (211, 7743), (213, 7749), (215, 8827)]).getD 0
@[inherit_doc More.most]
def More.capped (Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → Fields.E4) (len : Cls → ℕ) : ProofSystem More.Claim :=
  (More.system Ms len).within fun x (π : List Word) => π.length ≤ More.most x.cls
/-- **Completeness of the shared verifier** at its 40 systems, on a statement that is already built and at a free identifier.
This is the outer check of the form for unregistered keys. It has no parser and no test of the accumulated claim. -/
def More.Complete : Prop := ∀ Ms len, More.Fits len → ∀ (x : More.Claim) w, x.stmt.length = len x.cls →
  x.stmt.head? = some 1 → (More.system Ms len).rel x w → Completes (More.capped Ms len) x (2 ^ 34) (1 / 2 ^ 35)

end Aggregate
