import Aggregate.Outer.Statement.Compile
import Aggregate.Outer.Statement.Reader
open Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Reader.Mod

/-!
# The built outer proof, as a proof system in the random oracle model

The verifier holds the identifier of a registered key list, which is the hash of its commitment. It is handed a
commitment, the messages and the aggregate's bytes, and runs the parser below. One call of the model stands for all output blocks of
a round, each a call of SHA-512. The relation is
the constraint system of the outer circuit, with the tests on indices and on the accumulated claim.
-/

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Reader.Mod
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes Entry Call)
open Aggregate.Iop.KeyLists (Solver)
open Aggregate.Iop.Mod.Indices (classOf)

/-- A statement: the registered commitment to the key list, the commitment that the check is shown beside the identifier,
the messages, and the aggregate's bytes. The check reads all counts from the shown commitment. -/
structure Claim where
  com : Words Nw
  shown : Words Nw
  call : Call
  bytes : Bytes

namespace Claim
variable (x : Claim)
/-- The first byte names the system. Then come the entries, one for each inner proof, and the accumulated claim. -/
def cls : Cls := x.bytes.headD 0
@[inherit_doc cls]
def entries (c : ℕ) : Entry := entryOf ((x.bytes.drop (1 + c * Mod.entryLen (listSize x.shown))).take (Mod.entryLen (listSize x.shown)))
@[inherit_doc cls]
def acc : ℕ → Word := pt (wordsOf (x.bytes.drop (1 + innerCount x.cls * Mod.entryLen (listSize x.shown))))
/-- The public data with the values `w` of the circuit's words. -/
def bundle (w : ℕ → K) : Mod.Scheme.Bundle := ⟨x.cls, names (shape x.cls) x.call x.entries, x.acc, w⟩
end Claim

variable (F : Mod.Scheme.Fixed Nw)

/-- The shown commitment is the registered one, the entries lie in the list and cover the messages, the words meet the
circuit's constraints on the statement, and the accumulated claim is true. -/
def Relation (x : Claim) (w : ℕ → K) : Prop :=
  x.shown = x.com ∧ Steps (shape x.cls) (listSize x.com) (innerCount x.cls) x.call x.entries ∧ Mod.Scheme.Passes F x.com (x.bundle w)

/-- The check on one copy of the hash. Its first call gives the identifier that the verifier holds. -/
def check (x : Claim) : Calls (Option ((ℕ → Entry) × (ℕ → Word) × Run Srt)) :=
  .call (.keys x.com) fun id => Mod.parse F id ⟨x.shown, x.call, x.bytes⟩

/-- The extractor replays the check on the log of classical calls, and decodes the word under the first Merkle root.
It reads that word from `record`: the log itself for a classical prover, and a measured database for a quantum one. -/
def extract (log record : Cell Srt → Option Val) (x : Claim) : ℕ → K :=
  ((check F x).on fun c => (log c).getD 0).elim 0 fun r =>
    (F.ext x.cls x.shown r.2.2.chain.start.msg
      (Mod.Scheme.firstWord F ⟨⟨x.shown, x.call, x.bytes⟩, r.1, r.2.1, r.2.2, log⟩ record)).getD 0

/-- A program of hash calls, as a program of the common library. -/
def prog {O : Type} : Calls O → Common.Prog (Cell Srt) (fun _ => Val) O
  | .ret o => .ret o
  | .call c n => .ask c fun v => prog (n v)

/-- The check with its relation and its extractor, on one copy of the hash. The key comes from the system's byte and the
words that open the transcript: the identifier, a zero word for the type, and the circuit's statement after word 0. -/
abbrev core : Check Srt Claim where
  Wit := ℕ → K
  Pf := Unit
  rel := Relation F
  list x := x.com
  name x _ id := .round x.cls 0 0 (cut (List.ofFn (cv id) ++ 0 :: (Mod.Scheme.statement F x.shown x.cls
    (names (classOf (listSize x.shown)) x.call x.entries) x.acc).tail))
  rest x _ id := (· ≠ none) <$> prog (Mod.parse F id ⟨x.shown, x.call, x.bytes⟩)
  extract log record x _ := extract F log record x

/-- The outer proof system. Calls on rounds and trees carry a key of eight words. -/
def system : ProofSystem Claim := ((core F).keyed cv).system

/-- The extraction error after `n` calls of the prover. The check makes at most 1,692 calls. -/
def error (n : ℕ) : ℝ := (n + 1692) / 2 ^ 142 + (n + 1692) ^ 2 / 2 ^ 257

/-- **Extraction for classical provers.** It takes that a witness of the class's matrices meets the rows, and that the
decoder returns a witness whenever the list holds one. -/
def Extracts : Prop := ∀ F, Fidelity F → Mod.Scheme.ExtOk F → (system F).Extracts error

/-- The extraction error after `q` calls in superposition in `d` layers and `n` classical calls, for each `a, e > 0`. -/
def quantumError (a e : ℝ) (q d n : ℕ) : ℝ :=
  Chains.yFR (CompileOuter.nums 241) q d (n + 1692) ((n + 1692) / 2 ^ 142) a e ^ 2

/-- **Extraction for quantum provers,** for any group law on the hash's values. -/
def ExtractsQuantum : Prop := ∀ F, Fidelity F → Mod.Scheme.ExtOk F → ∀ [Fintype (system F).In] [AddCommGroup (system F).Out] (a e : ℝ),
  0 < a → 0 < e → Quantum.QExtracts (system F) ((core F).keyed cv).extract (quantumError a e)

/-- Where the rows are the relation of the matrices and the extractor is the list decoder, both hypotheses hold. This
takes an interpolation routine. One exists, and `KoetterServes` names one. -/
def Closed : Prop :=
  (∃ sol, SolverOk sol) ∧ ∀ (F : Mod.Scheme.Fixed Nw) sol, SolverOk sol → Fidelity (closedForm F sol) ∧ Mod.Scheme.ExtOk (closedForm F sol)

/-- So no hypothesis is left there. -/
def ExtractsClosed : Prop :=
  (∃ sol, SolverOk sol) ∧ ∀ F sol, SolverOk sol → (system (closedForm F sol)).Extracts error

/-- **The check can accept.** Both hypotheses hold beside an input that the verifier accepts on some values of the hash. -/
def Accepts : Prop := ∃ F R x, Fidelity F ∧ Mod.Scheme.ExtOk F ∧ Ends R ((system F).verify x ()) True

end Aggregate.Outer
