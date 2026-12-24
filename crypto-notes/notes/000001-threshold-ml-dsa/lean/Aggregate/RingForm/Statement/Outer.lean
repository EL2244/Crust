import Aggregate.Outer.Statement.Built
import Aggregate.Outer.Statement.Solver
open Aggregate.Iop.Fields

/-!
# The outer proof of the two-layer form with the ring digest, as a proof system in the random oracle model

The verifier holds the identifier of a registered key list, which is the hash of its header. It is handed a
header, the messages and the aggregate's bytes, and runs the check of the version byte 0x77. One call of the model
stands for all output blocks of a round, each a call of SHA-512. The relation is the constraint system of the outer
circuit, with the tests on indices and on the accumulated claim. The outer proof is that of the module form, with the
twelve systems of this version. No theorem ties this check or registration to the code of this version byte. Programs
compare transcriptions with the code: the tests before the accumulated claim and the statement on all listed cases, and
registration on six lists. The check evaluates the whole tables of matrices and of messages, where the code has
evaluators of its own.
-/

noncomputable section
namespace Aggregate.RingForm.Outer
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.KeyLists Aggregate.Reader
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes Entry Call classOf)

variable (F : Fixed Nw)

/-- The form of the version byte 0x77. -/
abbrev X : KeyLists.Form Nw := each F

/-- A statement: the registered header of the key list, the header that the check is shown beside the identifier, the
messages, and the aggregate's bytes. The check reads all counts from the shown header. -/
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
def entries (c : ℕ) : Entry :=
  entryOf ((x.bytes.drop (1 + c * entryLen (listSize x.shown))).take (entryLen (listSize x.shown)))
@[inherit_doc cls]
def acc : ℕ → Word := pt (wordsOf (x.bytes.drop (1 + (X F).k x.cls * entryLen (listSize x.shown))))
/-- What the entries name for each inner proof: its entry and its messages. -/
def names : (X F).Names := (X F).names (classOf (listSize x.shown)) x.call x.entries
/-- The public data with the values `w` of the circuit's words. -/
def bundle (w : ℕ → K) : Bundle (X F) := ⟨x.cls, x.names F, x.acc F, w⟩
/-- The statement of the circuit. -/
def stmt : List Word := stmtFor F (X F) x.shown x.cls (x.names F) (x.acc F)
end Claim

/-- The shown header is the registered one, the entries lie in the list and cover the messages, the words meet the
circuit's constraints on the statement, and the accumulated claim is true. -/
def Relation (x : Claim) (w : ℕ → K) : Prop :=
  x.shown = x.com ∧ (X F).steps ((X F).shape x.cls) (listSize x.com) ((X F).k x.cls) x.call x.entries ∧
    Passes F (X F) x.com (x.bundle F w)

/-- The check on one copy of the hash. Its first call gives the identifier that the verifier holds. -/
def check (x : Claim) : Calls (Option ((X F).Part × (ℕ → Word) × Run Srt)) :=
  .call (.keys x.com) fun id => parse F id ⟨x.shown, x.call, x.bytes⟩

/-- The extractor replays the check on the log of classical calls, and decodes the word under the first Merkle root.
It reads that word from `record`: the log itself for a classical prover, and a measured database for a quantum one. -/
def extract (log record : Cell Srt → Option Val) (x : Claim) : ℕ → K :=
  ((check F x).on fun c => (log c).getD 0).elim 0 fun r =>
    (F.ext x.cls x.shown r.2.2.chain.start.msg
      (firstWord F (X F) ⟨⟨x.shown, x.call, x.bytes⟩, r.1, r.2.1, r.2.2, log⟩ record)).getD 0

/-- The check with its relation and its extractor, on one copy of the hash. The key comes from the system's byte and the
words that open the transcript: the identifier, a zero word for the type, and the circuit's statement after word 0. -/
abbrev core : Aggregate.Outer.Check Srt Claim where
  Wit := ℕ → K
  Pf := Unit
  rel := Relation F
  list x := x.com
  name x _ id := .round x.cls 0 0 (cut (List.ofFn (cv id) ++ 0 :: (x.stmt F).tail))
  rest x _ id := (· ≠ none) <$> Aggregate.Outer.prog (parse F id ⟨x.shown, x.call, x.bytes⟩)
  extract log record x _ := extract F log record x

/-- The outer proof system. Calls on rounds and trees carry a key of eight words. -/
def system : ProofSystem Claim := ((core F).keyed cv).system

/-- **Extraction for classical provers,** with the error of the module form: the check makes at most 1,692 calls. It
takes that a witness of the class's matrices meets the rows, and that the decoder returns a witness whenever the list
holds one. -/
def Extracts : Prop := ∀ F, Fid F (X F) → ExtOk F (X F) → (system F).Extracts Aggregate.Outer.error

/-- **Extraction for quantum provers,** for any group law on the hash's values. -/
def ExtractsQuantum : Prop := ∀ F, Fid F (X F) → ExtOk F (X F) →
  ∀ [Fintype (system F).In] [AddCommGroup (system F).Out] (a e : ℝ), 0 < a → 0 < e →
    Quantum.QExtracts (system F) ((core F).keyed cv).extract (Aggregate.Outer.quantumError a e)

/-- Where the rows are the relation of the matrices and the extractor is the list decoder with a solver, no hypothesis is
left. A solver exists, and `KoetterServes` names one. -/
def ExtractsClosed : Prop := (∃ sol : Solver, sol.Ok) ∧ ∀ F (sol : Solver), sol.Ok →
  (system (pinned F (X F) sol)).Extracts Aggregate.Outer.error ∧ ∀ [Fintype (system (pinned F (X F) sol)).In]
    [AddCommGroup (system (pinned F (X F) sol)).Out] (a e : ℝ), 0 < a → 0 < e →
    Quantum.QExtracts (system (pinned F (X F) sol)) ((core (pinned F (X F) sol)).keyed cv).extract
      (Aggregate.Outer.quantumError a e)

/-- **Koetter's routine serves** as the solver at these twelve systems, and at twelve more that no form uses. -/
def KoetterServes : Prop := Aggregate.Outer.koetter.Ok

/-- **The check can accept.** Both hypotheses hold beside an input that the verifier accepts on some values of the hash. -/
def Accepts : Prop := ∃ F R x, Fid F (X F) ∧ ExtOk F (X F) ∧ Aggregate.Outer.Ends R ((system F).verify x ()) True

end Aggregate.RingForm.Outer
