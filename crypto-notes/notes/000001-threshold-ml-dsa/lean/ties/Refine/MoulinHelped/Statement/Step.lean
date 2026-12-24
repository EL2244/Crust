import Refine.MoulinHelped.Statement.Tables
open MoulinHelped
/-! # One party's session as a program, and one step of it

A session is a program that calls the oracles, reads seeds, sends a message and waits for the reply. next runs it at fixed
tables up to the next message. -/
noncomputable section
namespace Refine.Helped
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)

/-- A reply has a common and a private part. none is the coordinator's request to end a batch. -/
abbrev Got := Option (Bytes × Bytes)
/-- What a party stores for a key: the transcript hash that names the sharing, the seed of A and the vector t, its points, and a pair key for each index. -/
structure Stored where (view : Bytes) (rho : Shared.Gauss.Key) (T : Vec 6 Fq) (share : MoulinMajority.Vals) (keys : ℕ → Bytes)
/-- trade sends a message, or none where the party has no field, and takes the reply. leave gives the caller a word for the
coordinator, store a share to keep, fresh expands the next seed, and dec is Decaps under the party's key. -/
inductive Query | fn (f : Fun) | ora (z : Ora) | trade (m : Option Bytes) | leave (m : Option Bytes) | store (x : Stored)
  | fresh | dec (ct : Bytes)
abbrev Query.Ans : Query → Type
  | .fn f => f.Ans | .ora z => z.Ans | .trade _ => Got | .leave _ | .store _ => Unit | .fresh => MoulinHelped.Stream | .dec _ => Coins
/-- The test of a protocol step that failed. -/
inductive Fault | noSquare | noBit | badCoin | inconsistent | falseRelation | retry deriving DecidableEq
/-- Why a session ends with no result: a refused task, a false form, a changed own entry, a false tag in key generation or
resharing, an audit draw that finds no byte, a failed step, a complaint, a disclosure, or an end with nothing to disclose. -/
inductive Halt | refused | malformed | changed | falseTag | spent | failed (why : Fault) | blame | shown | over deriving DecidableEq
abbrev Prg := ExceptT Halt (Prog Query Query.Ans)
def query (q : Query) : Prg q.Ans := ExceptT.lift (.ask q .ret)
def halt {α : Type} (h : Halt) : Prg α := throw h
def need (p : Prop) [Decidable p] (h : Halt) : Prg Unit := if p then pure () else throw h

/-- What the caller gives one call: the seed of the party's ML-KEM key and the seeds of randomness, with a number that names the purpose of the first seed, raised by the count of those
read so far. -/
structure Host where (seed : Dig) (calls : ℕ) (tape : ℕ → Fin 64 → Fin 256)
/-- The caller's side of one call: what it gave, the word left for the coordinator, and the share to store. -/
structure Line where (host : Host) (left : Option (Option Bytes) := none) (stored : Option Stored := none)
/-- The stream of the next seed. -/
def Host.source (X : Tables) (h : Host) : MoulinHelped.Stream := X.gOf "source" [List.ofFn (h.tape 0), [], le 8 h.calls]
def Host.later (h : Host) : Host := { h with calls := h.calls + 1, tape := fun n => h.tape (n + 1) }

/-- A program ends with a value, or waits with a message and with what it does on the reply. -/
inductive Next (α : Type) | done (a : α) (l : Line) | wait (m : Option Bytes) (k : Got → Prog Query Query.Ans α) (l : Line)
/-- The program up to its next message. No session draws by itself, so the case of a draw does not arise. -/
def next (X : Tables) {α : Type} : Prog Query Query.Ans α → Line → Next α
  | .ret a, l => .done a l
  | .draw p k, l => next X (k p.support_nonempty.some) l
  | .ask q k, l => match q, k with
    | .trade m, k => .wait m k l
    | .fn f, k => next X (k (X.call f)) l
    | .ora z, k => next X (k (X.ora z)) l
    | .leave m, k => next X (k ()) { l with left := some m }
    | .store x, k => next X (k ()) { l with stored := some x }
    | .fresh, k => next X (k (l.host.source X)) { l with host := l.host.later }
    | .dec ct, k => next X (k (X.K.dec (X.K.gen l.host.seed).2 ct)) l
end Refine.Helped
