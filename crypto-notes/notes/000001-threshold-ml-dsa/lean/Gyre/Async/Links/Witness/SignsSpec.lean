import Gyre.Async.Links.Witness.CarrySpec
import Gyre.Async.Quantum.Witness.Spec
/-! # From no key to a valid signature, on records and on lasting links

The runs of Digests.Witness.ReachesEach and of Hashed.Witness.Signs go through when records or lasting links carry each
message between honest parties. This holds for each hash in the place of FIPS 204's, each ExpandA, each map from numbers
to messages and each key in range. The run takes at most 100,000 moves.

The claims do not fix the following, which hold in the proof's run. Four positions run a key generation, two resharings
and a signing session. Party 3 is corrupt and follows the rules. Party 4 is honest, and its processes hold nothing.

The limits of those two witnesses hold. The challenges of the proofs are 0, the nonce equals its mask, and the adversary
is chosen after the key and names the signature ahead. The length B of the code and its lawful actions are chosen after
the key too, and no claim bounds B. The tests do not read luck, and the test with hashed digests does not read the
record of hashed inputs, so it does not exclude equal heads. `Idle` reads the first state alone: no control shows that
the tests need an opened record. -/
open Gyre.Async.Approval Gyre.Async.Circuit Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Links.Witness
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests Classical
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat)
/-- The commitment matrix binds on bits. -/
def binding (u : Public) : Prop := ∀ r r' : V L, r * r = r → r' * r' = r' → u.1.part 0 256 r = u.1.part 0 256 r' → r = r'
/-- With ideal digests: a session that follows a chain of three sessions, with a corrupt position, holds a message and has a
result. The message of f is that message, and it is held and backed under k, a key of the run and the session's key.
An accepted attempt gave f, Verify accepts it, and the matrix binds. An output with a key is held, and none has gone astray. -/
def gave (k : Key) : Last (digests p H Ex) := fun t σ f => let c := t.ctx p H
  ∃ s j m z, σ.Had (.held (.msg s j m)) ∧ σ.Had (.result s j z) ∧ s.src.length = 3 ∧ s.committee.ps.any p.cor ∧
    f.msg = p.enc m ∧ (∃ y ∈ p.keysIn t.u c σ, y.1 = k ∧ f.msg ∈ y.2) ∧ (p.keyAt t.u s).rho = k.rho ∧ (p.keyAt t.u s).t = k.t ∧
      Backed p t.u c σ k f.msg ∧ Strong.Gave p t.u H c σ k f ∧ PrH H (Circuit.verify k.rho k.A k.t f) = 1 ∧
      binding (L := L) t.u ∧ (∃ o, σ.Had (.holds o) ∧ o.body.key.isSome) ∧ ¬ Astray p t.u c σ (p.keysIn t.u c)
/-- With hashed digests: an honest process puts out f from its opened values, f is valid under k on a backed message, and the matrix binds.
An output with a key is held, and none has gone astray. -/
def signed (k : Key) : Last (hashed p H Ex) := fun t σ f => Hashed.Witness.Signed p t.u H (t.ctx p H) σ k f ∧ binding (L := L) t.u ∧
  (∃ o, σ.Had (.holds o) ∧ o.body.key.isSome) ∧ ¬ Astray p t.u (t.ctx p H) σ (Hashed.keysIn p t.u (t.ctx p H))
/-- One more process, a client that holds the output o and nothing else. -/
def withClient (σ : State ℕ (V L)) (q : ℕ) (o : Async.Out ℕ (V L)) : State ℕ (V L) :=
  { σ with procs := σ.procs ++ [⟨q, σ.procs.length, true, fun _ => [], [.holds o]⟩] }
/-- A session on the output o. -/
def on (o : Async.Out ℕ (V L)) : Sd L := ⟨o.sid.hd, (o.sid.hd, o.body) :: o.sid.src⟩
/-- In place of an approval of a message, a fact that no test reads. -/
def blank : Fact ℕ (V L) → Fact ℕ (V L) | .ok (.msg ..) => .fellBack ⟨⟨0, .sign, .empty, 0, 0, []⟩, []⟩ | y => y
/-- The state with all approvals of messages erased. Approvals of committees and tasks stay. -/
def erased (σ : State ℕ (V L)) : State ℕ (V L) := { σ with procs := σ.procs.map fun x => { x with mem := x.mem.map blank } }
/-- For each FIX of the session s, at most f honest members echoed it, or these and the corrupt members are fewer than T.
This holds if no process echoed a FIX there. -/
def Thin (σ : State ℕ (V L)) (s : Sd L) : Prop := ∀ acks,
  let echoed (j : ℕ) := ∃ x ∈ σ.procs, s.party j = some x.party ∧ ¬ p.cor x.party ∧ .echoed (.fix s acks) ∈ x.mem
  s.members.countP (echoed ·) ≤ s.f ∨ s.members.countP (fun j => echoed j ∨ (s.party j).all p.cor) < s.t
/-- Both games reach a valid signature on records and on links, at setups that meet the premises of the bounds. -/
def Signs : Prop := letI := Fintype.ofFinite Game.K48
  Hashed.Witness.EachKey fun H Ex enc k =>
    (∃ p : Game.Setup Game.K48, p.enc = enc ∧ p.Ok ∧ Digests.Blind p ∧ Hashed.Witness.Modest p ∧
      OnLinks (digests p H Ex) (gave p H Ex k) Filter.atTop 5 100000) ∧
    ∃ p : Game.Setup Game.K48, p.enc = enc ∧ p.Ok ∧ Hashed.Witness.Modest p ∧ OnLinks (hashed p H Ex) (signed p H Ex k) Filter.atTop 5 100000
variable (L)
/-- No output passes either test before a process has acted. -/
def Idle : Prop := ∀ (p : Game.Setup L) H Ex k f, (∀ t, ¬ gave p H Ex k t .init f) ∧ ∀ t, ¬ signed p H Ex k t .init f
/-- Controls on single states. No output wins before a process has acted. Under both readings of the keys, one more client
makes a stray key exactly if a key was stray before, or the resharings below its output's key generation opened no key or
another one. The adversary wins with any f, in each form, if two keys below one key generation are held, or an output
whose committee is not its session's target, whose target no process approved, whose session ran on an output that no
process holds, or whose session has too few echoes of each FIX. No run to such a state on a broken link is shown. -/
def Strays : Prop := ∀ (p : Game.Setup L) H Ex, (∀ f, (∀ strong t, ¬ broken p H Ex strong t .init f) ∧ ∀ t, ¬ unbacked p H Ex t .init f) ∧
  (∀ u c σ q o, ∀ keys ∈ [p.keysIn u c, Hashed.keysIn p u c], let K := (keys (along o.sid.origin σ)).map (·.1)
    Stray p u (withClient σ q o) keys ↔ Stray p u σ keys ∨ o.body.key.isSome ∧ (K = [] ∨ ∃ k ∈ K, k ≠ p.keyAt u (on o))) ∧
  ∀ σ o f, σ.Had (.holds o) → let wins (u : Public) := (∀ strong t, t.u = u → broken p H Ex strong t σ f) ∧ ∀ t, t.u = u → unbacked p H Ex t σ f
    (∀ u o', σ.Had (.holds o') → o.sid.origin = o'.sid.origin → o.body.key.isSome → o'.body.key.isSome →
      p.keyAt u (on o) ≠ p.keyAt u (on o') → wins u) ∧
    (o.body.committee ≠ o.sid.hd.target ∨ ¬ σ.Had (.ok (.committee o.sid.hd.target)) ∨ (∃ o' ∈ o.sid.out, ¬ σ.Had (.holds o')) ∨
      Thin p σ o.sid → ∀ u, wins u)
/-- Controls on single states. With the approvals of messages erased, the adversary wins with f, in each form, exactly if f is
a valid signature under a key of the run or a held output was astray before. The test on held messages alone does not change. -/
def Approvals : Prop := ∀ (p : Game.Setup L) H Ex σ f,
  let valid (k : Key) := Arith.verify (fun x => pure (H x)) k.rho k.A k.t f = pure true ∧ Circuit.hints f.h ≤ 55
  (∀ strong t, let keys := p.keysIn t.u (t.ctx p H)
    broken p H Ex strong t (erased σ) f ↔ (∃ y ∈ keys σ, valid y.1) ∨ Astray p t.u (t.ctx p H) σ keys) ∧
  ∀ t, let keys := Hashed.keysIn p t.u (t.ctx p H)
    (unheld p H Ex t (erased σ) f ↔ unheld p H Ex t σ f) ∧
    (unbacked p H Ex t (erased σ) f ↔ (∃ y ∈ keys σ, valid y.1) ∨ Astray p t.u (t.ctx p H) σ keys)
def Delivered : Prop := RecordsDeliver ∧ LinksDeliver ∧ Signs ∧ Idle L ∧ Strays L ∧ Approvals L
end Gyre.Async.Links.Witness
