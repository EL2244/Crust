import MoulinMajority.Sealed.Identify.Proof.SureOpen
import MoulinMajority.Proof.Blame.Alike
import MoulinMajority.Proof.CallLateNext
/-! # After the commit point: what the steps share, and what the processes hold -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ} {γ : Type}
abbrev ora (w : World D) : Oracles := fun z => w.o (.inl z)
/-- The entry of party e in the reply for party j. -/
def hub (u : Task G) (s : Outgoing G OutputShares) (b : Party G → Message G) (j e : Party G) : Vals :=
  if s.spread then codeword u.f (b e).toCoordinator (G.point j) else (b e).entry e
/-- The steps q of the honest parties follow the steps of party i. Their points fit if L holds. -/
def Akin (g : Oracles) (u : Task G) (i : Party G) (o : Party G → OutputShares) (L : Prop) (φ : β → γ) :
    PostCommit G β → (Party G → PostCommit G γ) → Option Vals → Prop
  | .ask x k, q, due => Akin g u i o L φ (k (x.at g)) q due
  | .send s k, q, due => (s.echo = ∅ ∨ s.echo = u.parties) ∧ (s.spread → s.lists) ∧
      ∃ (s' : Party G → Outgoing G OutputShares) (k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G γ),
      (∀ j ∈ u.parties \ G.corrupt, (q j).run g = .send (s' j) (k' j) ∧ Shaped u s (s' j) j ((s' j).body (o j)) ∧ (s' j).lists = s.lists ∧
        (¬ s.lists → ((s' j).body (o j)).entry = 0)) ∧
      ∀ b : Party G → Message G, (∀ j ∈ u.parties \ G.corrupt, (b j).toCoordinator = ((s' j).body (o j)).toCoordinator ∧ (b j).entry = ((s' j).body (o j)).entry) →
        (∀ j ∈ u.parties \ G.corrupt, ∀ d ∈ due, shownAt s b j = codeword u.f d (G.point j)) ∧
        (L → s.lists ∨ s.echo = ∅ → (fit G.point (u.parties \ G.corrupt) u.f (shownAt s b)).isSome) ∧
        ∀ f, tested u s b = some f → s.echo ≠ ∅ → ∀ r l (r' : Party G → Broadcast G) (l' : Party G → Party G → Vals),
          (s.lists → (∀ e ∈ u.parties, l e = hub u s b i e) ∧ ∀ j ∈ u.parties \ G.corrupt, ∀ e ∈ u.parties, l' j e = hub u s b j e) →
          Akin g u i o L φ (k r l) (fun j => k' j (r' j) (l' j)) (if s.spread then some (f 0) else none)
  | .done b, q, _ => ∀ j ∈ u.parties \ G.corrupt, (q j).run g = .done (φ b)
  | .fail, _, _ => True
variable (w t) (o : Party G → OutputShares) (rid : Dig)
/-- Process a of party j has passed the commit point and stands on the hash th. Its load is b. -/
def Past (th : Dig) (j : Party G) (a : Proc G) (b : Phase G) : Prop := a.live ∧ a.t = t ∧ a.rid = rid ∧ a.th = th ∧ lock t ≤ a.past.length ∧
  (∃ y, a.memory.batch = some y) ∧ a.memory.phases 0 = some b ∧ b.party = j ∧ b.own = o j ∧ b.transcript.task = t.afterCommit
/-- It is ready with the pool p. -/
def Idle (th : Dig) (p : ReadyBatch) (j : Party G) (a : Proc G) : Prop := ∃ b, Past t o rid th j a b ∧ b.result = some (some p)
def tagsOf (j : Party G) (s : Outgoing G OutputShares) (v : Dig) : Party G → Mac :=
  if j ∈ s.echo then fun e => echoAt w.o w.K j e v ((s.body (o j)).entry e) else 0
/-- The process went on with the steps p and said x: in the load, or in online phase k beside the pool, where v is the hash of the phase. -/
def Settled (h : Record G) (v : Dig) (pool : ReadyBatch) (j : Party G) (p : PostCommit G (Option ReadyBatch)) (x : Word G) (a : Proc G) : Option ℕ → Prop
  | none => match p with
    | .send s k => ∃ b, ∃ sd : Fin 64 → Dig, Past t o rid h.th j a b ∧ a.past = h.past ∧ b.wait = some k ∧ b.result = none ∧ b.log.head? = some (s, s.body (o j)) ∧
        x = closed w .view h.th t.signers false j (List.ofFn (D.wire.code t j h.past
          ({ s.body (o j) with seeds := fun _ => none }, fun c => ((s.body (o j)).seeds c).map fun _ => sd c, tagsOf w o j s h.th)))
    | .done (some y) => x = .nothing ∧ Idle t o rid h.th y j a
    | _ => x = .nothing
  | some n => Idle t o rid h.th pool j a ∧ match p with
    | .send s k => ∃ b, a.memory.phases (n + 1) = some b ∧ b.party = j ∧ b.own = o j ∧ b.wait = some k ∧ b.log.head? = some (s, s.body (o j)) ∧
        (a.phase n).2 = v ∧ x = .clear (s.body (o j)) (tagsOf w o j s v)
    | _ => x = .nothing
/-- After a complaint the batch is dropped in the load, and stays ready in an online phase. -/
def Kept (h : Record G) (pool : ReadyBatch) (j : Party G) (a : Proc G) : Option ℕ → Prop | none => ¬ a.live | some _ => Idle t o rid h.th pool j a
/-- Before its input the process is not ready in the load, and ready in an online phase that has begun. -/
def Before (opens : Bool) (h : Record G) (pool : ReadyBatch) (j : Party G) (a : Proc G) : Option ℕ → Prop
  | none => ¬ ready a.memory | some _ => opens ∨ Idle t o rid h.th pool j a
/-- What each held process of an honest signer makes of its input. -/
def Door (c : Party G → ℕ) (phase : Option ℕ) (opens : Bool) (h : Record G) (v : Dig) (pool : ReadyBatch) (q : Party G → PostCommit G (Option ReadyBatch))
    (x : Party G → Input G V) (m : Held G) (z : St D) : Prop := ∀ j ∈ t.signers \ G.corrupt, (j, c j) ∈ m.procs ∧ ∃ a, proc z j (c j) = some a ∧ Before t o rid opens h pool j a phase ∧ ∀ armed,
  opens ∧ took w armed j a (x j) = none ∨ ∃ y b, took w armed j a (x j) = some (y, b) ∧
    (Blames t.parties j y ∧ Kept t o rid h pool j b phase ∨ Settled w t o rid h v pool j ((q j).run (ora w)) y b phase)
/-- The held processes of the honest signers are dropped, not ready, or ready with the pool p. Those that were not late are ready. -/
def Rests (c : Party G → ℕ) (th : Dig) (p : ReadyBatch) (m : Held G) (z : St D) : Prop := ∀ j ∈ t.signers \ G.corrupt, (j, c j) ∈ m.procs ∧
  ∃ a, proc z j (c j) = some a ∧ (¬ a.live ∨ ¬ ready a.memory ∨ Idle t o rid th p j a) ∧ (j ∈ m.missed ∨ Idle t o rid th p j a)
/-- The messages b and the tags y are those of the honest signers on the hash v. -/
def Sent (s' : Party G → Outgoing G OutputShares) (v : Dig) (b : Party G → Message G) (y : Party G → Party G → Mac) : Prop := ∀ j ∈ t.signers \ G.corrupt,
  (b j).toCoordinator = ((s' j).body (o j)).toCoordinator ∧ (b j).entry = ((s' j).body (o j)).entry ∧ ∀ e ∈ t.signers.erase j, y j e = tagsOf w o j (s' j) v e
/-- The steps s' have the shape of s. -/
def Like (s : Outgoing G OutputShares) (s' : Party G → Outgoing G OutputShares) : Prop := s.echo = t.signers ∧ (s.spread → s.lists) ∧
  ∀ j ∈ t.signers \ G.corrupt, Shaped t.afterCommit s (s' j) j ((s' j).body (o j)) ∧ (s' j).lists = s.lists ∧ (¬ s.lists → ((s' j).body (o j)).entry = 0)
end MoulinMajority.Sealed.Identify.Sure
