import Refine.MoulinHelpedSealed.Statement
import Refine.MoulinHelped.Proof.Short.Online
import Common.Hops.Proof.Eval
/-! # The plan of the proof

At fixed tables each step of the game on bytes is a function. A machine of the code mirrors a machine of that game, and each call keeps this. -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}

/-- What stays fixed for one machine: the setting, the tables, a spare table, the machine and its store. -/
structure Fixed (G : Setup) (V : Type) where
  (N : Setting G V) (X : Tables) (e : (x : Point G) → x.Ans) (i : Party G) (store : Store G)
namespace Fixed
variable (F : Fixed G V)
/-- The oracles of the game on bytes. -/
def octet : (z : Octet G) → Octet.Ans G z | .inl z => F.X.ora z | .inr (.inl f) => F.X.fn f | .inr (.inr x) => F.e x
/-- The value at a point, the answer to a call of the process, and the value of its steps. -/
def point (x : Point G) : x.Ans := Hop.eval F.octet (F.N.value x)
def oracle : (z : Oracle G) → Oracle.Ans G z | .inl z => F.X.ora z | .inr x => F.point x
def asks (x : Want G) : x.Ans := Hop.eval F.oracle (Want.real F.i F.store.2.1 F.store.2.2 x)
def runs (p : Steps G α) : α := Hop.eval F.asks p
abbrev D : Form G V := F.N.form
/-- The setting suits the code. Kept keys are those of the committee, and the machine's own shares have their form. -/
structure Good : Prop where
  (suits : Suits F.N) (sized : Refine.Helped.Sized F.X.K) (home : ∀ y ∈ F.store.1, y.2.1.committee = F.N.home)
  (own : ∀ y ∈ F.store.1, y.1 = F.i → y.2.2 = cut (5912, 2608) y.2.2 ∧ F.i ∈ G.members F.N.home)
/-- What the process a does with the bytes y. -/
def takes (armed : List (Request (types G V))) (a : Proc G) (y : Feed) : Option (Word G × Proc G) :=
  F.runs (a.take F.i F.D F.store.1 armed (F.runs (a.reads F.i F.D F.store.1 y)))
/-- The batch b is ready, and the process a holds its points, its attempts and its hashes in the load c. -/
structure Loaded (b : moulin_helped.deposit.Ready) (a : Proc G) (H : Here G) (c : Sessions.Phase G) (p : ReadyBatch) : Prop where
  (code : Refine.Helped.Short.Ready b H c.own p) (live : a.live = true) (begun : a.memory.batch.isSome) (load : a.memory.phases 0 = some c)
  (batch : ∀ x ∈ a.memory.batch, x.transcript.task = a.t) (ok : Admits F.i F.store.1 a.t)
  (party : c.party = F.i ∧ H.l.party = F.i) (task : c.transcript.task = a.t.afterCommit ∧ H.l.task = a.t.afterCommit)
  (ended : c.wait = none ∧ c.result = some (some p)) (quiet : ∀ r ∈ c.transcript.past, r.request.1 = [])
  (rid : H.l.sid = List.ofFn a.rid) (th : H.l.digest = List.ofFn a.th)
  (quick : ∀ k, a.quick k = none)
  (keys : ∀ j ∈ a.t.holders, j ≠ F.i → H.keys j = List.ofFn (F.store.2.1 j)) (mine : H.keys F.i = [])
variable (BatchAt : moulin_helped.sealed.Prepare → Proc G → Prop) (ReadyAt : moulin_helped.deposit.Ready → (ℕ → Option (Option Going)) → Proc G → Prop)
/-- The seat of the code stands for the process a. -/
def Seated (s : Seat G) (a : Proc G) : Prop := s.t = a.t ∧ s.rid = (if a.depth = 0 then none else some a.rid) ∧ s.age = a.age ∧ match s.stands with
  | .batch x => BatchAt x a | .ready b phases => ReadyAt b phases a | .dropped => a.live = false
/-- The answer w of the code at process p is the step o of the process a on the bytes y. -/
def Agrees (d : Bench G V) (p : ℕ) (a : Proc G) (y : Feed) (w : Option (Said G × Bench G V)) : Option (Word G × Proc G) → Prop
  | none => ∃ s, w = some ((.nothing, none), { d with procs := update d.procs p (some s) }) ∧ Seated BatchAt ReadyAt s a ∧
      (a.live → ¬ a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 y)) .nothing)
  | some (x, b) => ∃ s, w = some ((printed F.i F.D (faceOf b.memory y.slot) x, if b.depth = 0 then none else some (b.t, b.rid, a.age)),
      { d with procs := update d.procs p (some s) }) ∧ Seated BatchAt ReadyAt s
      { b with age := if b.depth = 0 then 0 else a.age + 1, live := b.live && !a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 y)) x }
def Mirrors (d : Bench G V) (d' : Desk G V) : Prop := d.armed = d'.armed ∧ ∀ p, Option.Rel (Seated BatchAt ReadyAt) (d.procs p) (d'.procs p)
/-- The first call: the code starts where the game does, with its nonce, and else both refuse. -/
def Opens : Prop := ∀ d d' p (task : Bytes) period seed, task.length < 2 ^ 60 → Mirrors BatchAt ReadyAt d d' →
  let o := Hop.eval F.octet (F.N.order (F.store.1.map (·.2.1)) (.open p task period seed))
  let z := F.runs (d'.step F.i F.D F.store.1 (.inr o))
  ∃ w, opens F.N F.X F.i F.store d p task period seed = some w ∧ w.1 = z.1 ∧ Mirrors BatchAt ReadyAt w.2 z.2
/-- The calls on a batch that runs. -/
def Batches : Prop := ∀ (d : Bench G V) p s x a y, Short (G := G) (V := V) (.inr (.feed p y)) → d.procs p = some s → s.stands = .batch x →
  Seated BatchAt ReadyAt s a → F.Agrees BatchAt ReadyAt d p a y (feeds F.N F.X F.i F.store d p s y) (F.takes d.armed a y)
/-- The calls on a ready batch. -/
def Signs : Prop := ∀ (d : Bench G V) p s b phases a y, Short (G := G) (V := V) (.inr (.feed p y)) → d.procs p = some s → s.stands = .ready b phases →
  Seated BatchAt ReadyAt s a → F.Agrees BatchAt ReadyAt d p a y (feeds F.N F.X F.i F.store d p s y) (F.takes d.armed a y)
end Fixed
/-- Online phases: some relation holds for each loaded batch with no phase, whatever its age, and the calls keep it. -/
def OnlinePart : Prop := ∀ (G : Setup) (V : Type) (F : Fixed G V), F.Good → ∃ ReadyAt,
  (∀ b a H c p, F.Loaded b a H c p → (∀ k, a.memory.phases (k + 1) = none) → ReadyAt b (fun _ => none) a) ∧ ∀ BatchAt, F.Signs BatchAt ReadyAt
/-- Batches: some relation holds from the first call on, and a batch that ends well is loaded. -/
def BatchPart : Prop := ∀ (G : Setup) (V : Type) (F : Fixed G V), F.Good → ∀ ReadyAt,
  (∀ b a H c p, F.Loaded b a H c p → (∀ k, a.memory.phases (k + 1) = none) → ReadyAt b (fun _ => none) a) →
  ∃ BatchAt, F.Opens BatchAt ReadyAt ∧ F.Batches BatchAt ReadyAt
/-- A stored share reads as the share. -/
def Loads : Prop := ∀ (G : Setup) (V : Type) (F : Fixed G V), F.Good → ∀ key v, (F.i, key, v) ∈ F.store.1 → letI := F.X.ext
  ∃ s, moulin_helped.committee.read_share (slice (storedBytes F.X F.N.committee F.i (record F.N F.i F.store key v))) = .ok (some s) ∧
    Refine.Helped.ShareIs F.X s F.i key F.N.committee (record F.N F.i F.store key v)
end Refine.MoulinHelpedSealed
