import Refine.Serac.Statement.Armed
import Refine.SeedEngine.Statement.HonestSealed
import Refine.Serac.Statement.Maker
import Refine.Serac.Statement.Kinds
import Refine.Serac.Statement.Once
import Refine.Serac.Statement.Sources
import Refine.SeedEngine.Statement.Relay
/-! # All public calls return along each run

The other files take the calls of a batch and of the engine as they return. Here the states are those that a holder, the coordinator and
the two sides of key generation reach from new, by any calls on any bytes. In these states each call returns and the premises on
states, batches, relays and draws hold, unless a stream holds too few good strings or a list, a count or an argument passes its cap (Wet). Programs gives the plans. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open serac.party (Party Approval Running)
open serac.coordinator (Coordinator Want)
open seed_engine (run.Run keys.Keys)
open seed_engine.relay (Relay)
open Refine.SeedEngine.Batch (Aligns Reached RunOk FlowOk Plain IsWire guards GuardedAs bareKeys)
open Refine.NunatakCores (lists placesIn deg)
open Common (Bytes)
variable [X : serac.Ext] (aes : Cipher)

/-! ## Programs -/
/-- The guards of the plan are U in the sealed form and none in the plain one, and the plan takes the keys of its form. -/
def Guarded (p : profile.Profile) (U : ℕ) (P : seed_engine.program.Plan) : Prop :=
  guards P = (if p.sealed then U else 0) ∧ ∀ k : keys.Keys, p.sealed = k.«seal».isSome → GuardedAs P k
/-- The script returns a refusal, or names with the property Q and a plan that keeps the rules of the engine and has these guards. -/
def Planned {α : Type} (p : profile.Profile) (U : ℕ) (x : Result (Answer (α × seed_engine.program.Plan)))
    (Q : α × seed_engine.program.Plan → Prop := fun _ => True) : Prop :=
  ∃ r, x = .ok r ∧ ∀ a, r = .Ok a → RunOk a.2 ∧ FlowOk a.2 ∧ Guarded p U a.2 ∧ Q a
/-- **The four programs return** on valid terms. All holders guard key generation, and the signers a batch. The wires for carried blocks
have the counts that Join gives. -/
def Programs : Prop := Words64 → ∀ p t, Valid t → Planned p (everyone p) (Keygen.program p t) ∧ (Row p → ∀ S A : U32,
  (∀ count, Planned p S.val (Nonces.program p t S A count) ∧ Planned p S.val (Kits.program p t S A count)) ∧
  ∀ τ names, Attempts.Sized p names → Planned p S.val (Attempts.program p t S A τ (lists names.val)) fun a =>
    ∀ x ∈ a.1.slots.val.zipIdx, ∀ w ∈ (lists x.1.carried.val)[1]!,
      IsWire a.2 w.val .Bit ((Attempts.carries (lists names.val)).count true * placesIn p.cores 1 x.2))

/-! ## A holder -/
/-- The places hold one whole block for each carried part and, at a signer, one nonce for each attempt. -/
def Supplied (P : Party) (o : order.Order) (places : Slice Usize) : Prop := ∀ τ names, o.task = .Attempts τ names →
  let (p, items) := (P.share.group.profile, places.val.filterMap fun i => P.pool.items.val[i.val]?.map (·.item))
  Attempts.Sized p names.deref ∧ (∀ i ∈ places.val, i.val < P.pool.items.val.length) ∧ places.val.length < 2 ^ 16 ∧
  (∃ blocks, List.Forall₂ (Attempts.IsBlock (deg p.cores)) (Attempts.blocksIn items) blocks ∧ (∀ y ∈ blocks, Attempts.Whole p y) ∧
    blocks.length = (Attempts.carries (lists names.val)).count true) ∧
  (o.signers.val.testBit P.share.me.val → (Attempts.sharesIn items).length = names.val.length) ∧
  ∀ a ∈ Attempts.sharesIn items, a.length = 1280 ∧ ∀ x ∈ a, x < 2 ^ 17
/-- The keys and blinds of each release. -/
def secretsOf (P : Party) (S : ℕ) (vw : Bytes) (slot : ℕ) : Secrets :=
  secrets aes P.keys (digest "serac/release" (bytes P.share.group.kid.val ++ vw)) (keepers P.share S) slot

/-- The calls that change a holder. -/
inductive Call
  | salt (fresh : Array U8 64#usize) (b : Slice U8) | join (fresh : Array U8 48#usize) (b : Slice U8) | step (b : Slice U8)
  | verdict (b : Slice U8) | sign (A : Approval) (b : Slice U8) | abandon | discard | withdraw | admit (sets : Slice U32)
namespace Call
variable (P : Party)
def run : Call → Result Party
  | salt fresh b => (·.2) <$> Party.impl.salt P fresh b
  | join fresh b => (·.2) <$> Party.join P fresh b
  | step b => (·.2) <$> Party.step P b
  | verdict b => (·.2) <$> Party.verdict P b
  | sign A b => (·.2) <$> Party.sign P A b
  | abandon => Party.abandon P
  | discard => Party.discard P
  | withdraw => Party.withdraw P
  | admit sets => Party.admit_signers P sets
/-- The streams that the call reads hold enough good strings, and the counts have room. -/
def Wet : Call → Prop
  | join .. => P.used.1.val + 128 < 2 ^ 64
  | step b => ∀ w ∈ P.work, ¬ Dry aes P.keys (runOf w.1) b (Turned P.share w.1)
  | verdict b => ∀ w ∈ P.work, match w.1, w.2.task with
    | .Nonces B, .Nonces _ pool => ∀ x, nonces.Batch.finish B P.share b = .ok (.Ok x) →
        (holdNonces P w.2.signers.val pool (bytes x.1.val) x.2.val).isSome
    | .Kits B, _ => ∀ x, kits.Batch.finish B P.share b = .ok (.Ok x) → (holdKits P w.2.signers.val (bytes x.1.val) x.2.1.val x.2.2).isSome
    | _, _ => True
  | sign A b => P.used.2.val + 256 < 2 ^ 64 ∧ (Signing.signs P A (secretsOf aes P) (bytes b.val)).isSome
  | _ => True
end Call
/-- The states of a holder. -/
inductive Holder : Party → Prop
  | new share keys P : FitShare share → Either keys → Party.new share keys = .ok (.Ok P) → Holder P
  | call P (c : Call) P' : Holder P → c.Wet aes P → c.run P = .ok P' → Holder P'

/-- Once the reply to the top is taken, w₁ is the one that this reply gives. -/
def Topped (p : profile.Profile) (m : Memory Flying) : Prop :=
  ∀ a ∈ m.attempts, ∀ x ∈ a.flight, 0 < x.sent ∨ x.waits = false → x.view.w1 = (afterTop p x.view x.view.top).w1

/-- **A holder runs on,** and the names in each of its four lists stay apart, also if a batch comes again. A kit in flight is not read. -/
def RunsOn : Prop := Words64 → ∀ aes, Aes inferInstance aes → Aligns inferInstance →
  (∀ P, Holder aes P → FitParty P ∧ Topped P.share.group.profile (memory flying P.pool) ∧ DrawsSecrets P (secretsOf aes P) ∧
    (∀ c : Call, c.Wet aes P → ∃ P', c.run P = .ok P') ∧
    (∀ b s q o places fresh, admitted P b = .ok (s, q, o, places) →
      q.body.val.length < 2 ^ 32 ∧ ∃ at' : Slice Usize, nats at'.val = places ∧ Supplied P o at' ∧ ∃ x, begin P s q o at' fresh = .ok x) ∧
    (∃ r, Party.waits_for_verdict P = .ok r) ∧ ∀ w ∈ P.work, ∀ b, Flows aes P.share P.keys w.2 b w.1) ∧
  ∀ P, Holder aes P → Tidy P.share.me.val (memory id P.pool) (P.work.map (·.2))

/-! ## The coordinator -/
inductive Lead
  | lacks (attempts nonces : Usize) | ask | request (want : Want) (n : Usize) (m : Slice (alloc.vec.Vec U8)) | batch (m : Slice (alloc.vec.Vec U8))
  | passed (m : Slice (alloc.vec.Vec U8)) | fail | discard | begin (ctx M : Slice U8) | resume | round (m : Slice (alloc.vec.Vec U8))
  | look (ahead : Bool) | count (k : coordinator.Counts)
namespace Lead
variable (c : Coordinator)
def run : Lead → Result Coordinator
  | lacks a n => (·.2) <$> Coordinator.lacks c a n
  | ask => (·.2) <$> Coordinator.ask c
  | request want n m => (·.2) <$> Coordinator.request c want n m
  | batch m => (·.2) <$> Coordinator.batch c m
  | passed m => (·.2) <$> Coordinator.passed c m
  | fail => Coordinator.fail c
  | discard => Coordinator.discard c
  | begin ctx M => (·.2) <$> Coordinator.begin c ctx M
  | resume => (·.2) <$> Coordinator.resume c
  | round m => (·.2) <$> Coordinator.round c m
  | look ahead => .ok { c with look_ahead := ahead }
  | count k => .ok { c with counts := k }
/-- Lists and counts have room, and the streams of locks hold enough good strings. -/
def Wet (x : Lead) : Prop := Room (board c) ∧ match x with
  | lacks _ n => n.val < 2 ^ 30
  | round m => ((board c).round c (strings m.val)).isSome
  | _ => True
end Lead
inductive Leader : Coordinator → Prop
  | new g terms S c : FitGroup g → Coordinator.new g terms S = .ok (.Ok c) → Leader c
  | call c (x : Lead) c' : Leader c → x.Wet c → x.run c = .ok c' → Leader c'

/-- The relay holds a state of the engine's coordinator on a plain plan. After a batch of attempts it has the replies of the cut place. -/
def Relayed (p : profile.Profile) (w : coordinator.Work) : Prop := (∃ P x, Plain P ∧ Batch.Coordinates P w.relay x) ∧
  ∀ τ names, w.order.task = .Attempts τ names → ∃ L ∈ w.layout, let l := Attempts.carries (lists names.val)
    Attempts.Shaped p l L ∧ l.length / stages p = names.val.length ∧ (Relay.ended w.relay = .ok true → ∃ J listed,
      Relay.public_residues w.relay L.difference.2.1 = .ok J ∧ Relay.public_bits w.relay L.difference.2.2 = .ok listed ∧
      J.val.length = names.val.length * 1536 ∧ listed.val.length = (names.val.length * T p + 63) / 64)

/-- **The coordinator leads on.** The layout of each task returns, so does the relay, and a batch that has ended shows what passed reads. -/
def LeadsOn : Prop := Words64 → ∀ c, Leader c → FitCoordinator c ∧ Valid c.terms ∧ Tracked c (board c) ∧
  (∀ x : Lead, x.Wet c → ∃ c', x.run c = .ok c') ∧
  (∀ want n task (all : U32), 0 < n → (want = .Attempts → n ≤ 128) → ¬ (board c).cleared.Short c want n → (board c).cleared.Sets c n want task →
    all.val = everyone c.group.profile → ∃ x, Plans c all x task ∧ ∀ a, x = .ok a → n ≤ 1024 ∧ ∀ id, ∃ relay, Relay.new a.2 id = .ok relay) ∧
  ∀ w ∈ c.work, Relayed c.group.profile w ∧ (∀ m, ∃ a ended, Relay.round w.relay m = .ok a ∧ Relay.ended a.2 = .ok ended) ∧
    ∃ ended, Relay.ended w.relay = .ok ended ∧ (ended → ∃ seen, Sees c w seen)

/-! ## Key generation -/
/-- The keys fit, and those with the digest of the start are this holder's. Other keys would be a collision of the oracle. -/
def Keygen.Own (g : keygen.Keygen) (k : keys.Keys) : Prop := Either k ∧ (Seal.delta k = bytes g.keys.val → k.me = g.me)
/-- The streams of the round hold enough good strings. -/
def Keygen.Wet (g : keygen.Keygen) (k : keys.Keys) (b : Slice U8) : Prop :=
  ∀ r ∈ g.run, ¬ Dry aes k r b fun r₁ r₂ => ∃ y y', Keygen.Holds g y ∧ Keygen.work g.layout y r₁ = some (.ok y', r₂)
/-- The states of a holder that started on the keys k₀. In the sealed form these are the keys after the salt. -/
inductive Keygen.Maker (k₀ : keys.Keys) : keygen.Keygen → Prop
  | new p o h salt own a : Either k₀ → NunatakCores.FewKeys h → keygen.Keygen.new p (k₀, o, h) salt own = .ok (.Ok a) → Maker k₀ a.1
  | «sealed» p h fresh k a : Either k → NunatakCores.FewKeys h → keygen.Keygen.sealed p (k, h) fresh = .ok (.Ok a, k₀) → Maker k₀ a.1
  | step g k b a : Maker k₀ g → Own g k → Wet aes g k b → keygen.Keygen.step g k b = .ok (.Ok a) → Maker k₀ a.1
inductive Keygen.Hosted : keygen.Host → Prop
  | new p t setup h : Valid t → keygen.Host.new p t setup = .ok (.Ok h) → Hosted h
  | round h m a : Hosted h → keygen.Host.round h m = .ok a → Hosted a.2

/-- **Key generation goes on.** A share that finish or finish_sealed gives can start a party on the keys of the run, in the sealed form at each count and print. -/
def MakesOn : Prop := Words64 → ∀ aes, Aes inferInstance aes → Aligns inferInstance →
  (∀ k₀ g, Keygen.Maker aes k₀ g → ∃ y, Keygen.Holds g y ∧ (g.waiting = none ∨ g.run = none) ∧ (∀ w ∈ g.waiting, RunOk w.2) ∧ ∀ b,
    (∃ a, keygen.Keygen.finish g b = .ok a ∧ ∀ sh, a = .Ok sh → FitShare sh ∧ HasAdmitted sh k₀) ∧
    (∀ k held, Either k → ∃ a, keygen.Keygen.finish_sealed g k held b = .ok a ∧ ∀ sh, a = .Ok sh → FitShare sh ∧
      (bareKeys k = bareKeys k₀ → k.«seal».isSome = k₀.«seal».isSome → HasAdmitted sh k)) ∧
    (∀ k, Keygen.Own g k → Keygen.Wet aes g k b → ∃ a, keygen.Keygen.step g k b = .ok a) ∧ ∀ r ∈ g.run, Engaged aes r ∧
      (∃ a, pass (Keygen.made g.profile g.me.val g.layout) r b = .ok (some a)) ∧
      ∀ k, Keygen.Own g k → Keygen.Wet aes g k b → (∃ a, Keygen.round g.layout y r k b = .ok (some a)) ∧
        Hands aes k r b fun r₁ r₂ => ∃ y', Keygen.work g.layout y r₁ = some (.ok y', r₂)) ∧
  ∀ h, Keygen.Hosted h → Row h.profile ∧ Valid h.terms ∧ (∀ P ∈ h.plan, Plain P) ∧
    (∀ c ∈ h.relay, ∃ P x, Plain P ∧ Batch.Coordinates P c x) ∧ ∀ m, ∃ a, keygen.Host.round h m = .ok a

def Joined : Prop := Programs ∧ RunsOn ∧ LeadsOn ∧ MakesOn

end Refine.Serac
