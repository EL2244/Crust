import Refine.Frazil.Statement.Chained
import Refine.Frazil.Statement.Coordinator
import Refine.Frazil.Statement.Keygen
import Refine.Frazil.Statement.Layout
import Refine.Frazil.Statement.Party
import Refine.SeedEngine.Statement.Program
import Refine.SeedEngine.Statement.Relay
/-! # Batches return on all bytes

The other files take the calls of the engine and of a batch as they return. Here the states are those that calls reach from the start,
on any bytes, by steps that find their strings. In these states the premises on shapes and rounds hold, and each call that changes a
state returns unless a stream holds too few good strings. Holder.Starts, Holder.Late, Desk.Fields and Desk.Entries cover the calls left out here that only
read. -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Share)
open frazil.party (Party)
open frazil.coordinator (Coordinator)
open seed_engine.keys (Keys)
open seed_engine.run (Run)
open Refine.SeedEngine.Batch (Aligns Reached Runs RunOk FlowOk Plain Coordinates preparers)
open Refine.SeedEngine.Batch.Build (Binds)
open Refine.Frazil.Batch Refine.Frazil.Holder
/-- The eleven rows of specs/frazil.md off the robust form, with their options: late approval, guards and levers. -/
structure Eleven (p : Profile) : Prop extends Loose p where
  all : p.seeds = .All
  flat : ¬ Spreads p
  loosely : p.firm = false
/-- The rows on all sets whose check does not fold on slots: the eleven rows with their options, and the rows of the robust form. -/
structure OnAllSets (p : Profile) : Prop extends Loose p where
  all : p.seeds = .All
  flat : ¬ Spreads p
/-- The profile is such a row, or no row. -/
def Covered (p : Profile) : Prop := Frazil.Tabled p → OnAllSets p
variable [X : Ext] (aes : Cipher)

/-! ## A batch -/
section
variable (sh : Share) (k : Keys)
/-- The streams of the engine hold enough good strings for the reply b. -/
def WetReply (B : batch.Batch) (b : Slice U8) : Prop := ∀ x, Reached aes x → Runs B.run x → x.take aes k (bytes b.val) ≠ .error .dry
/-- They also do so for the message that follows the work of the party. -/
def Wet (B : batch.Batch) (b : Slice U8) : Prop := WetReply aes k B b ∧ ∀ r d y, Run.take B.run k b = .ok (.Ok (), r) →
  (if r.done.val = 0 then (ofBatch aes k (bytes r.rid.val)).Drew sh.group.profile B.order d else d = B.drawn) →
  Reached aes y → Runs (worked sh B d r).run y → y.send aes k ≠ .error .dry
/-- The states after start and after each step that is not refused and finds its strings. -/
inductive Reaches : batch.Batch → Prop
  | start s (q : seed_engine.name.Request) held o without B out : batch.Batch.start sh k s (q, held) o without = .ok (.Ok (B, out)) → Reaches B
  | step B b out B' : Reaches B → Wet aes sh k B b → batch.Batch.step B sh (k, k) b = .ok (.Ok out, B') → Reaches B'
end

/-- A plan on the terms t in which all holders prepare, with no outsider and no link, the rules of a batch, and a row in a checked ring
for each place with a form. It has the guards U if the key is sealed. -/
def Ruled (p : Profile) (t : seed_engine.keys.Terms) (U : ℕ) (G : seed_engine.program.Plan) : Prop :=
  G.terms = t ∧ preparers G = everyone p ∧ G.parties.outsiders.val = 0 ∧ G.link = none ∧ RunOk G ∧ FlowOk G ∧ Binds G ∧
    G.seals.map (fun S => (S.guards.val, S.lean)) = if Guarded p then some (U, false) else none
/-- Each given wire is known to no holder, and the layout names it. Keys, masks and gaps stand from the start. -/
def Named (L : batch.Layout) (G : seed_engine.program.Plan) : Prop := ∀ w < G.nodes.val.length, let x := SeedEngine.Batch.node G w
  x.op = .Given → x.known.val = 0 ∧ ((∃ l ∈ L.nonces.val, w = l.x.val ∨ (w = l.key.val ∨ w = l.minus.val) ∧ x.ready.val = 0) ∨
    (∃ l ∈ L.kits.val, w = l.covered.val) ∨ ∃ g ∈ L.gammas.val, w = g.1.val ∧ x.ready.val = 0)
/-- **The layout returns** on all set-ups and orders. A plan that it gives is ruled, has the given wires, the lifts and the opened bits of adders of the layout and no other given wire,
and has the nonces due by the last round. -/
def Plans : Prop := Words64 → ∀ p t o without, Eleven p → batch.Layout.new p t o without ⦃ r => ∀ L G, r = .Ok (L, G) →
  Serves t p ∧ Admits p o ∧ Ruled p t (guardsOf p 0) G ∧ Laid p o L G ∧ Named L G ∧ ∀ l ∈ L.nonces.val, (node G l.x.val).ready.val ≤ G.rounds.val.length ⦄
/-- Each given wire is known to no holder, and is one that key generation gives in the round after which it stands. -/
def KeyNamed (p : Profile) (l : keygen.Layout) (G : seed_engine.program.Plan) : Prop := ∀ w < G.nodes.val.length,
  let x := SeedEngine.Batch.node G w; x.op = .Given → x.known.val = 0 ∧ w ∈ (Keygen.gives p l x.ready.val).map (·.1.val)
/-- **The script of key generation returns,** and its plan is ruled, has no other given wire, and has 15 rounds or more. -/
def KeyPlans : Prop := Words64 → ∀ p t, Covered p → Keygen.plannedOn p t ⦃ r => ∀ G l, r = .Ok (G, l) →
  Ruled p t (everyone p) G ∧ KeyNamed p l G ∧ 15 ≤ G.rounds.val.length ⦄

/-- **The engine takes the programs** of key generation and of each batch that the profile admits, if the signers are named where the profile
asks for them. -/
def Accepts : Prop := Words64 → ∀ p t, Serves t p → (OnAllSets p → ∃ x, Keygen.plannedOn p t = .ok (.Ok x)) ∧
  (Eleven p → (Naming p → namedSet p ≠ 0) → ∀ o without, Admits p o → ∃ x, batch.Layout.new p t o without = .ok (.Ok x))

/-- **The premises on shapes hold,** and start, step and finish return on all bytes, on plain keys and on sealed ones. -/
def Flows : Prop := ∀ aes, Real X aes → Aligns X.toSeedEngine → ∀ sh k, ShareOn Eleven sh → Either k → MadeOn sh k → let p := sh.group.profile
  (∀ s q held o without, ∃ x, batch.Batch.start sh k s (q, held) o without = .ok x) ∧ ∀ B (b : Slice U8), Reaches aes sh k B → Admits p B.order ∧
    (∀ r, WetReply aes k B b → Run.take B.run k b = .ok (.Ok (), r) → Laid p B.order B.layout r.plan ∧ Took p B.order B.layout r ∧
      (r.done.val ≠ 0 → Drawn p k.me.val B) ∧ B.x.val.val.length < 2 ^ 30) ∧
    (∀ g r, Run.finish B.run b = .ok (.Ok g, r) →
      Batch.Shaped p B.order B.layout ∧ Passed p B.order B.layout r ∧ Drawn p k.me.val B ∧ Batch.Formed p B) ∧
    (Wet aes sh k B b → ∃ x, batch.Batch.step B sh (k, k) b = .ok x) ∧
    batch.Batch.finish B sh b ⦃ x => ∀ m, x = .Ok m → FitMade p sh.me.val m ⦄

/-! ## A holder -/
/-- The holder fits one of the eleven rows and plain or sealed keys on all sets, and its batch in work is in a state that is reached. -/
def Running (P : Party) : Prop := FitParty P ∧ SignerOn Eleven Either P.signer ∧ ∀ B ∈ P.work, Reaches aes P.signer.share P.signer.keys B

/-- **A holder runs on.** From new on all calls that change its state return on all bytes and keep Running, unless a stream holds too few good strings or
the count of attempts reaches 2^64 - 128. -/
def RunsOn : Prop := ∀ aes, Real X aes → Aligns X.toSeedEngine →
  (∀ sh k, ShareOn Eleven sh → Either k → Party.new sh k ⦃ r => ∀ P, r = .Ok P → Running aes P ⦄) ∧
  ∀ P, Running aes P → let s := P.signer
    Party.abandon P ⦃ Running aes ⦄ ∧ Party.discard P ⦃ Running aes ⦄ ∧ Party.withdraw P ⦃ Running aes ⦄ ∧
    (∀ sets, Party.admit P sets ⦃ Running aes ⦄) ∧
    (∀ d, Party.decline P d ⦃ _ P' => Running aes P' ⦄ ∧ ∀ A, Party.approve P A d ⦃ _ P' => Running aes P' ⦄) ∧
    (∃ r, Party.waits_for_verdict P = .ok r) ∧ ∀ b : Slice U8,
    (∀ fresh, Party.impl.salt P fresh b ⦃ _ P' => Running aes P' ⦄) ∧
    (P.used.val + 128 < 2 ^ 64 → Party.join P b ⦃ _ P' => Running aes P' ⦄) ∧
    ((∀ B ∈ P.work, Wet aes s.share s.keys B b) → Party.step P b ⦃ _ P' => Running aes P' ⦄) ∧
    (∀ fresh, (∀ B ∈ P.work, ∀ m, batch.Batch.finish B s.share b = .ok (.Ok m) → (committed aes s m (bytes fresh.val)).isSome) →
      Party.verdict P fresh b ⦃ _ P' => Running aes P' ⦄) ∧
    Party.take P b ⦃ _ P' => Running aes P' ⦄ ∧
    (∀ A, ((memory P).sign aes s A (bytes b.val)).isSome → Party.sign P A b ⦃ _ P' => Running aes P' ⦄) ∧
    ∀ A, ((memory P).announce aes s A (bytes b.val)).isSome → Party.announce P A b ⦃ _ P' => Running aes P' ⦄

/-! ## The coordinator -/
/-- The coordinator holds the board b under one of the eleven rows, and its relay holds a state of the engine's coordinator on the plan of the order. -/
def Leading (c : Coordinator) (b : Desk.Board) : Prop := (Desk.At c b ∧ Eleven c.group.profile) ∧ ∀ w ∈ b.work, ∃ G x,
  batch.plan c.group.profile c.terms w.2 = .ok (.Ok G) ∧ Plain G ∧ Coordinates G w.1 x
/-- The same holds after a call, on the same group and terms. -/
def Leads (c c' : Coordinator) : Prop := c'.group = c.group ∧ c'.terms = c.terms ∧ ∃ b, Leading c' b

/-- **The coordinator leads on.** From new or for_named on all calls that change its state return on all bytes and keep Leading, while counts stay under 2^63 and lists and
debts under 2^32, unless a stream holds too few good strings in a round. -/
def LeadsOn : Prop := ∀ aes, Real X aes →
  (∀ g t s, GroupOn Eleven g → Coordinator.new g t s ⦃ r => ∀ c, r = .Ok c → c.group = g ∧ ∃ b, Leading c b ⦄ ∧
    ∀ S, Coordinator.for_named g t s S ⦃ r => ∀ c, r = .Ok c →
      c.group = { g with profile := { g.profile with guards := .Signers S } } ∧ ∃ b, Leading c b ⦄) ∧
  ∀ c b, Leading c b → Desk.Small b →
    Coordinator.ask c ⦃ _ c' => Leads c c' ⦄ ∧ Coordinator.fail c ⦃ Leads c ⦄ ∧ Coordinator.discard c ⦃ Leads c ⦄ ∧
    Coordinator.abandon c ⦃ Leads c ⦄ ∧ Coordinator.resume c ⦃ _ c' => Leads c c' ⦄ ∧
    (∀ s, Coordinator.reschedule c s ⦃ _ c' => Leads c c' ⦄) ∧
    (∀ on, coordinator.levers.Coordinator.index_first c on ⦃ _ c' => Leads c c' ⦄) ∧ (∀ S ctx M, Coordinator.begin c S ctx M ⦃ _ c' => Leads c c' ⦄) ∧
    ∀ m : Desk.Messages, (∀ o, Coordinator.request c o m ⦃ _ c' => Leads c c' ⦄) ∧ Coordinator.batch c m ⦃ _ c' => Leads c c' ⦄ ∧
      Coordinator.committed c m ⦃ _ c' => Leads c c' ⦄ ∧
      ((b.round c.group (owned m.val)).isSome → Coordinator.round c m ⦃ _ c' => Leads c c' ⦄)

/-! ## Key generation -/
section
variable (k : Keys)
/-- The streams hold enough good strings for the reply b, and for the message that follows the work of the holder. -/
def KeyWet (K : keygen.Keygen) (b : Slice U8) : Prop := ∀ r₀ ∈ K.run, (∀ x, Reached aes x → Runs r₀ x → x.take aes k (bytes b.val) ≠ .error .dry) ∧
  ∀ r σ h z y, Run.take r₀ k b = .ok (.Ok (), r) → Keygen.Before aes K k r σ h → Keygen.between σ K.profile K.layout r h = .ok z →
    Reached aes y → Runs z.2 y → y.send aes k ≠ .error .dry
/-- The states of a holder that starts by new, firm or sealed and calls with the keys k, after steps that find their strings. -/
inductive Makes : keygen.Keygen → Prop
  | new p kems fresh K out : Covered p → keygen.Keygen.new p k kems fresh = .ok (.Ok (K, out)) → Makes K
  | firm fresh K out : keygen.Keygen.firm k fresh = .ok (.Ok (K, out)) → Makes K
  | sealed p k₀ kems fresh K out : Covered p → Either k₀ → keygen.Keygen.sealed p k₀ kems fresh = .ok (.Ok (K, out), k) → Makes K
  | step K b r K' : Makes K → KeyWet aes k K b → keygen.Keygen.step K k b = .ok (r, K') → Makes K'
end
/-- The states of the coordinator. -/
inductive Hosted : keygen.Host → Prop
  | new p t setup H : Covered p → keygen.Host.new p t setup = .ok (.Ok H) → Hosted H
  | round H m r H' : Hosted H → keygen.Host.round H m = .ok (r, H') → Hosted H'

/-- **Key generation runs on.** The script returns, the premises on shapes hold in each state that is reached, and all calls
return on all bytes unless a stream holds too few good strings. -/
def MakesOn : Prop := ∀ aes, Real X aes → Aligns X.toSeedEngine → (∀ p t, Covered p → ∃ x, Keygen.plannedOn p t = .ok x) ∧
  (∀ k, Either k → (∀ fresh, (∀ p kems, Covered p → Keygen.Capped kems →
        (∃ x, keygen.Keygen.new p k kems fresh = .ok x) ∧ ∃ x, keygen.Keygen.sealed p k kems fresh = .ok x) ∧
      ∃ x, keygen.Keygen.firm k fresh = .ok x) ∧
    ∀ K (b : Slice U8), Makes aes k K → (Keygen.FitsOn OnAllSets K ∧ Keygen.Same K k ∧ Serves k.terms K.profile) ∧
    (∀ r₀ ∈ K.run, ∀ r, KeyWet aes k K b → Run.take r₀ k b = .ok (.Ok (), r) →
      Keygen.Serves K.profile K.layout r ∧ ∃ σ h, Keygen.Before aes K k r σ h) ∧
    (∀ r₀ ∈ K.run, ∀ g r, Run.finish r₀ b = .ok (.Ok g, r) →
      Keygen.Ends K.layout r ∧ ∃ w ∈ K.work, ∃ σ h, ∃ d ≥ 3, Keygen.Holds σ K.profile d w h) ∧
    (KeyWet aes k K b → ∃ x, keygen.Keygen.step K k b = .ok x) ∧ (∀ fresh, ∃ x, keygen.Keygen.finish K k b fresh = .ok x) ∧
    ∃ x, keygen.Keygen.waits_for_verdict K = .ok x) ∧
  (∀ p t setup, Covered p → ∃ x, keygen.Host.new p t setup = .ok x) ∧ ∀ H, Hosted H → (∀ m, ∃ x, keygen.Host.round H m = .ok x) ∧
    (∃ x, keygen.Host.group H = .ok x) ∧ ∀ v ∈ H.relay, seed_engine.relay.Relay.ended v = .ok true →
      Keygen.HasRho v.publics.val H.layout ∧ Keygen.HasT v.publics.val H.layout

/-! ## The machines of the engine -/
/-- The run holds a state that the engine's machine reaches. -/
def Engaged (r : Run) : Prop := ∃ x, Reached aes x ∧ Runs r x
/-- The run of a holder is on the plan of the script for its profile, the terms of its keys and its order. The profile of a batch is that of a
body, which may name the signers. -/
def Scripted (k : Keys) : Prop :=
  (∀ sh B, ShareOn Eleven sh → MadeOn sh k → Reaches aes sh k B → ∃ body x w, asked sh.group.profile body = .ok x ∧
    batch.Layout.new x.1 k.terms B.order w = .ok (.Ok (B.layout, B.run.plan))) ∧
  ∀ K, Makes aes k K → (∀ y ∈ K.waiting, Keygen.plannedOn K.profile k.terms = .ok (.Ok (y.2, K.layout))) ∧
    ∀ r ∈ K.run, Keygen.plannedOn K.profile k.terms = .ok (.Ok (r.plan, K.layout))
/-- **Runs and relays hold states of the engine's machines,** before a reply, after it and after the work that follows it. So the claims
of Refine.SeedEngine give their messages and refusals, those of take and send where the streams hold enough good strings. The states are
also those of Chained, on such runs, unless key generation has ended. After its work a holder has given each wire that is due. Runs,
and the relay of key generation, are on the plans of the scripts. -/
def Follows : Prop := ∀ aes, Real X aes → Aligns X.toSeedEngine → (∀ k, Either k → Scripted aes k) ∧ (∀ k, Either k →
  (∀ sh B, ShareOn Eleven sh → MadeOn sh k → Reaches aes sh k B → Engaged aes B.run ∧ (∃ past, Chained.Reaches sh k B past ∧ ∀ x ∈ past, Engaged aes x) ∧
    ∀ b r, WetReply aes k B b → Run.take B.run k b = .ok (.Ok (), r) →
      Engaged aes r ∧ ∀ d, ¬ Refuses B.layout r → ∃ y, Reached aes y ∧ Runs (worked sh B d r).run y ∧ y.Complete) ∧
  ∀ K, Makes aes k K → (∀ y ∈ K.waiting, RunOk y.2 ∧ FlowOk y.2) ∧
    (K.waiting = none ∧ K.run = none ∨ ∃ past, Chained.Goes K.profile k K past ∧ ∀ x ∈ past, Engaged aes x) ∧
    ∀ r₀ ∈ K.run, Engaged aes r₀ ∧ ∀ b r, KeyWet aes k K b → Run.take r₀ k b = .ok (.Ok (), r) → Engaged aes r ∧
      ∀ σ h z, Keygen.Before aes K k r σ h → Keygen.between σ K.profile K.layout r h = .ok z →
        ∃ y, Reached aes y ∧ Runs z.2 y ∧ y.Complete) ∧
  ∀ H, Hosted H → let Planned G := Keygen.plannedOn H.profile H.terms = .ok (.Ok (G, H.layout)) ∧ Plain G
    OnAllSets H.profile ∧ Serves H.terms H.profile ∧ (∀ G ∈ H.plan, Planned G) ∧ ∀ v ∈ H.relay, ∃ G x, Planned G ∧ Coordinates G v x

/-- **The states are entered.** Under each of the eleven rows, as it is stored, a holder starts, on sealed keys if the profile is sealed. Each admitted
order starts a batch that takes a reply to Join, which finds its strings and shows no odd square. A coordinator from new (from for_named, if batches
name their signers) and request, on the terms of these keys, leads and relays on the plan of this run. Under these rows and those of the robust form a holder of
key generation joins its run, and its coordinator holds a plan. -/
def Entered : Prop := ∀ aes, Real X aes → Aligns X.toSeedEngine → ∀ p,
  (Eleven p → namedSet p = 0 → ∀ o, Admits p o → ∃ sh k B, ShareOn Eleven sh ∧ Either k ∧ MadeOn sh k ∧ sh.group.profile = p ∧ B.order = o ∧
    (∃ P, Party.new sh k = .ok (.Ok P)) ∧ Reaches aes sh k B ∧
    (∃ (b : Slice U8) (r : Run), WetReply aes k B b ∧ Run.take B.run k b = .ok (.Ok (), r) ∧ r.done.val = 0 ∧ ¬ Refuses B.layout r) ∧
    ∃ s S c₀ m out c b R, (if Naming p then Coordinator.for_named sh.group k.terms s S else Coordinator.new sh.group k.terms s) = .ok (.Ok c₀) ∧
      Coordinator.request c₀ o m = .ok (.Ok out, c) ∧ Leading c b ∧ Desk.Small b ∧ c.group = c₀.group ∧ c.terms = k.terms ∧
      b.work = some (R, o) ∧ R.plan = B.run.plan) ∧
  (OnAllSets p → namedSet p = 0 → (∃ k K, Either k ∧ Makes aes k K ∧ K.profile = p ∧ K.run.isSome) ∧ ∃ H, Hosted H ∧ H.profile = p ∧ H.plan.isSome)

end Refine.Frazil.Joined
