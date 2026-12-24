import Refine.Yedoma.Statement.Party
import Refine.Yedoma.Statement.BatchSafe
import Refine.Yedoma.Statement.Rules
/-! # No message makes a holder panic, and its runs are those of the model -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Keys)
open Refine.SeedEngine (Matches Words64 Either)
open Common (Bytes)
variable [X : Engine] (E : Sight)

/-- The run in work stands against the plan of its script. It waits for a reply, or for the MACs of approval in a profile with such a
round. Its attempts are held and have left ready, and its gates are held and not free. -/
structure Flight.Good (h : Holder) (f : Flight) : Prop where
  run : ∃ x, E.Runs f.run x ∧ f.script.Good E x.net ∧ x.net.terms = h.keys.terms ∧ x.done = f.script.done ∧
    if f.asks then x.stage = .ready else x.stage ≠ .joined
  script : f.script.p = h.p ∧ f.script.tries.length = f.request.attempts.length ∧ f.script.gates = f.request.gates.length
  sets : f.request.approvers.val < 2 ^ h.p.n ∧ (f.asks → h.p.approval)
  items : (∀ y ∈ f.request.attempts, ∃ a ∈ h.pool.attempts, a.name = y ∧ a.started) ∧
    ∀ g ∈ f.request.gates, ∃ x ∈ h.pool.gates, x.name = g ∧ x.state ≠ .free
/-- **The invariant of a holder.** It holds at most 4,351 parts, gates and attempts in all. -/
structure Holder.Good (h : Holder) : Prop where
  fixed : h.Fixed
  pool : h.pool.Sound h.p ∧ h.pool.broken = false ∧ h.pool.size + (if h.work.isSome then 256 else 0) ≤ min (256 * h.joined.1) 4351
  joined : h.joined.1 ≤ 2 ^ 32 ∧ h.joined.2 ≤ 64 * h.joined.1
  work : ∀ w ∈ h.work, w.order.Formed ∧ h.pool.Locks w.order.carried ∧ ∃ b ∈ w.batch, b.Good E h.p w.order
  flight : ∀ f ∈ h.flight, f.Good E h

/-- What a call needs beyond the laws: the caller bounds the batches that a holder joins. -/
def Ask.Fair (h : Holder) : Ask → Prop
  | .join _ => h.joined.1 < 2 ^ 32
  | _ => True

/-- **Under the laws, each step returns on all bytes and keeps the invariant.** -/
def PartyReturns : Prop := ∀ [Engine] E, Laws E →
  (∀ s k, s.Formed → Either k → ∀ h ∈ (Holder.new s k).toOption, h.Good E) ∧
  ∀ h : Holder, h.Good E → h.waits ≠ none ∧ ∀ x : Ask, x.Fair h → ∃ a ∈ x.move h, a.2.Good E

/-- The states of the code and of the specification after new and any fair calls. -/
inductive Reached : party.Party → Holder → Prop
  | new {x s k c h} : IsShare x s → Either k → party.Party.new x k = .ok (.Ok c) → Holder.new s k = .ok h → Reached c h
  | call {c h x o c' a} : Reached c h → Ask.Fair h x → x.call c = .ok (o, c') → x.move h = some a → Reached c' a.2
/-- **A holder.** After new and any fair calls, no call panics on any bytes, and its answer and next state are those of the step. -/
def PartyRuns : Prop := Words64 → ∀ [Engine] E, Laws E → ∀ c h, Reached c h → IsHolder c h ∧
  (∀ x : Ask, x.Fair h → ∃ a ∈ x.move h, x.call c ⦃ o c' => Matches (bytes ·.val = ·) o a.1 ∧ IsHolder c' a.2 ⦄) ∧
  (∃ w ∈ h.waits, party.Party.waits_for_verdict c ⦃ b => b = w ⦄) ∧ party.Party.held_bytes c ⦃ n => n.val = h.pool.bits / 8 ⦄

/-! ## The start of a run in the model -/
open _root_.ExactSeeds (RunReq BatchReq)
open _root_.ExactSeeds.Protocol (State MayStart MayJoin Local)
/-- The members of a set among N holders. -/
def among (N : ℕ) (U : U32) : Finset (Fin N) := Finset.univ.filter (U.val.testBit ·.val)
/-- The batch of the model that made the item y has the sets of its origin. A fixed online set of all preparers is not named. -/
def Origin.Made (p : Profile) {τ : Type} (st : State p.n τ) (x : Origin) (y : ℕ × ℕ) : Prop :=
  st.From y (among p.n x.preparers) (if p.fixed then some (among p.n (if p.t < p.m then x.online else x.preparers)) else none)
/-- The same, and a fixed online set among more preparers is named. -/
def Origin.From (p : Profile) {τ : Type} (st : State p.n τ) (x : Origin) (y : ℕ × ℕ) : Prop :=
  x.Made p st y ∧ (p.fixed → p.t < p.m → x.online ≠ 0#u32)
/-- **A Start that passes the tests is one that MayStart admits**, on a pool as the close of the earlier run leaves it. The code knows a message by μ and
its digest: msg gives the message of the model for these. A kept approval is a token of the model. -/
def StartsAsModel : Prop := ∀ (p : Profile) (τ : Type) (st : State p.n τ) (i : Fin p.n) (ν : Naming) (b n : ℕ) (P : Pool)
    (msg : Tag → Tag → Bytes) (kid tr : Tag) (a : Option Approval) approved bytes r places locks,
  p.Valid → P.Sound p → (∀ x ∈ P.attempts, x.started = false) → (∀ x ∈ P.gates, x.state = .free) → ν.Reads b n P (st.party i) →
  (∀ x ∈ P.attempts, x.low.origin.From p st (ν.attempt x.name)) → (∀ x ∈ P.gates, x.item.origin.From p st (ν.item .gate x.name)) →
  (∀ y ∈ a, y.kid = kid → msg y.mu y.message ∈ (st.party i).approves) →
  (∀ y ∈ approved, p.approval ∧ (msg y.2.mu y.2.message, among p.n y.2.online, among p.n y.2.approvers) ∈ (st.party i).tokens) →
  readStart p i.val P approved bytes = .ok (r, places, locks) → Approves kid tr i.val a r →
  MayStart p.model st i ⟨msg r.mu r.message, among p.n r.online, among p.n r.approvers, r.attempts.map ν.attempt,
    r.gates.map (ν.item .gate), r.approved.isSome⟩

/-- **A request that passes the tests is one that MayJoin admits**, once the attempts of its carried parts are closed. -/
def JoinsAsModel : Prop := ∀ (p : Profile) (τ : Type) (st : State p.n τ) (i : Fin p.n) (ν : Naming) (b n : ℕ) (P : Pool) (L : Local p.n)
    (k : keys.Keys) admitted salt bytes q o places (r : BatchReq p.n),
  p.Valid → p.Fits k.terms → k.me.val = i.val → P.Sound p → ν.Reads b n P L → admit p k admitted salt P bytes = .ok (q, o, places) →
  ν.Asks b P o r → r.prep = among p.n q.preparers →
  r.online = (if p.fixed then some (among p.n (if p.t < p.m then o.online else q.preparers)) else none) →
  st.party i = L.close p.model (ν.those P fun a => ∃ c ∈ o.carried, c.1 = a.kept) → L.joined b = none →
  (∀ x ∈ P.parts, x.item.origin.Made p st (ν.part x)) → MayJoin p.model st i b r
/-- Each sound pool is read by some memory of the model. -/
def Readable : Prop := ∀ p (P : Pool), P.Sound p → ∀ N b n, ∃ (ν : Naming) (L : Local N), ν.Reads b n P L

/-- **The round of approval.** A holder keeps an approval only on the sum of the MACs of all other approvers on the name of the run. -/
def ApprovesOnMacs : Prop := ∀ [Engine] (h : Holder) (x : Ask), ∀ a ∈ x.move h, ∀ y ∈ a.2.approved, h.approved = some y ∨
  ∃ f ∈ h.flight, f.asks ∧ y = (f.name, f.request) ∧ ∃ c m, x = .sign c m ∧ bytes m.val = le 1 1 ++ macsTo h.keys f.name f.request.approvers

/-- The count of sealed keys, or nothing. -/
def countOf (k : keys.Keys) : Option ℕ := k.«seal».map (·.drawn.val)
/-- **The sealed form at a holder.** Its keys are sealed just if its profile is. Under a sealed profile it joins a batch only if the guards
are all holders or a set from the last list that its caller gave, and no other call changes this list. Each salt that it gives takes the
present count of its keys, which then rises by one, and no other step changes the keys. Start tests no list: the guards of a run are the online
set of its request, and items stay when a set leaves the list. -/
def SealedHolder : Prop := ∀ [Engine] (h : Holder), h.Fixed → h.p.Kind h.keys ∧ ∀ x : Ask, ∀ a ∈ x.move h,
  (∀ b out, x = .join b → a.1 = .ok out → h.p.Sealed → ∃ q o, readRequest (bytes b.val) = .ok q ∧
    Order.decode h.p q.preparers (bytes q.body.val) = .ok o ∧ let U := guardsOf o.online q.preparers
      U = word32 (2 ^ h.p.n - 1) ∨ U ∈ h.guards) ∧
  (a.2.guards = match x with | .admits l => l.val | _ => h.guards) ∧
  match x, a.1 with
  | .salt fresh _, .ok out => countOf a.2.keys = (countOf h.keys).map (· + 1) ∧ ∀ s ∈ h.keys.«seal»,
      out = SeedEngine.Seal.saltAt h.keys s (bytes h.G.kid.val) (bytes h.share.setup.val) (bytes fresh.val)
  | _, _ => a.2.keys = h.keys

/-- **On plain keys no salt comes twice in a row.** A salt that a holder gives becomes its last one, on plain keys it differs from the one
before, and no other step changes the last salt. A new holder has none. -/
def FreshSalts : Prop := ∀ [Engine] (h : Holder) (x : Ask), ∀ a ∈ x.move h, match x, a.1 with
  | .salt _ _, .ok out => a.2.last.map (bytes ·.val) = some out ∧ (h.keys.«seal» = none → a.2.last ≠ h.last)
  | _, _ => a.2.last = h.last

/-! ## What holds after any calls -/
/-- The batch named T online parties, if the profile asks for it. -/
def Origin.Names (p : Profile) (x : Origin) : Prop := p.fixed → p.t < p.m → card x.online = p.t
/-- These facts have the batch, indexes and slots of the low part and the F of this attempt. -/
def Facts.Of (y : Facts) (x : Pool.Attempt) : Prop :=
  y.rid = x.low.origin.rid ∧ y.index[0]! = x.low.origin.index ∧ y.index[2]! = x.fresh.origin.index ∧ y.bits[0]! = x.low.near.slot ∧
    y.bits[2]! = x.fresh.near.slot ∧ y.long.2 = x.fresh.new.slot
/-- The run has the name of its request, and its program is one on the sets, μ and gates of this request, at a view of the model. Each
attempt that has left ready stands in the request at the place of its facts. -/
structure Flight.Tied (h : Holder) (f : Flight) : Prop where
  «name» : f.name = tagOf (f.request.runName h.G.kid h.keys.name)
  script : f.script.p = h.p ∧ f.script.online = f.request.online ∧ f.script.mu = bytes f.request.mu.val ∧
    f.script.gates = f.request.gates.length
  view : ∃ facts v, Sign.Viewed h.G.t f.request.approvers facts f.script v ∧
    ∀ x ∈ h.pool.attempts, x.started → ∃ i : ℕ, f.request.attempts[i]? = some x.name ∧ ∃ y ∈ facts[i]?, y.Of x
/-- The bound on hints is 55, attempts and gates name their online sets, an attempt that has left ready belongs to the run in work,
and a kept approval has the name of its request. -/
structure Holder.Tied (h : Holder) : Prop where
  limits : h.limits.hints.val = 55
  named : (∀ x ∈ h.pool.attempts, x.low.origin.Names h.p) ∧ ∀ x ∈ h.pool.gates, x.item.origin.Names h.p
  started : ∀ x ∈ h.pool.attempts, x.started → ∃ f ∈ h.flight, x.name ∈ f.request.attempts
  work : ∀ w ∈ h.work, ∃ U, Order.Sets h.p U w.order.online
  approved : ∀ y ∈ h.approved, h.p.approval ∧ y.1 = tagOf (y.2.runName h.G.kid h.keys.name)
  flight : ∀ f ∈ h.flight, f.Tied h
/-- **After new and any fair calls, the runs of a holder are those of the model.** Both invariants hold. The run in work stands at the
step of the model's schedule. A Start that passes the tests, after the close that precedes them, is one that MayStart admits in each
state of the model that reads the pool, the sets of its items, the caller's approval and the kept approval. -/
def HeldAsModel : Prop := ∀ [Engine] E, Laws E → ∀ c h, Reached c h → h.Good E ∧ h.Tied ∧
  (∀ f ∈ h.flight, ∃ facts v, Sign.Viewed h.G.t f.request.approvers facts f.script v ∧ ∀ r : RunReq f.script.p.model.N, r.attempts.length = f.request.attempts.length →
    r.gates.length = f.request.gates.length → ExactSeeds.step f.script.p.model r (f.script.shiftsOf h.G.t) v = f.script.stepOf) ∧
  ∀ (τ : Type) (st : State h.p.n τ) (i : Fin h.p.n) (ν : Naming) (b n : ℕ) (msg : Tag → Tag → Bytes) (a : Option Approval) bytes r places locks,
    i.val = h.me → let P := h.close.pool
    ν.Reads b n P (st.party i) → (∀ x ∈ P.attempts, x.low.origin.Made h.p st (ν.attempt x.name)) →
    (∀ x ∈ P.gates, x.item.origin.Made h.p st (ν.item .gate x.name)) →
    (∀ y ∈ a, y.kid = h.G.kid → msg y.mu y.message ∈ (st.party i).approves) →
    (∀ y ∈ h.approved, (msg y.2.mu y.2.message, among h.p.n y.2.online, among h.p.n y.2.approvers) ∈ (st.party i).tokens) →
    readStart h.p h.me P h.approved bytes = .ok (r, places, locks) → Approves h.G.kid (tagOf h.G.tr) h.me a r →
    MayStart h.p.model st i ⟨msg r.mu r.message, among h.p.n r.online, among h.p.n r.approvers, r.attempts.map ν.attempt,
      r.gates.map (ν.item .gate), r.approved.isSome⟩

end Refine.Yedoma
