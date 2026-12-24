import Refine.Yedoma.Statement.Books
import Refine.Yedoma.Statement.Batch
import Refine.Yedoma.Statement.Rounds
/-! # The coordinator

Sections 6 and 7 of specs/yedoma.md from the coordinator's side: its calls as steps on the books, the batch in work and the run
in work. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Terms Abort)
open Refine.SeedEngine (Matches Words64 requestBytes)
open Refine.Mldsa (used assembleOn centre1 IsPublicOn)
open Fips204 (ml65 real verifyMu)
open Common (Bytes)
open Sign (Script)
variable [X : Engine]

/-- A run in work: its request and name, the names of its parts K, its program and relay, whether it waits for the MACs of approval, and
the gates that it has spent. -/
structure Live where
  (request : Request) («name» : Tag) (kept : List Name) (script : Script) (relay : X.Relay) (asks : Bool) (spent : U32)
structure Coordinator where
  (group : Group) (terms : keys.Terms) (setup : Tag) (limits : rule.Limits) (books : Books) (work : Option (Option Watch × Order))
  (live : Option Live)
/-- A message for each online party, the signature, or a Close for each online party if a run has closed and no other can start. -/
inductive Turn | send (l : List Bytes) | signed (σ : Bytes) | empty (l : List Bytes)

namespace Coordinator
abbrev Acts := Does Coordinator
abbrev Messages := Slice (alloc.vec.Vec U8)
/-- The answer of a step on another state. -/
def reply {α : Type} (o : Option α) : Acts α := fun c => o.map (·, c)
def new (G : Group) (t : keys.Terms) (setup : Tag) (preparers online approvers : U32) : Except Abort Coordinator :=
  let p := G.profile
  if p.Valid ∧ p.Fits t ∧ card preparers = p.m ∧ preparers.val < 2 ^ p.n ∧ Books.Admits p preparers online approvers
  then .ok ⟨G, t, setup, rule.Limits.ALL, .empty preparers online approvers, none, none⟩ else .error .Order
variable (c : Coordinator)
abbrev p : Profile := c.group.profile
/-- Other sets for later runs. Under a fixed profile the online set stays while items are known. -/
def choose (online approvers : U32) : Except Abort Unit × Coordinator :=
  let B := c.books
  if Books.Admits c.p B.preparers online approvers ∧ c.live = none ∧ c.work = none ∧
      ¬ (c.p.fixed ∧ online ≠ B.online ∧ 0 < B.parts.length + B.gates.length + B.ready.length)
  then (.ok (), { c with books := { B with online, approvers, approved := none } }) else (.error .Order, c)
def ask : List Bytes × Coordinator := (c.books.ask.1, { c with books := c.books.ask.2 })
def fail : Coordinator := { c with work := none, books := c.books.fail }
def discard : Coordinator := { c with work := none, live := none, books := c.books.discard }
def close (fault : Bool) : Coordinator :=
  c.live.elim c fun l => { c with live := none, books := c.books.close l.request l.kept l.spent fault }

/-! ## Batches -/
/-- The books or the run in work name an item or attempt of the batch with this last digest. -/
def Knows (g : Tag) : Prop := c.books.Knows g ∨ ∃ l ∈ c.live, ∃ x ∈ l.request.attempts ++ l.request.gates, x.batch = g
/-- The request for a batch, from the salts of all preparers. -/
def request (attempts : ℕ) (salts : List Bytes) : Acts (Except Abort Bytes) := do
  let c ← get
  let (planned, B) := c.books.order c.p c.work.isSome attempts salts
  set { c with books := B }
  match planned with
  | .error e => pure (.error e)
  | .ok o => do
    let q := B.call c.group.kid c.setup o salts
    need o.Formed
    match ← reply (Watch.new c.group c.terms q o (B.carried o)) with
    | .ok w => do modify ({ · with work := some (some w, o) }); pure (.ok (requestBytes q))
    | .error e => do modify fail; pure (.error e)
/-- A round of the batch in work: the replies, and whether they are those to Verdict. A batch fails at its end if its digest is known. -/
def batch (m : Messages) : Acts (Except Abort (List Bytes × Bool)) := do
  let c ← get
  let some (some w, o) := c.work | pure (.error .Order)
  match ← reply (Watch.round m w) with
  | (.error e, _) => do set c.fail; pure (.error e)
  | (.ok replies, w) => match ← reply w.seen with
    | none => do set { c with work := some (some w, o) }; pure (.ok (replies, false))
    | some s => if c.Knows s.digest then do set c.fail; pure (.error .Used) else do
      need (s.kept.length = o.kept.length ∧ s.fresh.length = o.fresh.length ∧ s.attempts.length = o.attempts.length)
      set { c with work := none, books := c.books.pass c.p o s }
      pure (.ok (replies, true))

/-! ## Runs -/
/-- A run on the next attempts and gates, for μ and the digest of the message. If the engine refuses the program, these are lost: they
are not listed for the parties to drop, and no Close is sent. No input is known on which the engine on seeds does so. -/
def launch (m : Tag × Tag) : Acts (Except Abort Turn) := do
  let c ← get
  let B := c.books
  let r := B.request m
  match ← reply (Script.new c.p c.terms r.online r.approvers (bytes r.mu.val) r.gates.length (B.next.map (·.facts)) c.limits) with
  | .error e => do set { c with books := B.taken }; pure (.error e)
  | .ok (s, P) => do
    let g := tagOf (r.runName c.group.kid c.setup)
    let relay ← reply (Pass.open P g)
    set { c with live := some ⟨r, g, B.next.map Ready.kept, s, relay, c.p.approval && r.approved.isNone, 0#u32⟩
                 books := { B.taken with counts := { B.counts with runs := B.counts.runs + 1, started := B.counts.started + B.wanted } } }
    pure (.ok (.send (.replicate (card r.online) r.start)))
/-- The next run on the message, if an attempt and a gate are ready. closes tells that the parties still hold a run. -/
def start (closes : Bool) : Acts (Except Abort Turn) := do
  let c ← get
  let (some m, none) := (c.books.message, c.live) | pure (.error .Order)
  set { c with books.ended := none }
  if c.books.gated = 0 then pure (.ok (.empty (.replicate (closes.toNat * c.p.t) [2]))) else launch m
/-- A new message gives up the run in work. -/
def begin (ctx message : Bytes) : Acts (Except Abort Turn) := do
  let c ← get
  let some m := digests c.group ctx message | pure (.error .Malformed)
  set { c.close true with books := { (c.close true).books with message := some m, approved := none } }
  start c.live.isSome
/-- The marks and counts of what the next messages spend. -/
def spend (l : Live) : Coordinator :=
  let g := l.script.begun - 1
  let more : Bool := l.script.spendGate ∧ ¬ l.spent.val.testBit g
  let n := c.books.counts
  let B := { c.books with counts := { n with gates := n.gates + more.toNat, bands := n.bands + (decide (l.script.stage = .band)).toNat } }
  { c with books := (l.script.spend.filterMap (l.kept[·]?)).foldl Books.spend B
           live := some { l with spent := if more then l.spent ||| word32 (2 ^ g) else l.spent } }
/-- The signature on the opened response, if it can be assembled and Verify accepts it. -/
def signature (G : Group) (l : Live) : Option (Option Bytes) := do
  let t ← l.script.tries[l.script.current]?
  let z ← l.script.opened (relayed l.relay)
  guard (Residues Common.q 1280 z ∧ Residues Common.q 256 t.c)
  pure ((assembleOn ml65 G.A (centre1 (polys 1 t.c)[0]) G.pk (t.cTilde.take 48) (polys 5 z)
    (.ofFn fun i => .ofFn fun j => (t.w1[256 * i.val + j.val]! : ℕ))).filter fun σ =>
      verifyMu ml65 real used G.pk (bytes l.request.mu.val) σ = some true)
def finish (l : Live) : Acts (Except Abort Turn) := do
  let c ← get
  let σ ← reply (signature c.group l)
  let d := close { c with live := some l, books.counts.released := c.books.counts.released + 1 } σ.isNone
  set { d with books := { d.books with approved := none, message := if σ = none then d.books.message else none } }
  pure (σ.elim (.error .Test) (.ok ∘ .signed))
/-- The answers to a round, up to the close that follows an error. -/
def take (m : Messages) : Acts (Except Abort Turn) := do
  let c ← get
  let some l := c.live | pure (.error .Order)
  if l.asks then match macSums l.request (owned m.val) with
    | .error e => pure (.error e)
    | .ok sums => do
      set { c with live := some { l with asks := false }, books.approved := some l.name }
      pure (.ok (.send (sums.map (1 :: ·))))
  else match ← reply (Pass.round m l.relay) with
    | (.error e, _) => pure (.error e)
    | (.ok replies, relay) => match ← reply (Script.next (relayed relay) c.group.t l.script) with
      | (.error e, _) => pure (.error e)
      | (.ok .close, _) => do set (c.close false); start true
      | (.ok .released, script) => finish { l with script, relay }
      | (.ok (.send P), script) => match ← reply (P.elim (some (.ok (), relay)) (Pass.grow · relay)) with
        | (.error e, _) => pure (.error e)
        | (.ok (), relay) => do
          need ((script.spendGate → 0 < script.begun ∧ script.begun ≤ 32) ∧ script.spend.length ≤ 16 ∧
            ∀ a ∈ script.spend, a < l.kept.length)
          set (c.spend { l with script, relay })
          pure (.ok (.send (replies.map (1 :: ·))))
/-- An error gives up the run. -/
def round (m : Messages) : Acts (Except Abort Turn) := do
  let out ← take m
  if out.toOption = none then modify (close · true)
  pure out

/-! ## What the state keeps -/
/-- The numbers that the code reads on its own lie in range. -/
structure Tidy : Prop where
  books : c.p.Valid ∧ c.books.Sound c.p ∧ c.books.Small
  work : ∀ w ∈ c.work, w.2.Sized c.p
  live : ∀ l ∈ c.live, l.request.attempts.length ≤ 16 ∧ l.request.gates.length ≤ 2 ∧ l.kept.length ≤ 16 ∧ l.script.Plain
end Coordinator

/-! ## The code follows -/
def Live.of (l : coordinator.Live) : Live := ⟨.of l.request, l.name, l.kept.val.map .of, .of l.script, l.relay, l.asks, l.spent⟩
def Turn.of : coordinator.Turn → Turn
  | .Send l => .send (owned l.val)
  | .Signed σ => .signed (bytes σ.val)
  | .Empty l => .empty (owned l.val)
/-- The value x of the code holds the state c, and the expanded public key of the group. -/
structure IsCoordinator (x : coordinator.Coordinator) (c : Coordinator) : Prop where
  key : IsGroup x.group c.group ∧ x.key.set = .MlDsa65 ∧ IsPublicOn x.key c.group.pk c.group.A c.group.tr
  fixed : x.terms = c.terms ∧ x.setup = c.setup ∧ x.limits = c.limits
  books : Books.of x = c.books
  work : Option.Rel (fun w y => Option.Rel IsWatch w.watch y.1 ∧ Order.of w.order = y.2) x.work c.work
  live : x.live.map .of = c.live

/-- **The code follows these steps.** The calls that do not reach the engine return at once. -/
def CoordinatorFollows : Prop := Words64 → ∀ [Engine],
  (∀ g G t setup U online approvers, IsGroup g G → coordinator.Coordinator.new g t setup U online approvers ⦃ r =>
    Matches IsCoordinator r (Coordinator.new G t setup U online approvers) ⦄) ∧
  ∀ (x : coordinator.Coordinator) c, IsCoordinator x c → c.Tidy →
    x.sets ⦃ a b => a = c.books.online ∧ b = c.books.approvers ⦄ ∧
    (∀ a b, Follows (x.choose a b) (some (c.choose a b)) (Matches Eq) IsCoordinator) ∧
    Follows x.ask (some c.ask) (owned ·.val = ·) IsCoordinator ∧ x.fail ⦃ y => IsCoordinator y c.fail ⦄ ∧
    x.discard ⦃ y => IsCoordinator y c.discard ⦄ ∧ x.abandon ⦃ y => IsCoordinator y (c.close true) ⦄ ∧
    Follows x.resume (Coordinator.start false c) (Matches (Turn.of · = ·)) IsCoordinator ∧
    (∀ ctx message : Slice U8, Follows (x.begin ctx message) (Coordinator.begin (bytes ctx.val) (bytes message.val) c)
      (Matches (Turn.of · = ·)) IsCoordinator) ∧
    ∀ m : Coordinator.Messages,
      (∀ n : Usize, Follows (x.request n m) (Coordinator.request n.val (owned m.val) c) (Matches (bytes ·.val = ·)) IsCoordinator) ∧
      Follows (x.batch m) (Coordinator.batch m c) (Matches fun a b => (owned a.1.val, a.2) = b) IsCoordinator ∧
      Follows (x.round m) (Coordinator.round m c) (Matches (Turn.of · = ·)) IsCoordinator

/-- **A signature that a round returns is one that Verify of FIPS 204 accepts**, for μ of the run, and so for each message with this μ. -/
def SignsValid : Prop := ∀ [Engine] (c c' : Coordinator) m σ, Coordinator.round m c = some (.ok (.signed σ), c') →
  ∃ l ∈ c.live, ∀ ctx message d, digests c.group ctx message = some (l.request.mu, d) →
    Fips204.verify ml65 real used c.group.pk message σ ctx = some (some true)

end Refine.Yedoma
