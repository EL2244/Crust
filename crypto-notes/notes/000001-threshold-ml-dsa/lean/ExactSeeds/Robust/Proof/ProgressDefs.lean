import ExactSeeds.Robust.Statement.Progress
import ExactSeeds.Robust.Proof.AccountsViews
import ExactSeeds.Robust.Proof.Facts
/-! Progress: a trace of asks, calm tables of the oracle, and the paths of a coordinator against the parties on one table. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open RobustTools (Checks)
open SeedEngine (Meets)
open Shares (Rg)
open LowerBounds.Exact (fixedHash)

/-! ## Paths -/

section Paths
variable {Q σ α : Type} {R : Q → Type}
/-- Some draws, and the answers of the table, lead the program to the result. -/
def Path (T : Tab R) : Prog Q R α → α → Prop
  | .ret a, b => b = a
  | .draw _ k, b => ∃ x, Path T (k x) b
  | .ask z k, b => ∃ y, T z = some y ∧ Path T (k y) b
/-- Some draws, and answers that the relation admits, lead the program from a state to a result and a state. -/
def Rel (step : (x : Q) → σ → R x → σ → Prop) : Prog Q R α → σ → α → σ → Prop
  | .ret a, s, b, s' => b = a ∧ s' = s
  | .draw _ k, s, b, s' => ∃ x, Rel step (k x) s b s'
  | .ask x k, s, b, s' => ∃ y s₁, step x s y s₁ ∧ Rel step (k y) s₁ b s'
end Paths

/-! ## The trace -/

variable (X : Setup)
/-- A store for each holder. -/
abbrev Plan := X.G.H → X.G.Store
/-- The requests of all starts, the lists of the audits that each party has opened, the attempts of audits whose list a party has passed,
the newest plan, the digests of offers with the plan of their time, the newest message to approve, and the batches of offers with the message
of their time. -/
structure Trace where
  (started : List (Request X.Γ)) (opened : X.G.H → List (List Name)) (passed : List Name) (plan : Plan X) (drawn : List (X.G.Dg × Plan X))
  (last : Bytes) (asked : List (ℕ × Bytes))
def Trace.start : Trace X := ⟨[], fun _ => [], [], fun _ => ⟨0, 0, 0, 0, 0⟩, [], [], []⟩
variable {X} in
def Trace.note (L : Trace X) : X.G.Ask X.ρ → X.G.Answer X.ρ → Trace X
  | .start _ r _, _ => { L with started := r :: L.started }
  | .audit .., .refused => L
  | .audit i l, _ => { L with opened := update L.opened i (L.opened i ++ [l]) }
  | .reply i true n .., .plain .done => { L with passed := (L.opened i).getD n [] ++ L.passed }
  | .offer y, .digest g => { L with drawn := (g, L.plan) :: L.drawn, asked := L.asked ++ [(y.b, L.last)] }
  | .plain (.approve _ msg), _ => { L with last := msg }
  | _, _ => L
/-- A program that also announces plans. -/
abbrev Planner := Prog (X.In ⊕ Plan X) (Two (In.Ans X) fun _ => Unit)
/-- The layer that passes each call on and keeps the trace. -/
def watch : (x : X.In ⊕ Plan X) → Trace X → X.Caller (Two (In.Ans X) (fun _ => Unit) x × Trace X)
  | .inl (.inl z), L => (·, L) <$> call (R := In.Ans X) (.inl z)
  | .inl (.inr q), L => (fun y => (y, L.note q y)) <$> call (R := In.Ans X) (.inr q)
  | .inr p, L => pure ((), { L with plan := p })
def traced {α : Type} (B : Planner X α) : X.Caller (α × Trace X) := B.serve (watch X) (Trace.start X)

/-- The stock pass on a message and a nonce. -/
def stock (msg : Bytes) (n : Vec 5 ℤ) : Prog Empty (fun _ => Unit) (Option Sig) :=
  digest (fixedHash X.H) (.of X.a (image X.a.2 X.s)) msg >>= fun mu => pass (fixedHash X.H) X.a.2 X.s mu n
/-- The pair is the output of a stock pass. -/
def Stocked (p : Bytes × Sig) : Prop := ∃ n, stock X p.1 n = pure (some p.2)
/-- The stock pass refuses the nonce, or a part overflows. -/
def Turned (msg : Bytes) (n : Vec 5 ℤ) : Prop := stock X msg n = pure none ∨ X.Γ.σ.Over (leakW (X.a.2.app (modq n)) 0) (leakY n 0)
variable {X} in
/-- Given pairs are outputs of stock passes, and an audit passes only on attempts that are turned down. -/
def Trace.Sure (L : Trace X) (given : List (Bytes × Sig)) (h : Held X.ρ) : Prop :=
  (∀ p ∈ given, Stocked X p) ∧ ∀ a ∈ L.passed, ∃ r ∈ L.started, a ∈ r.attempts ∧ Turned X r.msg (h.nonce a)
def Accepts (msg : Bytes) (σ : Sig) : Prop := accepts (fixedHash X.H) 55 (.of X.a (image X.a.2 X.s)) msg σ = pure True

/-! ## The parties over the oracle, and calm tables -/

abbrev Real := X.Mem × X.St × X.G.tallies.State
/-- The holders with the hidden streams `μ`. -/
abbrev holders (μ : X.G.Streams) := Acc.holders (X := X) μ fun z => call (R := Hash.Ans) z
/-- The parties as a program that calls the oracle. -/
def real (μ : X.G.Streams) : (x : X.In) → Real X → Prog X.G.Hash Hash.Ans (In.Ans X x × Real X) :=
  front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => call (R := Hash.Ans) z) (fun y => pure (X.H y)) X.pk (holders X μ)
def realStart : Real X := (Mem.start _ _, .start (Held.empty _), .start _)
variable {X}
/-- The digest in an answer. -/
def digestOf : (z : X.G.Hash) → z.Ans → X.G.Dg
  | .audit _, y | .chain .., y | .fold .., y => y.1
  | .name _, g | .tally _, g | .claim .., g | .summary _, g => g
/-- The table holds the calls that lead from `st` through the parts of a message to a digest. -/
inductive Walk (T : X.Tb) (st : X.G.Dg) : X.G.accounts.Talk → X.G.Dg → Prop
  | nil : Walk T st [] st
  | snoc {t g e g' a} : Walk T st t g → T (.fold (t.length + 1) g e) = some (g', a) → Walk T st (t ++ [(e, a)]) g'
/-- The message `t` of `j` on the statement `S` under `st` is whole, the table holds its calls, and `j` has signed its summary. -/
def Vouched (T : X.Tb) (signed : X.G.H → X.G.Dg → Prop) (j : X.G.H) (st : X.G.Dg) (S : X.G.accounts.Statement) (t : X.G.accounts.Talk) : Prop :=
  t.length = Checks.depth S + 2 ∧ (∃ g, Walk T st t g) ∧ ∃ sm, T (.summary (summary j st S t)) = some sm ∧ signed j sm
/-- Each account that a party keeps is such a message, on the statement that gave `st`. -/
def Accounted (T : X.Tb) (proved : X.G.H → X.G.Dg → Option (Option X.G.accounts.Talk)) (signed : X.G.H → X.G.Dg → Prop) : Prop :=
  ∀ j st o, proved j st = some o → ∃ t x S, o = some t ∧ T (.claim j x S) = some st ∧ Vouched T signed j st S t
/-- The table holds calls that lead to a digest from the name of a run whose first attempt lies under `g₀`. -/
inductive Roots (T : X.Tb) (g₀ : X.G.Dg) : X.G.Dg → Prop
  | name {x d} : T (.name x) = some d → x.attempts.head?.map (·.1) = some g₀ → Roots T g₀ d
  | chain {g r e y} : Roots T g₀ g → T (.chain r g e) = some y → Roots T g₀ y.1
  | audit {g x y} : Roots T g₀ g → T (.audit x) = some y → x.head?.map (·.2) = some g → Roots T g₀ y.1
/-- The digest of the first item. -/
def lead (x : X.G.Items X.G.Dg) : Option X.G.Dg := ((x .two).map (·.1) ++ (x .short).map (·.1) ++ (x .long).map (·.1)).head?
/-- The hand of `j` from its store and the known streams. -/
def hand (known : X.G.Streams) (h : X.G.Store) (j : X.G.H) (st : X.G.Dg) (S : X.G.accounts.Statement) : X.G.accounts.Hand :=
  fun c => (h, Engine.masks j st S c (cells known j c))
/-- No two calls or offers give one digest, no coin meets a node, and no message of an account is fooled on the plan of its attempt. -/
structure Calm (known : X.G.Streams) (drawn : List (X.G.Dg × Plan X)) (T : X.Tb) : Prop where
  apart : ∀ z z' y y', T z = some y → T z' = some y' → digestOf z y = digestOf z' y' → z = z'
  single : (drawn.map (·.1)).Nodup
  chains : ∀ r g e y, T (.chain r g e) = some y → ∀ c, ¬ Meets (X.G.node c) (y.2 c).2
  folds : ∀ r g e y, T (.fold r g e) = some y → ∀ c, ¬ Meets (X.G.node c) (y.2 c).2
  sound : ∀ j x S st t g d p, T (.claim j x S) = some st → lead x = some d → p ∈ drawn → Roots T p.1 d → Walk T st t g →
    ¬ Checks.Fooled S t (hand known (p.2 j) j st S)

/-! ## Paths of the coordinator -/

/-- A game, the hidden streams, what is fixed before the first message, and a calm table. -/
structure Scene extends Setup where
  (E : Rho → Mat) (μ known : G.Streams) (key : G.H → G.Wires) (drawn : List (G.Dg × Plan toSetup)) (T : toSetup.Tb)
  calm : Calm (X := toSetup) known drawn T
  most : 0 < G.most
  serves : ∀ n, G.Serves (G.levels n .one + G.levels n .audit + 20)
end ExactSeeds.Robust.Proof.Progress
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable (Y : Scene)
abbrev Scene.X : Setup := Y.toSetup
/-- The memory of the parties, their items and runs, the tallies and the trace. -/
structure Desk where (m : Y.X.Mem) (st : Y.X.St) (tl : Y.G.tallies.State) (L : Trace Y.X)
variable {Y}
/-- The parties answer the ask `x` with `y`, and the offers so far are the first among all. -/
def Asks (x : Y.G.Ask Y.ρ) (w : Desk Y) (y : Y.G.Answer Y.ρ) (w' : Desk Y) : Prop :=
  Path Y.T (real Y.X Y.μ (.inr x) (w.m, w.st, w.tl)) (y, w'.m, w'.st, w'.tl) ∧ w'.L = w.L.note x y ∧ w'.L.drawn <:+ Y.drawn
/-- The answers to the calls of a coordinator. The faulty parties answer anything. -/
def step : (q : (((World.plain Y.H Y.E).Q ⊕ Y.G.Hash) ⊕ Y.G.Ask Y.ρ) ⊕ Y.G.Cue Y.ρ) → Desk Y →
    Two (Two (Two (World.plain Y.H Y.E).R Hash.Ans) fun _ => Y.G.Answer Y.ρ) (fun _ => Y.G.H → Y.G.Answer Y.ρ) q → Desk Y → Prop
  | .inl (.inl (.inl _)), _, _, _ => False
  | .inl (.inl (.inr z)), w, y, w' => Y.T z = some y ∧ w' = w
  | .inl (.inr x), w, y, w' => Asks x w y w'
  | .inr _, w, _, w' => w' = w
abbrev Chair (Y : Scene) := Y.G.Chair Y.ρ Y.H Y.E
/-- The coordinator's program leads from a desk to a result and a desk. -/
def Runs {α : Type} (P : Chair Y α) (w : Desk Y) (a : α) (w' : Desk Y) : Prop := Rel step P w a w'
/-- The stores that named points and known streams give for one job. -/
def planOf {X : Setup} (known : X.G.Streams) (key : X.G.H → X.G.Wires) (x : X.G.Job X.ρ) : Plan X := fun j =>
  store (fun c w => if Shares.Wire.batch c w = none then key j c w else x.points j c w)
    { known with mask := fun t => x.mask t.2, blind := fun t => x.blind (t.1.2, t.2) } j
/-- The desk with a new plan. -/
def Desk.planned (w : Desk Y) (p : Plan Y.X) : Desk Y := { w with L := { w.L with plan := p } }
/-- The jobs in turn, each after its plan, from the reports, the memory and the desk so far. -/
inductive Serving (next : List Y.G.Report → Y.G.Job Y.ρ) : ℕ → List Y.G.Report × Y.X.Mem → Desk Y → List Y.G.Report × Y.X.Mem → Desk Y → Prop
  | done s w : Serving next 0 s w s w
  | more {n s w y w₁ s' w'} : Runs (serve Y.H Y.E Y.X.pk s.2 (next s.1)) (w.planned (planOf Y.known Y.key (next s.1))) y w₁ →
      Serving next n (s.1 ++ [y.1], y.2) w₁ s' w' → Serving next (n + 1) s w s' w'
def Desk.start : Desk Y := ⟨Mem.start _ _, .start (Held.empty _), .start _, .start _⟩

/-- The store of a holder, and the values. -/
abbrev Desk.held (w : Desk Y) (j : Y.G.H) : Y.G.Store := Acc.held Y.μ w.m w.st j
abbrev Desk.vals (w : Desk Y) : Y.X.Vals := Y.X.vals Y.μ w.m w.st
variable (Y) in
/-- What belongs to one party. -/
structure Own where
  (tasks : Bool → List (Option Y.G.Sight)) (ended : List Y.X.Shut) (trail : List Y.G.Said) (party : Local Y.Γ)
  (seat : Y.G.Dg → Option Y.G.tallies.Seat) (opened : List (List Name))
def Desk.own (w : Desk Y) (j : Y.G.H) : Own Y := ⟨(w.m.tasks · j), w.m.ended j, w.m.trail j, w.st.party j, (w.tl.seat · j), w.L.opened j⟩
/-- The acts of the parties in `D` on runs, audits and accounts lead from `w` to `w'`. -/
structure Apart (D : Finset Y.G.H) (w w' : Desk Y) : Prop where
  level : Acc.Level w.m w'.m
  batches : w'.st.batches = w.st.batches
  count : w'.st.count = w.st.count
  values : w'.st.values = w.st.values
  others : ∀ l ∉ D, w'.own l = w.own l
  runs : ∀ l r, (∃ x ∈ (w.st.party l).runs, x.req = r) → ∃ x ∈ (w'.st.party l).runs, x.req = r
  given : w.st.given ⊆ w'.st.given
  started : w.L.started ⊆ w'.L.started
  passed : w.L.passed ⊆ w'.L.passed
  drawn : w'.L.drawn = w.L.drawn
  plan : w'.L.plan = w.L.plan
/-- What holds of the shared state, where `m` is the memory of the coordinator. -/
structure Base (m : Y.X.Mem) (w : Desk Y) : Prop where
  good : Acc.Good Y.μ w.m w.st w.tl
  reqs : w.m.reqs = m.reqs
  digest : w.m.digest = m.digest
  known : w.m.known ≠ none
  key : ∀ l c x, Shares.Wire.batch c x = none → w.m.named l c x = Y.key l c x
  shown : ∀ g, w.m.shown g → g ∈ w.L.drawn.map (·.1)
  streams : w.m.streams.word = Y.known.word ∧ w.m.streams.tally = Y.known.tally ∧ w.m.streams.acct = Y.known.acct
  offers : ∀ g, m.offers g = none
  drawn : ∀ b g, m.digest b = some g → b < m.reqs.length ∧ g ∈ w.L.drawn.map (·.1)
  single : ∀ b b' g, m.digest b = some g → m.digest b' = some g → b = b'
  signed : ∀ j sm, w.m.signed j sm → ∃ y, Y.T (.summary y) = some sm ∧ y.j = j ∧ Acc.Firm w.m y ∧
    ∀ c, y.Δ c (w.held j, cells (Y.μ.mix w.m.streams) j c) = 0
  proved : Accounted Y.T w.m.proved w.m.signed
  started : ∀ r ∈ w.L.started, ∀ a ∈ r.attempts, a.1 < m.reqs.length ∧ ∀ r' ∈ w.L.started, a ∈ r'.attempts → r' = r
  joined : ∀ j b, m.reqs.length ≤ b → (w.st.party j).joined b = none
/-- The numbers of tasks of an honest party are those that the coordinator counts. -/
structure Counted (m : Y.X.Mem) (j : Y.G.H) (p : Own Y) : Prop where
  tasks : ∀ au, (p.tasks au).length = (m.tasks au j).length
  runs : p.party.runs.length = (m.tasks false j).length
  opened : p.opened.length = (m.tasks true j).length
/-- The coordinator mirrors an honest party, which has committed under digests of its rounds only, and has audited attempts of batches
below `b` only. -/
structure Mirror (m : Y.X.Mem) (b : ℕ) (j : Y.G.H) (p : Own Y) : Prop where
  counted : Counted m j p
  trail : p.trail = m.trail j
  seats : ∀ g, p.seat g ≠ none → ∃ z ∈ p.trail, z.u.g = g
  audits : ∀ l ∈ p.party.audits, ∀ y ∈ l, y.name.1 < b
/-- The number of the newest run or audit of `j`. -/
abbrev newest (m : Y.X.Mem) (au : Bool) (j : Y.G.H) : ℕ := (m.tasks au j).length - 1
/-- The test and the commitments of the round before. -/
abbrev Pledge (Y : Scene) := Option Y.G.Test × (Y.G.H → Option Y.G.Dg)
/-- Party `j` has sent the round of the view `u` of its task `n` with the answer `y`. -/
structure Spoken (n : ℕ) (u : Y.G.Sight) (y : Y.G.Answer Y.ρ) (h : Pledge Y) (j : Y.G.H) (p : Own Y) : Prop where
  task : (p.tasks u.au)[n]? = some (if u.Goes Y.X.t then some u else none)
  run : ∀ r, u.key = .inl r → ∃ live : Bool, p.party.runs[n]? = some ⟨r, u.view, live⟩ ∧ (live ↔ u.Goes Y.X.t)
  list : ∀ l, u.key = .inr l → p.opened[n]? = some (l.map (·.name))
  reveal : u.Reveals Y.X.t → ∃ z s ρ, y = .revealed z ∧ p.seat u.prev = some s ∧ s.frame.P = u.O ∧
    (∀ c, c ∈ s.frame.rings ↔ ∃ x ∈ h.1, x.Uses c) ∧ (s.m, s.salt) = z ∧ s.root = some ρ ∧ ¬ s.listed ∧ ¬ s.gone ∧
    Y.T (.tally (.root u.prev h.2)) = some ρ ∧ h.2 j ≠ none ∧ Y.T (.tally (.commit u.prev j z.1 z.2)) = h.2 j
  send : ¬ u.Reveals Y.X.t → ∃ k d, y = .sent k d ∧ ∀ x, u.check Y.X.t = some x → ∃ s, p.seat u.g = some s ∧ s.frame = u.frame x ∧
    s.root = none ∧ ¬ s.listed ∧ ¬ s.gone ∧ d ≠ none ∧ Y.T (.tally (.commit u.g j s.m s.salt)) = d

/-! ## The course of one message -/

variable (Y) in
/-- One message: the number of its first batch, the request, the layout and the panel. -/
structure Turn where
  (b : ℕ) (r : Request Y.Γ) (lay : Y.G.Lay) (panel : Finset Y.G.H)
  attempts : r.attempts = [(b, 0)]
  gates : r.gates = [(b + 1, 0)]
  slots : r.gateSlot 0 = r.slot 0
  large : 2 * Y.Γ.f + 1 ≤ #r.O
  sub : panel ⊆ r.O
  card : #panel = Y.Γ.f + 1
variable (J : Turn Y) (m : Y.X.Mem)
/-- The members whose messages the coordinator needs. -/
def Turn.needed (u : Y.G.Sight) : Finset Y.G.H := match u.step Y.X.t with | .low .. | .band .. => J.panel | _ => u.O
/-- The coordinator gives the reply `e` on the view `u`, from messages that it has noted, and the chain answers `y`. -/
def Turn.Gives (u : Y.G.Sight) (e : Y.G.Msg) (y : Y.G.Dg × Y.G.Coins) : Prop :=
  Y.X.Takes u e y ∧ Y.T (.chain (u.round + 1) u.g e) = some y ∧ (¬ u.Reveals Y.X.t → ∃ k : Y.G.H → Y.G.Packet,
    e = gather Y.X.pk J.panel u k ∧ ∀ j ∈ J.needed u, ∃ z ∈ m.trail j, z.u = u ∧ z.msg = k j)
def Turn.Hop (u v : Y.G.Sight) : Prop := ∃ e y, J.Gives m u e y ∧ v = Y.X.next u e y
/-- The view lies on the path of the run. -/
def Turn.Ran (u : Y.G.Sight) : Prop :=
  ∃ g, Y.T (.name (m.naming J.r [J.lay])) = some g ∧ ReflTransGen (J.Hop m) (m.first J.r [J.lay] g) u
/-- The view lies on the path of the run, or of the audit of its refusal. -/
def Turn.Course (u : Y.G.Sight) : Prop := J.Ran m u ∨ ∃ u₁ e y s g, J.Ran m u₁ ∧ J.Gives m u₁ e y ∧ Y.X.Shuts u₁ e y s ∧
  Y.T (.audit (listing [s])) = some g ∧ ReflTransGen (J.Hop m) (auditing Y.X.t s [] g) u
/-- The view belongs to the run on the request, or to an audit of one refusal in this run. -/
def Turn.Keyed (u : Y.G.Sight) : Prop := u.key = .inl J.r ∨ ∃ s : Refusal Y.Γ, u.key = .inr [s] ∧ s.req = J.r
/-- Of two views of one kind on this message, the first comes before the second on a path. -/
def Turn.Before (u v : Y.G.Sight) : Prop :=
  (u.seen 0).name = (J.b, 0) → (v.seen 0).name = (J.b, 0) → u.au = v.au → TransGen Y.X.Follows u v
/-- The rounds that the coordinator has noted: views of the table on fixed addresses, of earlier messages or, with the number of the newest
task, of this one. Those of the kind of `u` stand in the relation `R` to `u`, and at most `k` belong to this message. -/
structure Turn.Noted (w : Desk Y) (R : Y.G.Sight → Y.G.Sight → Prop) (u : Y.G.Sight) (k : ℕ) : Prop where
  views : ∀ j, ∀ z ∈ m.trail j, Y.X.Leads m Y.T z.u ∧ Acc.Pinned w.m z.u ∧ z.u.count = 1 ∧ ((z.u.seen 0).name.1 < J.b ∨
    (z.u.seen 0).name = (J.b, 0) ∧ z.n = newest m z.u.au j ∧ (z.u.au = u.au → R z.u u) ∧ (z.u.au = true → u.au = true))
  count : ∀ j, (m.trail j).countP (fun z => J.b ≤ (z.u.seen 0).name.1) ≤ k
  keyed : ∀ j, ∀ z ∈ m.trail j, (z.u.seen 0).name = (J.b, 0) → J.Keyed z.u
  ordered : ∀ j, (m.trail j).Pairwise fun z z' => J.Before z.u z'.u
/-- The plan under the digest of the attempt agrees with named points and known streams on all that its views read. -/
def Turn.Planned (w : Desk Y) : Prop := ∃ p ∈ Y.drawn, m.digest J.b = some p.1 ∧ ∀ j,
  (∀ c x, (∀ b ∈ Shares.Wire.batch c x, b = J.b ∨ b = J.b + 1) → (p.2 j).wire c x = (w.m.store j).wire c x) ∧
  (p.2 j).mask (p.1, 0) = (w.m.store j).mask (p.1, 0) ∧ (∀ i, (p.2 j).blind ((p.1, 0), i) = (w.m.store j).blind ((p.1, 0), i)) ∧
  (p.2 j).word = (w.m.store j).word ∧ (p.2 j).tally = (w.m.store j).tally
/-- The batch of the attempt names its own parts. -/
def Turn.Made : Prop := ∃ q, m.reqs[J.b]? = some q ∧ q.attempts = [((J.b, 0), (J.b, 0))]
/-- The rounds of a run before its audit. -/
def spent (u : Y.G.Sight) : ℕ := if u.au then Y.G.levels #u.O .one + 17 else 0
/-- The state in which the coordinator holds the view `u` and the answers `o` on it, before it notes them. -/
structure Turn.At (u : Y.G.Sight) (o : Y.G.H → Y.G.Answer Y.ρ) (h : Pledge Y) (w : Desk Y) : Prop where
  base : Base m w
  named : Y.X.Named m J.r
  made : J.Made m
  len : m.reqs.length = J.b + 2
  planned : J.Planned m w
  course : J.Course m u
  pinned : Acc.Pinned w.m u
  goes : u.step Y.X.t ≠ .stop
  noted : J.Noted m w (TransGen Y.X.Follows) u (spent u + u.round)
  mirror : ∀ j ∉ Y.X.C, Mirror (m.note u o) (if u.au then J.b + 1 else J.b) j (w.own j)
  spoken : ∀ j ∈ J.r.O \ Y.X.C, Spoken (newest m u.au j) u (o j) h j (w.own j)
  back : u.Reveals Y.X.t → ∃ u' x, J.Course m u' ∧ J.Hop m u' u ∧ u'.check Y.X.t = some x ∧ h.1 = some x ∧ ∀ j ∉ u.O, h.2 j = none
  given : u.step Y.X.t = .release 0 → (J.r.msg, assemble Y.X.A Y.X.t (u.seen 0).tops (u.seen 0).ct (u.seen 0).c
    (modq (w.st.values.nonce (J.b, 0)) + scale (u.seen 0).c (modq Y.s.1))) ∈ w.st.given
/-- The state in which the coordinator has noted the answers on the view `u`. -/
structure Turn.Paused (u : Y.G.Sight) (w : Desk Y) : Prop where
  base : Base m w
  named : Y.X.Named m J.r
  made : J.Made m
  len : m.reqs.length = J.b + 2
  planned : J.Planned m w
  course : J.Course m u
  goes : u.step Y.X.t ≠ .stop
  noted : J.Noted m w (ReflTransGen Y.X.Follows) u (spent u + u.round + 1)
  mirror : ∀ j ∉ Y.X.C, Mirror m (J.b + 1) j (w.own j)
/-- The entry that a refusal on the view `v` leaves. -/
abbrev Turn.shut (v : Y.G.Sight) : Y.X.Shut := (⟨J.r, v.view, 0⟩, v.g, v.seen 0)
/-- The state after a refusal, where `v` is the last view of the run. -/
structure Turn.Shut (v : Y.G.Sight) (w : Desk Y) : Prop where
  base : Base m w
  named : Y.X.Named m J.r
  made : J.Made m
  len : m.reqs.length = J.b + 2
  planned : J.Planned m w
  last : ∃ u e y, J.Ran m u ∧ J.Gives m u e y ∧ v = Y.X.next u e y ∧ Y.X.Shuts u e y (J.shut v)
  pinned : Acc.Pinned w.m v
  noted : J.Noted m w (fun _ _ => True) v (Y.G.levels #J.r.O .one + 17)
  mirror : ∀ j ∉ Y.X.C, Mirror m J.b j (w.own j)
  ended : ∀ j ∈ J.r.O \ Y.X.C, (w.own j).ended.find? (·.1.name = (J.b, 0)) = some (J.shut v) ∧ (J.shut v).1 ∈ (w.own j).party.refused
/-- The state after the two batches. -/
structure Turn.Ready (w : Desk Y) : Prop where
  base : Base m w
  named : Y.X.Named m J.r
  made : J.Made m
  len : m.reqs.length = J.b + 2
  planned : J.Planned m w
  pinned : ∀ g, Acc.Pinned w.m (m.first J.r [J.lay] g)
  views : ∀ j, ∀ z ∈ m.trail j, Y.X.Leads m Y.T z.u ∧ Acc.Pinned w.m z.u ∧ z.u.count = 1 ∧ (z.u.seen 0).name.1 < J.b
  mirror : ∀ j ∉ Y.X.C, Mirror m J.b j (w.own j)
  started : ∀ r ∈ w.L.started, ∀ a ∈ r.attempts, a.1 < J.b
  may : ∀ j ∈ J.r.O \ Y.X.C, MayStart w.st j J.r
/-- The coordinator opens a run or an audit at each member of `O`. -/
abbrev openAll (au : Bool) (O : Finset Y.G.H) (m : Y.X.Mem) : Y.X.Mem := O.toList.foldl (fun m j => m.add au j) m
/-- The element in the round `z`, or its entry, is the one that the store of `j` gives. -/
def TrueAt (w : Desk Y) (j : Y.G.H) (z : Y.G.Said) (c : Rg) : Option (Y.G.Elem c) → Prop
  | some e => z.msg c e = z.u.message Y.X.A Y.X.t j (w.held j) c e
  | none => ∀ x, z.u.check Y.X.t = some x → ∀ en, z.entry = some en → en c = z.u.entry Y.X.A x j (w.held j) c
/-- The round `z` holds the element, or a revealed entry in this ring. -/
def Bears {X : Setup} (z : X.G.Said) (c : Rg) : Option (X.G.Elem c) → Prop
  | some e => z.u.Sends X.t e
  | none => z.entry ≠ none ∧ ∃ x ∈ z.u.check X.t, x.Uses c
/-- The state between two messages. -/
structure Rest (m : Y.X.Mem) (w : Desk Y) : Prop where
  base : Base m w
  mirror : ∀ j ∉ Y.X.C, Mirror m m.reqs.length j (w.own j)
  views : ∀ j, ∀ z ∈ m.trail j, Y.X.Leads m Y.T z.u ∧ Acc.Pinned w.m z.u ∧ z.u.count = 1 ∧ (z.u.seen 0).name.1 < m.reqs.length
/-- The true response on the attempt `a` is given, under some high bits and the challenge of `σ`. With no faulty member it is that of `σ`. -/
def Given (r : Request Y.Γ) (a : Name) (w : Desk Y) (σ : Sig) : Prop := ∃ w1 σ', σ' = assemble Y.X.A Y.X.t w1 σ.ct (sampleInBall (Y.H σ.ct))
  (modq (w.st.values.nonce a) + scale (sampleInBall (Y.H σ.ct)) (modq Y.s.1)) ∧ (r.msg, σ') ∈ w.st.given ∧ (Disjoint r.O Y.X.C → σ = σ')
/-- A given pair fails Verify. -/
def Spoilt (w : Desk Y) : Prop := ∃ p ∈ w.st.given, ¬ Accepts Y.X p.1 p.2
/-- How a fate stands on a desk, for the attempt `a` of the request `r`. -/
def Stands (r : Request Y.Γ) (a : Name) (b : Y.G.Blame) (w : Desk Y) : Fate → Prop
  | .signed σ => Accepts Y.X r.msg σ ∧ Given r a w σ
  | .mended σ => Accepts Y.X r.msg σ ∧ Given r a w σ ∧ (¬ Disjoint (b.named ∪ b.late) r.O ∨ Spoilt w)
  | .refused => a ∈ w.L.passed
  | .lost => ¬ Disjoint (b.named ∪ b.late) r.O
  | .failed => Spoilt w
/-- What stands on the attempts of batches below `b` stays. -/
structure Later (b : ℕ) (w w' : Desk Y) : Prop where
  given : w.st.given ⊆ w'.st.given
  started : w.L.started ⊆ w'.L.started
  passed : w.L.passed ⊆ w'.L.passed
  values : ∀ x : Name, x.1 < b → w'.st.values.kept x = w.st.values.kept x ∧ w'.st.values.fresh x = w.st.values.fresh x ∧
    w'.st.values.parts x = w.st.values.parts x
/-- What a report meets on a desk. -/
structure Filed (m : Y.X.Mem) (w : Desk Y) (y : Y.G.Report) : Prop where
  blame : y.blame.named ∪ y.blame.late ⊆ Y.X.C
  started : y.req ∈ w.L.started
  attempts : ∃ b, b < m.reqs.length ∧ y.req.attempts = [(b, 0)] ∧ w.st.values.parts (b, 0) = ((b, 0), (b, 0))
  fate : Stands y.req (y.req.name 0) y.blame w y.fate
end ExactSeeds.Robust.Proof.Progress
