import Mathlib
/-!
# A fixed key that changes committee: the model and the claims

A chain wants one public key to outlive its committee. The old parties hand the key on to `N` new parties and then
stop. They cannot wait for every new party, since with no bound on delays a late party looks the same as a crashed
one. So the network can keep `f` new parties *late* until the old parties have stopped. If `f` others then crash, the
other `N - 2f` must still sign with the late ones. A late party that holds nothing private adds only public data and
fresh coins, so these `N - 2f` parties can act it out on one machine and sign alone.

**The model.** Parties run code in *steps*, and the network orders the steps. A step reads the party's state, a
coin, the clock, public data, the oracles, the public *board*, the messages that the network delivers from private
authenticated links, the party's new tokens, and approvals from its operator. It returns a new state, messages to
send, posts for the board, texts to sign under the party's own key, and perhaps a string for the verifier.

**Tokens.** Each party has an *own key*, which code never reads. It asks for signatures under it, called *tokens*.
Signing may change the oracles, as an ideal signature does when it is registered, or a simulator when it programs a
hash. Tokens of ML-DSA-65 in the random oracle model are the subject of `Bytes` and `Joined` beside this file.

**The attack** (`replay`) is written out, since Lean has no notion of cost here. It follows the public schedule, runs
the parties' own code once in the public order, and calls a simulator `sim` for the late parties' tokens. Its cost is
the cost of these four. For ideal tokens `sim` is written out too.
-/
noncomputable section
namespace LowerBounds.Resharing
open Classical
open scoped ENNReal

/-- The number `N` of new parties, and the types of a model: old parties (those who leave, and outsiders), texts
that operators approve and the verifier reads, data of messages and posts, what code sees of a token, a party's
state, the coin of a step, the coins of signing, the oracles, strings for the verifier, public data, and the key
that the verifier holds. -/
structure Sorts where
  N : ℕ
  (Old Text Data Token State Coin SignCoin Oracle Str Pub Key : Type)

variable {T : Sorts}

/-- A party is one of the `N` new parties or an old party. -/
inductive Party (N : ℕ) (Old : Type) where
  | new (i : Fin N)
  | old (o : Old)

/-- The parties of a model. -/
abbrev Sorts.P (T : Sorts) := Party T.N T.Old
/-- The board: the posts so far, each with its author. Any public rule over posts can be applied by the readers. -/
abbrev Sorts.Board (T : Sorts) := List (T.P × T.Data)
/-- Coins for a run: the `k`-th event uses the `k`-th pair, one coin for the code and one for signing. -/
abbrev Sorts.Coins (T : Sorts) := ℕ → T.Coin × T.SignCoin
/-- One party's signing: from texts, coins and the oracles to what code sees of the tokens, and the new oracles. -/
abbrev Sorts.Sign (T : Sorts) := List T.Text → T.SignCoin → T.Oracle → List (T.Text × T.Token) × T.Oracle

/-- A message on a private authenticated link: its sender, the clock when it was sent, and its data. -/
structure Msg (T : Sorts) where
  src : T.P
  sent : ℕ
  data : T.Data

/-- What one step reads. `minted` holds the tokens for the texts that the party's last step asked to sign, and
`oks` the approvals from its operator, each a bare yes to a text. -/
structure Input (T : Sorts) where
  pub : T.Pub
  orc : T.Oracle
  clock : ℕ
  board : T.Board
  inbox : List (Msg T)
  minted : List (T.Text × T.Token)
  oks : List T.Text
  coin : T.Coin

/-- What one step returns besides the new state. -/
structure Output (T : Sorts) where
  sends : List (T.P × T.Data)
  posts : List T.Data
  signs : List T.Text
  out : Option T.Str

/-- A rule is every party's code for the resharing and for signing, one step at a time. -/
abbrev Rule (T : Sorts) := T.P → T.State → Input T → T.State × Output T

/-- The state of a run: each party's state, the messages that wait for it and its new tokens, then the board, the
oracles, the clock and the newest string put out for the verifier. -/
structure Cfg (T : Sorts) where
  host : T.P → T.State
  queue : T.P → List (Msg T)
  minted : T.P → List (T.Text × T.Token)
  board : T.Board
  orc : T.Oracle
  clock : ℕ
  out : Option T.Str

/-- An event of the network. In `act p pick oks` party `p` takes a step. It is delivered the waiting messages that
`pick` selects by sender and time of sending, and the approvals `oks`. `tick` moves the clock on. -/
inductive Ev (T : Sorts) where
  | act (p : T.P) (pick : T.P → ℕ → Bool) (oks : List T.Text)
  | tick

/-- The effect of one event, with public data `pub`, each party's signing `sign` and the coins `ce`. -/
def Cfg.apply (R : Rule T) (pub : T.Pub) (sign : T.P → T.Sign) (ce : T.Coin × T.SignCoin) (c : Cfg T) :
    Ev T → Cfg T
  | .tick => { c with clock := c.clock + 1 }
  | .act p pick oks =>
    let r := R p (c.host p)
      ⟨pub, c.orc, c.clock, c.board, (c.queue p).filter (fun m => pick m.src m.sent), c.minted p, oks, ce.1⟩
    let t := sign p r.2.signs ce.2 c.orc
    { host := Function.update c.host p r.1
      queue := fun q => (if q = p then (c.queue p).filter (fun m => !pick m.src m.sent) else c.queue q) ++
        (r.2.sends.filter fun x => x.1 = q).map fun x => ⟨p, c.clock, x.2⟩
      minted := Function.update c.minted p t.1
      board := c.board ++ r.2.posts.map fun x => (p, x)
      orc := t.2
      clock := c.clock
      out := r.2.out.or c.out }

/-- A fixed list of events, run in order. -/
def run (R : Rule T) (pub : T.Pub) (sign : T.P → T.Sign) : T.Coins → List (Ev T) → Cfg T → Cfg T
  | _, [], c => c
  | ω, e :: es, c => run R pub sign (fun k => ω (k + 1)) es (c.apply R pub sign (ω 0) e)

/-- A schedule picks the next event from what the network sees: the board, the clock, and the sender and time of
each waiting message. It runs for `D` events. -/
structure Schedule (T : Sorts) where
  next : T.Board → ℕ → (T.P → List (T.P × ℕ)) → Ev T
  D : ℕ

/-- The event that the schedule picks in the state `c`. -/
def Schedule.at (sch : Schedule T) (c : Cfg T) : Ev T :=
  sch.next c.board c.clock fun p => (c.queue p).map fun m => (m.src, m.sent)

/-- The first `d` events of a schedule. -/
def runFor (R : Rule T) (pub : T.Pub) (sign : T.P → T.Sign) (sch : Schedule T) : ℕ → T.Coins → Cfg T → Cfg T
  | 0, _, c => c
  | d + 1, ω, c => runFor R pub sign sch d (fun k => ω (k + 1)) (c.apply R pub sign (ω 0) (sch.at c))

/-- A world fixes all that is drawn up to step `D`: the verifier's key, public data, the start of the run (which may
hold secrets), each party's signing under its own key, and the coins of the first `D` events. -/
structure World (T : Sorts) where
  key : T.Key
  pub : T.Pub
  start : Cfg T
  sign : T.P → T.Sign
  coins : T.Coins

/-- A system: a rule, a verifier that reads its key, the oracles, a text and a string, the distribution `μ` of
worlds, the distribution `κ` of the coins after step `D`, the fixed state `init` of a party that holds nothing yet,
and the event that the parties who leave have stopped. -/
structure System (T : Sorts) where
  rule : Rule T
  verify : T.Key → T.Oracle → T.Text → T.Str → Bool
  μ : PMF (World T)
  κ : PMF T.Coins
  init : T.P → T.State
  stopped : Cfg T → Prop

namespace System
variable (X : System T)

/-- The state at step `D` of the schedule, with no string yet put out. -/
def atD (sch : Schedule T) (w : World T) : Cfg T := { runFor X.rule w.pub w.sign sch sch.D w.coins w.start with out := none }

/-- The state after the events `ord` that follow step `D`, with signing `sign` and coins `ω`. -/
def after (sch : Schedule T) (ord : List (Ev T)) (sign : T.P → T.Sign) (w : World T) (ω : T.Coins) : Cfg T :=
  run X.rule w.pub sign ω ord (X.atD sch w)

/-- There is a string, and the verifier accepts it on `m` with the oracles `o`. -/
def Accepts (w : World T) (o : T.Oracle) (m : T.Text) (s : Option T.Str) : Prop :=
  ∃ x, s = some x ∧ X.verify w.key o m x = true

/-- The chance of an event, for a world from `μ` and independent coins from `κ`. -/
def Pr (A : World T → T.Coins → Prop) : ℝ≥0∞ :=
  (X.μ.bind fun w => X.κ.map fun ω => (w, ω)).toOuterMeasure {x | A x.1 x.2}

/-- The events `ord` after step `D` give a string that the verifier accepts on `m`, when parties sign by `sign`. -/
def Signed (sch : Schedule T) (ord : List (Ev T)) (m : T.Text) (sign : World T → T.P → T.Sign) (w : World T)
    (ω : T.Coins) : Prop :=
  X.Accepts w (X.after sch ord (sign w) w ω).orc m (X.after sch ord (sign w) w ω).out
end System

/-- In the events `ord` only new parties outside `F` act. In particular no old party acts. -/
def ActsOutside (F : Finset (Fin T.N)) (ord : List (Ev T)) : Prop :=
  ∀ p pick oks, .act p pick oks ∈ ord → ∃ i ∉ F, p = .new i

/-- The schedule lets no party of `L` take a step, so `L` stays late. -/
def KeepsLate (L : Finset (Fin T.N)) (sch : Schedule T) : Prop :=
  ∀ c : Cfg T, ∀ i ∈ L, ∀ pick oks, sch.at c ≠ .act (.new i) pick oks

/-- The schedule delivers no approval of `m` to anyone. -/
def Unapproved (m : T.Text) (sch : Schedule T) : Prop := ∀ (c : Cfg T) p pick oks, sch.at c = .act p pick oks → m ∉ oks

/-- Some event of `ord` would deliver the message `x` to party `p`. -/
def Delivers (ord : List (Ev T)) (p : T.P) (x : Msg T) : Bool :=
  decide (∃ pick oks, .act p pick oks ∈ ord ∧ pick x.src x.sent = true)

/-- A party of `Z` sent the message `x`. -/
def From (Z : Finset (Fin T.N)) (x : Msg T) : Bool := decide (∃ j ∈ Z, x.src = .new j)

/-- A simulator makes a party's tokens from public data. It is a free function, and its cost counts for the attack. -/
abbrev Sorts.Sim (T : Sorts) := T.Pub → T.P → T.Sign

/-! ## The premises, for one schedule and one order of signing -/
namespace System
variable (X : System T)

/-- **(P1) The others sign.** After step `D` only the new parties outside `F` act, in the public order `ord`. The
chance that the old parties have stopped and yet no signature on `m` comes out is at most `1 - p`. -/
def P1 (F : Finset (Fin T.N)) (m : T.Text) (sch : Schedule T) (ord : List (Ev T)) (p : ℝ≥0∞) : Prop :=
  ActsOutside F ord ∧ X.Pr (fun w ω => X.stopped (X.atD sch w) ∧ ¬ X.Signed sch ord m World.sign w ω) ≤ 1 - p

/-- **(P2) The old parties stop.** The schedule keeps `L` late, and by step `D` the old parties have stopped with
chance at least `1 - δ`. The event `stopped` only marks the runs of which (P1) speaks. -/
def P2 (L : Finset (Fin T.N)) (sch : Schedule T) (δ : ℝ≥0∞) : Prop :=
  KeepsLate L sch ∧ 1 - δ ≤ X.Pr fun w _ => X.stopped (X.atD sch w)

/-- **(P3a) Nothing private arrives from outside.** Of the messages that wait for a late party at step `D`, the order
`ord` delivers only those that parties of `Z` sent, and none from old parties or from those that drop out. A message
with public content counts as a post. -/
def P3a (L Z : Finset (Fin T.N)) (sch : Schedule T) (ord : List (Ev T)) : Prop :=
  ∀ w ∈ X.μ.support, ∀ i ∈ L, ∀ x ∈ (X.atD sch w).queue (.new i), Delivers ord (.new i) x → From Z x

/-- **(P3b) Empty parties.** A party of `L` starts in the fixed state `init`, beside its own signing key, which code
does not read, and nothing waits for it. A decryption key, an older share or a pad would be part of its state. -/
def P3b (L : Finset (Fin T.N)) : Prop :=
  ∀ w ∈ X.μ.support, ∀ i ∈ L,
    w.start.host (.new i) = X.init (.new i) ∧ w.start.minted (.new i) = [] ∧ w.start.queue (.new i) = []

/-- True signing, except that the parties of `L` sign by `sim`. -/
def simFor (L : Finset (Fin T.N)) (sim : T.Sim) (w : World T) (q : T.P) : T.Sign :=
  if ∃ i ∈ L, q = .new i then sim w.pub q else w.sign q

/-- **(S) Tokens can be simulated, at a loss `ε`.** The honest run, read as a distinguisher between true signing
and `sim` for the late parties after step `D`, has advantage at most `ε`. -/
def Simulates (L : Finset (Fin T.N)) (m : T.Text) (sch : Schedule T) (ord : List (Ev T)) (sim : T.Sim)
    (ε : ℝ≥0∞) : Prop :=
  X.Pr (X.Signed sch ord m World.sign) ≤ X.Pr (X.Signed sch ord m (simFor L sim)) + ε

/-- **(V) The verifier does not notice, at a loss `ν`.** The forged string is judged with the true oracles, as they
stand at step `D`. The chance that it passes with the played oracles and fails with the true ones is at most `ν`.
So changes to the oracles by the coalition's own later signing count as a loss too. -/
def Unnoticed (L : Finset (Fin T.N)) (m : T.Text) (sch : Schedule T) (ord : List (Ev T)) (sim : T.Sim)
    (ν : ℝ≥0∞) : Prop :=
  X.Pr (fun w ω => X.Signed sch ord m (simFor L sim) w ω ∧
    ¬ X.Accepts w (X.atD sch w).orc m (X.after sch ord (simFor L sim w) w ω).out) ≤ ν
end System

/-! ## The attack -/

/-- What an attacker holds at step `D` if it holds the network and the parties of `Z`: public data, the oracles,
the clock, the board, for each party of `Z` its state, its waiting messages, its new tokens and its signing, and the
messages from `Z` that still wait for other parties. The attack reads those for late parties. By (P3b) they were
sent during the run, so the attacker recorded them. -/
structure View (T : Sorts) (Z : Finset (Fin T.N)) where
  pub : T.Pub
  orc : T.Oracle
  clock : ℕ
  board : T.Board
  host : Z → T.State
  queue : Z → List (Msg T)
  minted : Z → List (T.Text × T.Token)
  sign : Z → T.Sign
  sent : T.P → List (Msg T)

/-- The view of `Z` at step `D` of the schedule. -/
def System.view (X : System T) (Z : Finset (Fin T.N)) (sch : Schedule T) (w : World T) : View T Z :=
  let c := X.atD sch w
  ⟨w.pub, c.orc, c.clock, c.board, fun i => c.host (.new i), fun i => c.queue (.new i), fun i => c.minted (.new i),
    fun i => w.sign (.new i), fun q => (c.queue q).filter (From Z)⟩

/-- **The attack.** It rebuilds a state from the view: the parties of `Z` as they are, and every other party in the
state `init` with the messages that `Z` sent it. It runs the rule's own code through the events `ord` on one machine,
and returns the string that comes out. The approvals in `ord` are only played, so no operator gives them. -/
def System.replay (X : System T) {Z : Finset (Fin T.N)} (sim : T.Sim) (ord : List (Ev T)) (v : View T Z)
    (ω : T.Coins) : Option T.Str :=
  let pick {α : Type} (inside : Z → α) (outside : T.P → α) : T.P → α := fun q =>
    match q with
    | .new i => if h : i ∈ Z then inside ⟨i, h⟩ else outside q
    | .old _ => outside q
  (run X.rule v.pub (pick v.sign (sim v.pub)) ω ord
    ⟨pick v.host X.init, pick v.queue v.sent, pick v.minted fun _ => [], v.board, v.orc, v.clock, none⟩).out

/-- The chance that an attacker `A`, whose parties follow the rule on the schedule up to step `D`, and which then
reads the view of `Z` and its own coins, outputs a string that the verifier accepts on `m` with the oracles as they
stand at step `D`. -/
def System.forges (X : System T) (Z : Finset (Fin T.N)) (sch : Schedule T) (m : T.Text)
    (A : View T Z → T.Coins → Option T.Str) : ℝ≥0∞ :=
  X.Pr fun w ω => X.Accepts w (X.atD sch w).orc m (A (X.view Z sch w) ω)

/-! ## The claims -/

/-- **The bound, for one schedule.** Let `Z` be the new parties outside `L` and `F`. Under (P1), (P2), (P3), (S) and
(V), the verifier accepts the attack's string on `m` with chance at least `p - δ - ε - ν`. This is a forgery if nobody approved `m` up to step `D`. -/
def Claim : Prop :=
  ∀ (T : Sorts) (X : System T) (L F : Finset (Fin T.N)) (m : T.Text) (sch : Schedule T) (ord : List (Ev T))
    (sim : T.Sim) (p δ ε ν : ℝ≥0∞), p ≤ 1 →
    X.P1 F m sch ord p → X.P2 L sch δ → X.P3a L (L ∪ F)ᶜ sch ord → X.P3b L →
    X.Simulates L m sch ord sim ε → X.Unnoticed L m sch ord sim ν →
    p - δ - ε - ν ≤ X.forges (L ∪ F)ᶜ sch m (X.replay sim ord)

/-- **The class.** A system hands one key to `N` new parties, of whom `f` may be faulty. (P1) holds for every set `F`
of `f` parties and *every* schedule up to a horizon: a late party is not faulty (P4). (P2) holds for every set of `f`
late parties, with approvals from a finite list. (P3) holds for some `f` parties. -/
structure InClass (X : System T) (f : ℕ) (p δ : ℝ≥0∞) where
  /-- The largest number of events before step `D`, so that a world can hold fresh coins for all of them. -/
  horizon : ℕ
  /-- The public order in which the parties outside `F` sign `m` after the schedule. -/
  order : Finset (Fin T.N) → T.Text → Schedule T → List (Ev T)
  signs : ∀ F m sch, F.card = f → sch.D ≤ horizon → Unapproved m sch → X.P1 F m sch (order F m sch) p
  /-- The texts that operators approve up to step `D`. -/
  texts : Finset T.Text
  /-- The schedule that keeps `L` late. -/
  late : Finset (Fin T.N) → Schedule T
  leave : ∀ L, L.card = f → (late L).D ≤ horizon ∧ X.P2 L (late L) δ ∧ ∀ m ∉ texts, Unapproved m (late L)
  /-- The `f` parties that start empty. -/
  empty : Finset (Fin T.N)
  card_empty : empty.card = f
  start : X.P3b empty
  inbox : ∀ F m, X.P3a empty (empty ∪ F)ᶜ (late empty) (order F m (late empty))

/-- The network and the `N - 2f` parties outside the empty ones and `F` forge on `m`, which nobody approved in the
run, with chance at least `b`. -/
def InClass.Falls {X : System T} {f : ℕ} {p δ : ℝ≥0∞} (h : InClass X f p δ) (sim : T.Sim) (F : Finset (Fin T.N))
    (m : T.Text) (b : ℝ≥0∞) : Prop :=
  (h.empty ∪ F)ᶜ.card = T.N - 2 * f ∧ Unapproved m (h.late h.empty) ∧
    b ≤ X.forges (h.empty ∪ F)ᶜ (h.late h.empty) m (X.replay sim (h.order F m (h.late h.empty)))

/-- **The bound, for the class.** Take a system of the class, any `f` parties `F` that are not the empty ones, any
text `m` off the list, and a simulator with (S) and (V). Then `N - 2f` parties forge with chance `p - δ - ε - ν`.
The simulator is free, so the claim says something only if it is efficient: one that inverts keys also fits. -/
def ClaimClass : Prop :=
  ∀ (T : Sorts) (X : System T) (f : ℕ) (p δ ε ν : ℝ≥0∞) (h : InClass X f p δ) (sim : T.Sim) (F : Finset (Fin T.N))
    (m : T.Text), p ≤ 1 → F.card = f → Disjoint h.empty F → m ∉ h.texts →
    X.Simulates h.empty m (h.late h.empty) (h.order F m (h.late h.empty)) sim ε →
    X.Unnoticed h.empty m (h.late h.empty) (h.order F m (h.late h.empty)) sim ν → h.Falls sim F m (p - δ - ε - ν)

/-! ## Ideal tokens

An ideal token is a fresh string that signing enters in a register. The oracles are a hash `H` and the test of the
register. Code may store, test, hash or cut tokens. This also stands for strongly unforgeable signatures that code only
stores, sends and tests, if each signing gives a new one and the string for the verifier holds none: such code cannot
tell them from fresh names, but for a forgery. Lean does not check this step. -/

/-- The types of a model with ideal tokens. The coins of signing are the fresh strings. -/
abbrev Sorts.ideal (N : ℕ) (Old Text Data Token State Coin H Str Pub Key : Type) : Sorts :=
  { N, Old, Text, Data, Token, State, Coin, SignCoin := ℕ → Token,
    Oracle := H × (Party N Old → Text → Token → Bool), Str, Pub, Key }

/-- Ideal signing by party `q`: the `k`-th text gets the `k`-th fresh string, and the test accepts it from now on. -/
def idealSign {N : ℕ} {Old Text Token H : Type} (q : Party N Old) (ms : List Text) (e : ℕ → Token)
    (o : H × (Party N Old → Text → Token → Bool)) : List (Text × Token) × H × (Party N Old → Text → Token → Bool) :=
  let made := ms.zipIdx.map fun x => (x.1, e x.2)
  (made, o.1, fun q' m t => o.2 q' m t || decide (q' = q ∧ (m, t) ∈ made))

/-- **The bound with ideal tokens.** Let all parties sign ideally, and let the verifier read the hash and never the
test. Then `N - 2f` parties forge with chance `p - δ`, and the simulator is ideal signing on the attacker's copy. -/
def ClaimIdeal : Prop :=
  ∀ (N : ℕ) (Old Text Data Token State Coin H Str Pub Key : Type)
    (X : System (.ideal N Old Text Data Token State Coin H Str Pub Key)) (verify : Key → H → Text → Str → Bool)
    (f : ℕ) (p δ : ℝ≥0∞) (h : InClass X f p δ) (F : Finset (Fin N)) (m : Text),
    (∀ w ∈ X.μ.support, w.sign = idealSign) → (∀ k o, X.verify k o = verify k o.1) →
    p ≤ 1 → F.card = f → Disjoint h.empty F → m ∉ h.texts → h.Falls (fun _ => idealSign) F m (p - δ)

end LowerBounds.Resharing
