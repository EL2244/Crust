import Mathlib
/-!
# A set-up leaves `f` honest parties out

A set-up gives the parties of a committee their keys or shares. It must finish even if `f` parties have crashed. In
many designs a party that stayed silent is then left out: what a verifier accepts from it is no secret. On a network with no bound on delays, the network can hold back the
messages of `f` honest parties until the set-up ends. To all others this run looks like the run in which these
parties crashed. So the set-up ends in the same way, and leaves `f` honest parties out with nobody faulty.

**The model.** Processes (parties, dealers, the validators of a chain) run code in steps, and all that leaves a
process is a message. Coins are part of the start states. The network orders the steps and picks which waiting
messages a step receives, by sender and time of sending. It never drops a message.
-/
namespace LowerBounds.Seeds.LeftOut

variable {ι S D : Type} [DecidableEq ι]

/-- A message: its sender, the clock when it was sent, and its data. -/
structure Msg (ι D : Type) where
  src : ι
  sent : ℕ
  data : D

/-- The code: from a process, its state, the clock and the messages received, to a new state and messages to send. -/
abbrev Code (ι S D : Type) := ι → S → ℕ → List (Msg ι D) → S × List (ι × D)

/-- The state of a run: each process's state, the messages that wait for it, and the clock. -/
structure Cfg (ι S D : Type) where
  state : ι → S
  queue : ι → List (Msg ι D)
  clock : ℕ

/-- An event: a process takes a step and receives the waiting messages that `pick` selects, or the clock moves on. -/
inductive Ev (ι : Type) where
  | act (p : ι) (pick : ι → ℕ → Bool)
  | tick

/-- The effect of one event. -/
def Cfg.apply (R : Code ι S D) (c : Cfg ι S D) : Ev ι → Cfg ι S D
  | .tick => { c with clock := c.clock + 1 }
  | .act p pick =>
    let r := R p (c.state p) c.clock ((c.queue p).filter fun m => pick m.src m.sent)
    { state := Function.update c.state p r.1
      queue := fun q => (if q = p then (c.queue p).filter (fun m => !pick m.src m.sent) else c.queue q) ++
        (r.2.filter fun x => x.1 = q).map fun x => ⟨p, c.clock, x.2⟩
      clock := c.clock }

/-- A list of events, run in order. -/
def run (R : Code ι S D) (c : Cfg ι S D) (es : List (Ev ι)) : Cfg ι S D := es.foldl (Cfg.apply R) c

/-- The event is a step of a process of `U`. -/
def Ev.by (U : Finset ι) : Ev ι → Bool
  | .act p _ => p ∈ U
  | .tick => false

/-- The same event, but it delivers no message that a process of `U` sent at time `θ` or later. -/
def Ev.hold (U : Finset ι) (θ : ℕ) : Ev ι → Ev ι
  | .act p pick => .act p fun s t => pick s t && !(s ∈ U && θ ≤ t)
  | .tick => .tick

/-- In a *crash run* no process of `U` takes a step. -/
def Crash (U : Finset ι) (es : List (Ev ι)) : Prop := ∀ e ∈ es, e.by U = false

/-- A *hold run* for the crash run `crash`: the processes of `U` take any steps and receive any messages, the
others take the steps of the crash run, and what `U` sends from time `θ` on is not yet delivered to them. -/
def Holds (U : Finset ι) (θ : ℕ) (crash hold : List (Ev ι)) : Prop :=
  hold.filter (fun e => !e.by U) = crash.map (Ev.hold U θ)

/-- The run starts at the time `θ` of the hold: all messages of `U` that wait were sent before. -/
def StartsAt (U : Finset ι) (c : Cfg ι S D) : Prop := ∀ q, ∀ m ∈ c.queue q, m.src ∈ U → m.sent < c.clock

/-- **Held looks like crashed.** The processes outside `U` end in the same states, at the same time, in a crash run
and in each of its hold runs. -/
def ClaimHeld : Prop :=
  ∀ (ι S D : Type) [DecidableEq ι] (R : Code ι S D) (U : Finset ι) (c : Cfg ι S D) (crash hold : List (Ev ι)),
    StartsAt U c → Crash U crash → Holds U c.clock crash hold →
    (∀ p ∉ U, (run R c hold).state p = (run R c crash).state p) ∧ (run R c hold).clock = (run R c crash).clock

/-- A set-up: its code, and what the states at its end fix, namely whether it is complete, the value to open, and
the field that a verifier will accept from each party, by a pin or a public key share. All three are fixed by the
states outside `U`, such as those of the chain and of the dealers. -/
structure SetUp (ι S D Fld Val : Type) (U : Finset ι) where
  code : Code ι S D
  complete : (ι → S) → Prop
  value : (ι → S) → Val
  field : (ι → S) → ι → Fld
  reads : ∀ s s', (∀ p ∉ U, s p = s' p) → (complete s ↔ complete s') ∧ value s = value s' ∧ field s = field s'

/-- The outcome is *final* from the start `c`: once a run is complete, later events keep it complete and change
neither the value nor a field. -/
def SetUp.Final {Fld Val : Type} {U : Finset ι} (X : SetUp ι S D Fld Val U) (c : Cfg ι S D) : Prop :=
  ∀ es later, let s := (run X.code c es).state; let t := (run X.code c (es ++ later)).state
    X.complete s → X.complete t ∧ X.value t = X.value s ∧ X.field t = X.field s

/-- **A set-up leaves honest parties out.** The coins `ω` fix the start and the network's events. The voters are
`V`. The attacker reads the states of `A`, which stand for the chain and the corrupt processes. Suppose that for all
coins the outcome is final, the set-up completes in a run with `U` crashed, `opn` then opens the value from the fields
of any `q` voters, and `late` computes the fields of `U` from what the attacker reads. Then in each hold run, where
nobody has crashed, the set-up completes, and `opn` opens the value from the fields of the corrupt voters `C` and of
any `q - |C| - |U|` others. This stays so after any later events, which may deliver the held messages.

The programs `opn` and `late` are fixed before the coins. The claim has content if the value varies with the coins
and `A` holds no more than the attacker's true view. With one choice of coins, constants meet both premises. The
cost of these programs is not counted: some `late` exists whenever the attacker's view fixes the fields of `U`, as binding pins or ciphertexts on
the chain do. So the claim gives a bounded attack only if `opn` and `late` are efficient. -/
def ClaimLeftOut : Prop :=
  ∀ (ι S D Fld Val Ω : Type) [DecidableEq ι] (V U A C R : Finset ι) (X : SetUp ι S D Fld Val U) (q : ℕ)
    (opn : (A → S) → Finset ι → (ι → Fld) → Val) (late : (A → S) → ι → Fld)
    (start : Ω → Cfg ι S D) (crash hold : Ω → List (Ev ι)),
    let s := fun ω => (run X.code (start ω) (crash ω)).state
    let s' := fun ω => (run X.code (start ω) (hold ω)).state
    Disjoint A U → C ∪ U ∪ R ⊆ V → Disjoint C U → Disjoint (C ∪ U) R → C.card + U.card + R.card = q →
    (∀ ω, StartsAt U (start ω) ∧ Crash U (crash ω) ∧ Holds U (start ω).clock (crash ω) (hold ω)) →
    (∀ ω, X.Final (start ω) ∧ X.complete (s ω)) →
    (∀ ω, ∀ Q ⊆ V, ∀ x, Q.card = q → (∀ i ∈ Q, x i = X.field (s ω) i) → opn (fun a => s ω a) Q x = X.value (s ω)) →
    (∀ ω, ∀ i ∈ U, X.field (s ω) i = late (fun a => s ω a) i) →
    ∀ ω later, let t := (run X.code (start ω) (hold ω ++ later)).state
      X.complete t ∧ ∀ x : ι → Fld, (∀ i ∈ C ∪ R, x i = X.field t i) →
        opn (fun a => s' ω a) (C ∪ U ∪ R) (fun i => if i ∈ U then late (fun a => s' ω a) i else x i) = X.value t

/-- **Dropping the late parties from the committee.** From `3f + 1` candidates with `f` corrupt, drop `k` honest
ones. The smaller committee of `n` parties bears `(n - 1)/3` faults. Its quorum exceeds the honest parties that
remain, so the corrupt ones can halt it. Two of its quorums can meet in `f` or fewer parties, all corrupt,
exactly when `k = 3` or `k ≥ 5`. The claim is the two inequalities on numbers. -/
def ClaimDrop : Prop :=
  ∀ f k : ℕ, 1 ≤ k → k ≤ f → let n := 3 * f + 1 - k; let quorum := n - (n - 1) / 3
    2 * f + 1 - k < quorum ∧ (2 * quorum - n ≤ f ↔ k = 3 ∨ 5 ≤ k)

end LowerBounds.Seeds.LeftOut
