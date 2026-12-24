import LowerBounds.Copies.Statement.Nonce
/-! # Rejoining admits clones

A signer keeps a prepared nonce, and *spends* it when it releases a response. Two responses on the two branches of a
fork give the key. Suppose that a party can rejoin from its files after a restart, and spend the nonce with the others
while `k` parties are silent. Then a copy of those files is as good as a restart.

**The model.** A *process* runs the code of a party in steps. A step reads the process's state, the messages that the
network delivers, the chain that the process is shown, its clock and a fresh coin, and nothing else. It returns a new
state and messages, each to a party or to the public. Links are private and authenticated: a process learns which party
sent a message, and not which of its processes. A *schedule* lists the steps. The files are copied at a moment when no
message is under way. The fork is given: the claims do not say who makes the blocks of the two branches. They hold for
any two schedules and tapes of coins, and the attack is real if the tapes are fresh draws, independent of each other and of the states at the copy, and the
adversary can produce the schedules, as when their chains hold only what the
run itself has made public.

**The attack.** The adversary corrupts the set `C`, and the files of one honest party `j` are copied. The files may be
sealed, and the second process of `j`, which starts from them, runs unseen like any honest process. Take two ordinary
runs: one of a set `S` on the first branch, and one of a set `S'` on the second branch with `j` restarted from its
files. The attack plays the first schedule and then the second, the second on second processes for `C` and `j`. It
shows the chains of these two runs and no other. All processes run the honest code. The adversary sees the public
messages and those from or to `C`. -/
noncomputable section
namespace LowerBounds.Forks.Clone
open Classical Finset Function MeasureTheory Common
open scoped ENNReal

/-- The code of the parties `P`, the files within a state, the start from files, and the branch of the fork on which a
chain lies. A message to `none` is public. -/
structure Design (P : Type) where
  (State Files Msg Chain Coin : Type)
  step : P → State → List (P × Msg) → Chain → ℕ → Coin → State × List (Option P × Msg)
  files : State → Files
  boot : P → Files → State
  branch : Chain → Bool

variable {P X : Type} (D : Design P)

/-- One step of the process `who`. It gets the waiting messages whose sending process `pick` marks. -/
structure Event (X : Type) where
  who : X
  pick : X → Bool
  chain : D.Chain
  clock : ℕ

/-- All messages sent so far, each with the sending party and the addressee. -/
abbrev Log := List (P × Option P × D.Msg)

/-- A run of the processes `X`: their states, the messages that wait for each party with the sending process, and the
log. -/
structure Cfg (X : Type) where
  state : X → D.State
  queue : P → List (X × D.Msg)
  log : Log D

variable {D}

/-- One step. `owner x` is the party whose code the process `x` runs. -/
def act (owner : X → P) (c : Cfg D X) (e : Event D X) (coin : D.Coin) : Cfg D X :=
  let p := owner e.who
  let inbox := ((c.queue p).filter fun m => e.pick m.1).map fun m => (owner m.1, m.2)
  let r := D.step p (c.state e.who) inbox e.chain e.clock coin
  { state := update c.state e.who r.1
    queue := fun d => ((c.queue d).filter fun m => !(d = p && e.pick m.1)) ++
      (r.2.filter fun m => m.1 = some d).map fun m => (e.who, m.2)
    log := c.log ++ r.2.map fun m => (p, m) }

/-- A schedule, whose steps take the coins of the tape in order. -/
def run (owner : X → P) : List (Event D X) → (ℕ → D.Coin) → Cfg D X → Cfg D X
  | [], _, c => c
  | e :: es, tape, c => run owner es (fun n => tape (n + 1)) (act owner c e (tape 0))

/-- The messages that are public, or go from or to a party of `C`. -/
def view (C : Finset P) (l : Log D) : Log D := l.filter fun m => m.1 ∈ C ∨ ∀ d, m.2.1 = some d → d ∈ C

/-- One process for each party, in the states `s`. If `restart` is set, party `j` starts from its files. -/
def single (s : P → D.State) (j : P) (restart : Bool) : Cfg D P :=
  ⟨fun p => if restart ∧ p = j then D.boot j (D.files (s j)) else s p, fun _ => [], []⟩

/-- The process `(p, false)` is the running process of `p`. The process `(p, true)` is a second one, which for `j` starts
from the files. -/
def doubled (s : P → D.State) (j : P) : Cfg D (P × Bool) :=
  ⟨fun x => if x = (j, true) then D.boot j (D.files (s j)) else s x.1, fun _ => [], []⟩

/-- Only parties of `S` take steps, all on branch `b`, with clocks that start at `t` or later and never fall. -/
def Within (S : Finset P) (b : Bool) (t : ℕ) (es : List (Event D P)) : Prop :=
  (∀ e ∈ es, e.who ∈ S ∧ D.branch e.chain = b ∧ t ≤ e.clock) ∧ es.Pairwise fun e e' => e.clock ≤ e'.clock

/-- What the adversary may schedule: second processes for `C` and `j` alone, and for each process one branch and a clock
that never falls. -/
def Legal (C : Finset P) (j : P) (es : List (Event D (P × Bool))) : Prop :=
  (∀ e ∈ es, e.who.2 = true → e.who.1 ∈ C ∨ e.who.1 = j) ∧
    es.Pairwise fun e e' => e.who = e'.who → D.branch e.chain = D.branch e'.chain ∧ e.clock ≤ e'.clock

/-- A restore in place of a clone: one clock serves all processes, and the first process of `j` takes no step after the
second has started. -/
def Restores (j : P) (es : List (Event D (P × Bool))) : Prop :=
  es.Pairwise fun e e' => e.clock ≤ e'.clock ∧ ¬ (e.who = (j, true) ∧ e'.who = (j, false))

/-- The process of party `p` on the side `s`: the second one on the second side, where there is one. -/
def proc (C : Finset P) (j : P) (s : Bool) (p : P) : P × Bool := (p, s && decide (p ∈ insert j C))

/-- The processes of one side: `φ p` for `p` in `S`. -/
def Mine (S : Finset P) (φ : P → P × Bool) (x : P × Bool) : Prop := x = φ x.1 ∧ x.1 ∈ S

/-- A step of a party as a step of its process on one side, which gets messages of that side alone. -/
def lift (S : Finset P) (φ : P → P × Bool) (e : Event D P) : Event D (P × Bool) :=
  ⟨φ e.who, fun x => decide (Mine S φ x) && e.pick x.1, e.chain, e.clock⟩

/-- The attack: the first schedule on first processes, then the second on second processes where there are any. -/
def attack (C : Finset P) (j : P) (S S' : Finset P) (es es' : List (Event D P)) : List (Event D (P × Bool)) :=
  es.map (lift S (proc C j false)) ++ es'.map (lift S' (proc C j true))

/-- **Two sides.** If `N ≤ 2k + |C| + 1`, two sets of `N - k` parties or more meet in `C` and `j` alone. -/
def Sides : Prop :=
  ∀ (P : Type) [Fintype P] (C : Finset P) (j : P) (k : ℕ), j ∉ C → Fintype.card P ≤ 2 * k + #C + 1 →
    ∃ S S' : Finset P, S ∩ S' = insert j C ∧ Fintype.card P ≤ #S + k ∧ Fintype.card P ≤ #S' + k

/-- **Each side sees its own run**, for all states and coins. The attack is legal and sends the messages of the first run
and then those of the second. If the second run starts no earlier than the first ends, a restore does the same. -/
def Claim : Prop :=
  ∀ (P : Type) (D : Design P) (C : Finset P) (j : P) (S S' : Finset P) (es es' : List (Event D P)) (t t' : ℕ)
    (s : P → D.State) (tape : ℕ → D.Coin), S ∩ S' ⊆ insert j C → Within S false t es → Within S' true t' es' →
    Legal C j (attack C j S S' es es') ∧ ((∀ e ∈ es, e.clock ≤ t') → Restores j (attack C j S S' es es')) ∧
    (run Prod.fst (attack C j S S' es es') tape (doubled s j)).log =
      (run id es tape (single s j false)).log ++ (run id es' (fun i => tape (es.length + i)) (single s j true)).log

/-- The random world `ω`: the short key, the states at the copy, one nonce with its index and its challenge on each
branch, and the coins and the schedule of an ordinary run of a set on a branch. Schedules may depend on the world, as
chains with records do. `read` is the public rule that lists the responses in a view, each with the index of its nonce
and its challenge, and no more of them than the view has messages. No claim counts its cost. -/
structure World (D : Design P) (Ω ι : Type) (n : ℕ) where
  key : Ω → Vec n ℤ
  start : Ω → P → D.State
  index : Ω → ι
  nonce : Ω → Vec n Fq
  challenge : Ω → Bool → Fin 256 → ℤ
  tape : Ω → Bool → ℕ → D.Coin
  schedule : Ω → Finset P → Bool → List (Event D P)
  read : Log D → List (ι × (Fin 256 → ℤ) × Vec n Fq)
  short : ∀ v, (read v).length ≤ v.length

variable {Ω ι : Type} {n : ℕ} (W : World D Ω ι n) (C : Finset P) (j : P) (S S' : Finset P) (ω : Ω)

/-- The challenges differ and have the weight of ML-DSA-65's at most, and the key is short. -/
def World.Conflict : Prop :=
  W.challenge ω false ≠ W.challenge ω true ∧ (∀ b, ∑ k, |W.challenge ω b k| ≤ 49) ∧ size (W.key ω) ≤ 42757

/-- The ordinary run of `S` on branch `b` shows the response on the nonce, with `j` restarted on the second branch. A
response that fails the signer's tests is withheld, and then this fails. -/
def World.Spends (b : Bool) : Prop :=
  (W.index ω, W.challenge ω b, W.nonce ω + scale (W.challenge ω b) (modq (W.key ω))) ∈
    W.read (view C (run id (W.schedule ω S b) (W.tape ω b) (single (W.start ω) j b)).log)

/-- The adversary's candidates. It reads its view after the first half of the attack and the rest of its view at the
end. For each pair of responses with one index it divides, and it can test the result against the public key. -/
def World.candidates : List (Vec n ℚ) :=
  let es := W.schedule ω S false
  let tape := fun i => if i < es.length then W.tape ω false i else W.tape ω true (i - es.length)
  let seen := fun es' => view C (run Prod.fst (attack C j S S' es es') tape (doubled (W.start ω) j)).log
  let v' := (seen (W.schedule ω S' true)).drop (seen []).length
  (W.read (seen [])).flatMap fun r =>
    ((W.read v').filter fun r' => r'.1 = r.1).map fun r' => Copies.extractMod r.2.1 r'.2.1 r.2.2 r'.2.2

/-- The key is among the candidates. Finding it costs two calls of `read` and one division for each candidate. -/
def World.Finds : Prop := (fun i => (W.key ω i : ℚ)) ∈ W.candidates C j S S' ω

/-- **The key.** In each world in which both ordinary runs spend the nonce, the attack finds the key. -/
def Key : Prop :=
  ∀ (P : Type) (D : Design P) (Ω ι : Type) (n : ℕ) (W : World D Ω ι n) (C : Finset P) (j : P) (S S' : Finset P) (ω : Ω),
    S ∩ S' ⊆ insert j C → Within S false 0 (W.schedule ω S false) → Within S' true 0 (W.schedule ω S' true) →
    W.Conflict ω → W.Spends C j S ω false → W.Spends C j S' ω true → W.Finds C j S S' ω

/-- **Rejoining admits clones.** Let `N ≤ 2k + |C| + 1`, and let each set of `N - k` parties with `C` and `j` spend the
nonce on branch `b` outside a set of worlds of measure `δ b`. Then a legal attack misses the key on a set of measure
`δ false + δ true` at most, beside the worlds with no conflict. This says little if responses are often withheld, as
for one nonce of stock ML-DSA, and then `Key` gives the chance that both appear. Parties that only repeat what a chain shows
them meet the premise too, if the schedules put the responses there. Whoever can produce such schedules holds both responses already. -/
def Rejoin : Prop :=
  ∀ (P : Type) [Fintype P] (D : Design P) (Ω ι : Type) (n : ℕ) (W : World D Ω ι n) (C : Finset P) (j : P) (k : ℕ)
    [MeasurableSpace Ω] (μ : Measure Ω) (δ : Bool → ℝ≥0∞), j ∉ C → Fintype.card P ≤ 2 * k + #C + 1 →
    (∀ S, insert j C ⊆ S → Fintype.card P ≤ #S + k → ∀ b,
      (∀ ω, Within S b 0 (W.schedule ω S b)) ∧ μ {ω | ¬ W.Spends C j S ω b} ≤ δ b) →
    ∃ S S', S ∩ S' = insert j C ∧ (∀ ω, Legal C j (attack C j S S' (W.schedule ω S false) (W.schedule ω S' true))) ∧
      μ {ω | ¬ W.Finds C j S S' ω} ≤ μ {ω | ¬ W.Conflict ω} + δ false + δ true

end LowerBounds.Forks.Clone
