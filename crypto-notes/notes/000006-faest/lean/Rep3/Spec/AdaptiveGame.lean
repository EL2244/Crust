import Rep3.Spec.Composition
/-!
# One adaptive corruption costs a factor of 4 (the last sentence of `thm:e2e`, by `cor:guess`)

The game is that of `RealGame.lean`, with the same honest parties, but it starts with nobody corrupt (`Scenario.corrupt` is not used).
At any time the adversary may corrupt one party. Nothing has been erased, so it learns that party's shares, inputs, coins, keys and
messages, and it plays the party from then on. The proofs are in `Rep3/EndToEnd/Adaptive.lean`, and need nothing of the MPC protocol.

**Differences from the paper,** beyond those listed in `Composition.lean`.
* The adversary may drop or replace messages in flight from the corrupted party, which the paper leaves open. It may also change the
  pair keys that the others share with that party.
* The budget `q_p` counts the sessions that a signer starts while it is honest, as in `app:threshold-model`.
* In the place of one static adversary that guesses at random, there is one for each of the four guesses. It does not give up
  after a wrong guess.
-/
namespace Faest.Rep3.E2E
open Prog hiding pure bind

abbrev Scenario.corrupting (D : Scenario) (c : Option Party) : Scenario := { D with corrupt := c }

namespace Adaptive
variable (D : Scenario) {S : Sig}

/-- The oracles `S`, and the seeds and pair keys by name. -/
abbrev Keyed (C : Ctx) (S : Sig) : Sig := ⟨S.Q ⊕ Static.KeyName (trio C), fun | .inl q => S.R q | .inr _ => (trio C).Seed⟩

/-- As `keys`. -/
def drawKeys (C : Ctx) (S : Sig) :
    (q : (Keyed C S).Q) → Static.Keyring (trio C) → Prog S ((Keyed C S).R q × Static.Keyring (trio C))
  | .inl q, s => .query q fun r => pure (r, s)
  | .inr name, s => Group.lazily (bits _) name s

/-! ## Instances that remember the parties' inputs and coins -/

structure Joining (C : Ctx) where
  pk : PK C.P
  (ident input : Bits)
  fresh : Seed × Seed

structure Run (C : Ctx) where
  joins : Party → Option (Joining C) := fun _ => none
  arrived : Party → Party → List Bits := fun _ _ => []

/-- The process of a corrupted party is gone. -/
def net (corrupt : Option Party) (job : Job) (R : Run D.C) : Net Result where
  proc i := if corrupt = some i then none else
    (R.joins i).map fun j => (D.protocol job j.pk).start (fun _ => ctrStream D.counter) j.fresh i j.ident j.input
  arrived := R.arrived

/-- As in `realBoxes`. -/
def step (corrupt : Option Party) (m : Move D.C) (R : Run D.C) : Prog S (Run D.C) :=
  match m.action with
  | .join i ident input => do
    let fresh := (← bits 256, ← bits 256)
    pure { R with joins := fun j => if j = i then (R.joins i).or (some ⟨m.pk, ident, input, fresh⟩) else R.joins j }
  | .send j x => pure { R with arrived := ((net D corrupt m.job R).send corrupt j x).arrived }
  | .deliver i j => pure { R with arrived := ((net D corrupt m.job R).deliver i j).arrived }

/-- A way to run an instance, given who is corrupt by now. -/
abbrev Box (C : Ctx) (S : Sig) := Option Party → Move C → Run C → Prog (Keyed C S) (View Result × Run C)

def realBox : Box D.C Sig.empty := fun corrupt m R => do
  let R ← step D corrupt m R
  pure ((net D corrupt m.job R).view corrupt, R)

/-! ## The game -/

/-- With its keys, this determines everything that a party has ever computed. -/
structure Exposed (C : Ctx) where
  /-- its shares, if the key was dealt -/
  share : Option (Vector C.K 3)
  joins : Job → Option (Joining C)
  /-- for each instance, the messages that have reached it from each party -/
  received : Job → Party → List Bits

inductive Request (C : Ctx) where
  | call (q : Call C)
  | corrupt (i : Party)
  /-- any seed or pair key that the corrupted party holds -/
  | key (name : Static.KeyName (trio C))

abbrev Requests (C : Ctx) : Sig := ⟨Request C, fun
  | .call q => (Api C).R q
  | .corrupt _ => Option (Exposed C)
  | .key _ => Option (trio C).Seed⟩

/-- It starts with `pk` if the key is dealt. -/
abbrev Attacker (C : Ctx) := Option (PK C.P) → Prog (Requests C) (Bits × List Bits)

def Request.is {C : Ctx} (p : Call C → Bool) : Request C → Bool | .call q => p q | _ => false

def Attacker.Bounded {C : Ctx} (A : Attacker C) (qr qs : Nat) : Prop :=
  ∀ start, (A start).AtMost (Request.is Call.isRequest) qr ∧ (A start).AtMost (Request.is Call.isSign) qs

structure Game (C : Ctx) where
  corrupt : Option Party := none
  memory : Memory C := {}
  runs : Job → Run C := fun _ => {}

def serve {C : Ctx} (box : Box C S) (corrupt : Option Party) :
    (q : Need C) → (Job → Run C) → Prog (Keyed C S) ((Needs C).R q × (Job → Run C))
  | .box m, runs => do let r ← box corrupt m (runs m.job); pure (r.1, update runs m.job r.2)
  | .key name, runs => .query (.inr name) fun key => pure (key, runs)

def oracles (box : Box D.C S) (owner : Option (Owner D.C)) :
    (q : Request D.C) → Game D.C → Prog (Keyed D.C S) ((Requests D.C).R q × Game D.C)
  | .call q, s => do
    let r ← ((D.corrupting s.corrupt).parties owner q s.memory).simulate (serve box s.corrupt) s.runs
    pure (r.1.1, ⟨s.corrupt, r.1.2, r.2⟩)
  | .corrupt i, s =>
    if s.corrupt.isSome then pure (none, s) else
    pure (some ⟨owner.map (·.share i), fun job => (s.runs job).joins i, fun job j => (s.runs job).arrived j i⟩,
      { s with corrupt := some i })
  | .key name, s => if s.corrupt.any (· ∈ name.2) then .query (.inr name) fun key => pure (some key, s) else pure (none, s)

/-- Single use, `N(msg)` and the public key refer to the parties that were never corrupted. -/
def wins (owner : Option (Owner D.C)) (strong : Bool) (out : Bits × List Bits) (s : Game D.C) : Bool :=
  (D.corrupting s.corrupt).wins owner strong out { s.memory with votes := s.memory.votes.filter (s.corrupt ≠ some ·.party) }

def advantage (strong : Bool) (A : Attacker D.C) : Rat := Prog.prob do
  let owner ← D.drawOwner
  let r ← ((A (owner.map (·.pk))).simulate (oracles D (realBox D) owner) {}).simulate (drawKeys D.C _) []
  pure (wins D owner strong r.1.1 r.1.2)

/-! ## The static adversaries

A reader need only check that they are efficient. Each corrupts its `guess` at the start and runs a copy of the game, in which that party
is honest until the attacker corrupts it. The other parties of the copy hold junk, and what they send comes from the static game. -/
variable (guess : Option Party)

def static {C : Ctx} (q : Call C) : Prog (Keyed C (Api C)) ((Api C).R q) := .query (.inl q) .pure

/-- Nobody sends anything to itself, so this only fetches the view. -/
def look {C : Ctx} (job : Job) : Prog (Keyed C (Api C)) (View Bits) := static (.deliver job 0 0)

def relay (corrupt : Option Party) (m : Move D.C) (R : Run D.C) : Prog (Keyed D.C (Api D.C)) (Run D.C) :=
  let N := net D corrupt m.job R
  match m.action with
  | .join i ident _ => if guess = some i then step D corrupt m R else (static (.join m.job i ident)).bind fun _ => pure R
  | .send j x => if corrupt.isSome then (static (.send m.job j x)).bind fun _ => step D corrupt m R else pure R
  | .deliver i j =>
    let next (l : List Bits) := l[(R.arrived i j).length]?
    let push (x : Bits) : Run D.C := { R with arrived := (N.push i j x).arrived }
    if guess = some i then (next (N.sent i j)).elim (pure R) fun x => (static (.send m.job j x)).bind fun _ => pure (push x)
    else (look m.job).bind fun v => (static (.deliver m.job i j)).bind fun _ => pure ((next (v.messages i j)).elim R push)

/-- The view `own` for the guessed party, and the static view `v` for the others. -/
def splice (corrupt : Option Party) (own : View Result) (v : View Bits) : View Result where
  messages i j := if guess = some i then own.messages i j else
    if corrupt = some j then v.messages i j else (v.messages i j).map fun m => List.replicate m.length false
  status i := if guess = some i then own.status i else
    match v.status i with | .waiting => .waiting | .stopped => .stopped | .output opened => .output (opened, [])

def relayBox : Box D.C (Api D.C) := fun corrupt m R => do
  let R ← relay D guess corrupt m R
  pure (splice guess corrupt ((net D corrupt m.job R).view corrupt) (← look m.job), R)

def copyOwner {C : Ctx} (start : Dealt C) : Option (Owner C) := start.map fun x => ⟨0, x.1, fun _ => x.2.getD default⟩

def copy (start : Dealt D.C) (q : Request D.C) (s : Game D.C) : Prog (Keyed D.C (Api D.C)) ((Requests D.C).R q × Game D.C) :=
  let own q := oracles D (relayBox D guess) (copyOwner start) q s
  let pass q := (static q).bind fun r => pure (r, s)
  match q with
  | .call (.round1 ses i Q msg key) =>
    if guess = some i then own (.call (.round1 ses i Q msg key)) else
    let ij := (trio D.C).pair i (guess.getD 0)
    .query (.inr (D.pairLabel (ses.sid D.C), [ij.1, ij.2])) fun pairKey =>
      pass (.round1 ses i Q msg (if s.corrupt.isSome then key else pairKey))
  | .call (.round2 ses i msg a m) => if guess = some i then own (.call (.round2 ses i msg a m)) else pass (.round2 ses i msg a m)
  | .call (.sign msg rho) => pass (.sign msg rho)
  | q => own q

def guessing (A : Attacker D.C) : Adversary D.C := fun start =>
  (((A (start.map (·.1))).simulate (copy D guess start) {}).simulate (drawKeys D.C _) []).bind (.pure ·.1.1)

/-! ## The statements -/

def overGuesses (f : Option Party → Rat) : Rat := f none + f (some 0) + f (some 1) + f (some 2)

/-- The case of `cor:guess` that `thm:e2e` needs: three parties, ideal channels, and any protocol with the set-up of `fig:rep3`. -/
def Guessing : Prop := ∀ (D : Scenario) (A : Attacker D.C),
  (∀ strong, advantage D strong A ≤ overGuesses fun c => (D.corrupting c).advantage strong (guessing D c A)) ∧
  ∀ c qr qs, A.Bounded qr qs → (guessing D c A).Bounded qr qs

/-- `thm:e2e` against an adaptive corruption: the sum of four static bounds. -/
def AdaptiveComposes : Prop := ∀ (D : Scenario) M, D.Standard → D.Realised M (170 / 2 ^ 128) →
  ∀ (A : Attacker D.C) qr qs, A.Bounded qr qs → ∀ strong η, 0 ≤ η →
    advantage D strong A ≤ overGuesses fun c => (D.corrupting c).bound M strong (guessing D c A) qr η

/-- Corrupt `c` at once, and run a static adversary. -/
def atOnce {C : Ctx} (c : Option Party) (A : Adversary C) : Attacker C := fun pk => do
  let e : Option (Exposed C) ← c.elim (pure none) fun i => ask (S := Requests C) (.corrupt i)
  (A (pk.map (·, e.bind (·.share)))).lift (S := Api C) fun q => ask (S := Requests C) (.call q)

/-- This game is at least as easy to win as that of `RealGame.lean`. -/
def StaticIsAdaptive : Prop := ∀ (D : Scenario) c (A : Adversary D.C) strong,
  (D.corrupting c).advantage strong A ≤ advantage D strong (atOnce c A)

end Adaptive
end Faest.Rep3.E2E
