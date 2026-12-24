import Shamir.Spec.Composition
/-!
# Adaptive corruptions cost the factor of cor:guess

The game is that of RealGame.lean, but it starts with nobody corrupt (Scenario.corrupt is not used). At any time the adversary may corrupt
a member, up to t - 1 in all. Nothing has been erased, so it learns that member's shares, inputs, coins, keys and messages. The proofs are
in Shamir/EndToEnd/Adaptive.lean, and need nothing of the MPC protocol.

**Differences from the paper.** Those in the header of Rep3/Spec/AdaptiveGame.lean. There is one static adversary for each guess.
-/
namespace Faest.Shamir.E2E
open Rep3 (Output)
open Rep3.E2E (Holding)
open Prog hiding pure bind
open List (finRange range)

abbrev Scenario.corrupting (D : Scenario) (c : List D.G.Party) : Scenario := { D with corrupt := c }

namespace Adaptive
variable (D : Scenario) {S : Sig} {G : Group}

/-- The oracles S, and the seeds and pair keys by name. -/
abbrev Keyed (G : Group) (S : Sig) : Sig := ⟨S.Q ⊕ Static.KeyName G, fun | .inl q => S.R q | .inr _ => G.Seed⟩

def drawKeys (G : Group) (S : Sig) : (q : (Keyed G S).Q) → Static.Keyring G → Prog S ((Keyed G S).R q × Static.Keyring G)
  | .inl q, s => .query q fun r => pure (r, s)
  | .inr name, s => Group.lazily (bits _) name s

/-! ## Instances that remember the members' inputs and coins -/

structure Joining (G : Group) where
  pk : PK G.C.P
  ident : Bits
  input : Input
  fresh : StreamId G.n → Seed

structure Run (G : Group) where
  joins : G.Party → Option (Joining G) := fun _ => none
  arrived : G.Party → G.Party → List Msg := fun _ _ => []

/-- The process of a corrupted member is gone. -/
def net (corrupt : List D.G.Party) (job : Job D.G) (R : Run D.G) : Net D.G.n Output where
  proc i := if i ∈ corrupt then none else (R.joins i).map fun j =>
    (D.protocol job j.pk).start D.ids (fun _ => ctrStream D.counter) j.fresh i j.ident j.input
  arrived := R.arrived

def view (corrupt : List D.G.Party) (job : Job D.G) (R : Run D.G) : View D.G.n Output := (net D corrupt job R).view (· ∈ corrupt)

def Run.push (R : Run G) (i j : G.Party) (x : Msg) : Run G :=
  { R with arrived := fun i' j' => if i' = i ∧ j' = j then R.arrived i j ++ [x] else R.arrived i' j' }

/-- As in realBoxes. -/
def step (corrupt : List D.G.Party) (m : Move D.G) (R : Run D.G) : Prog S (Run D.G) :=
  match m.action with
  | .join i ident input => do
    let fresh ← drawStrings D.ids
    pure { R with joins := fun j => if j = i then (R.joins i).or (some ⟨m.pk, ident, input, fresh⟩) else R.joins j }
  | .send c j x => pure (if c ∈ corrupt then R.push c j x else R)
  | .deliver i j => pure ((((net D corrupt m.job R).trace i).sent j)[(R.arrived i j).length]?.elim R (R.push i j))

/-- A way to run an instance, given who is corrupt by now. -/
abbrev Box (G : Group) (S : Sig) := List G.Party → Move G → Run G → Prog (Keyed G S) (View G.n Output × Run G)

def realBox : Box D.G Sig.empty := fun corrupt m R => do
  let R ← step D corrupt m R
  pure (view D corrupt m.job R, R)

/-! ## The game -/

/-- With its keys, this determines everything that a member has ever computed. -/
structure Exposed (G : Group) where
  /-- its shares, if the key was dealt -/
  share : Option G.Triple
  joins : Job G → Option (Joining G)
  /-- for each instance, the messages that have reached it from each member -/
  received : Job G → G.Party → List Msg

inductive Request (G : Group) where
  | call (q : Call G)
  | corrupt (i : G.Party)
  /-- any seed or pair key that a corrupted member holds -/
  | key (name : Static.KeyName G)

abbrev Requests (G : Group) : Sig := ⟨Request G, fun
  | .call q => (Api G).R q
  | .corrupt _ => Option (Exposed G)
  | .key _ => Option G.Seed⟩

/-- It starts with pk if the key is dealt. -/
abbrev Attacker (G : Group) := Option (PK G.C.P) → Prog (Requests G) (Bits × List Bits)

def Request.is (p : Call G → Bool) : Request G → Bool | .call q => p q | _ => false

def Attacker.Bounded (A : Attacker G) (qr qs : Nat) : Prop :=
  ∀ start, (A start).AtMost (Request.is Call.isRequest) qr ∧ (A start).AtMost (Request.is Call.isSign) qs

structure Game (G : Group) where
  /-- in increasing order -/
  corrupt : List G.Party := []
  memory : Memory G := {}
  runs : Job G → Run G := fun _ => {}

def serve (box : Box G S) (corrupt : List G.Party) :
    (q : Need G) → (Job G → Run G) → Prog (Keyed G S) ((Needs G).R q × (Job G → Run G))
  | .box m, runs => do let r ← box corrupt m (runs m.job); pure (r.1, update runs m.job r.2)
  | .key name, runs => .query (.inr name) fun key => pure (key, runs)

def oracles (box : Box D.G S) (owner : Option (Owner D.G)) :
    (q : Request D.G) → Game D.G → Prog (Keyed D.G S) ((Requests D.G).R q × Game D.G)
  | .call q, s => do
    let r ← ((D.corrupting s.corrupt).parties owner q s.memory).simulate (serve box s.corrupt) s.runs
    pure (r.1.1, ⟨s.corrupt, r.1.2, r.2⟩)
  | .corrupt i, s =>
    if D.G.t ≤ s.corrupt.length + 1 then pure (none, s) else
    pure (some ⟨owner.map (·.share i), fun job => (s.runs job).joins i, fun job j => (s.runs job).arrived j i⟩,
      { s with corrupt := (finRange D.G.n).filter fun j => j = i ∨ j ∈ s.corrupt })
  | .key name, s => if name.2.any (· ∈ s.corrupt) then .query (.inr name) fun key => pure (some key, s) else pure (none, s)

/-- Single use, N(msg) and the public key refer to the members that were never corrupted. -/
def wins (owner : Option (Owner D.G)) (strong : Bool) (out : Bits × List Bits) (s : Game D.G) : Bool :=
  (D.corrupting s.corrupt).wins owner strong out { s.memory with votes := s.memory.votes.filter (·.party ∉ s.corrupt) }

def advantage (strong : Bool) (A : Attacker D.G) : Rat := Prog.prob do
  let owner ← D.drawOwner
  let r ← ((A (owner.map (·.pk))).simulate (oracles D (realBox D) owner) {}).simulate (drawKeys D.G _) []
  pure (wins D owner strong r.1.1 r.1.2)

/-! ## The static adversaries

Each corrupts its guess at the start and runs a copy of the game, in which those members are honest until the attacker corrupts them. The
other members of the copy hold junk, and what they send comes from the static game. -/
variable (guess : List D.G.Party)

def static (q : Call G) : Prog (Keyed G (Api G)) ((Api G).R q) := .query (.inl q) .pure

/-- A corrupt member has nothing to deliver, and an honest one cannot be made to send, so this only fetches the view. -/
def look (job : Job D.G) : Prog (Keyed D.G (Api D.G)) (View D.G.n Bits) :=
  let z := D.someone
  if z ∈ guess then static (.deliver job z z) else static (.send job z z [])

def relay (corrupt : List D.G.Party) (m : Move D.G) (R : Run D.G) : Prog (Keyed D.G (Api D.G)) (Run D.G) :=
  match m.action with
  | .join i ident _ => if i ∈ guess then step D corrupt m R else (static (.join m.job i ident)).bind fun _ => pure R
  | .send c j x => if c ∈ corrupt then (static (.send m.job c j x)).bind fun _ => pure (R.push c j x) else pure R
  | .deliver i j =>
    let next (l : List Msg) := l[(R.arrived i j).length]?
    if i ∈ guess then
      (next (((net D corrupt m.job R).trace i).sent j)).elim (pure R) fun x => (static (.send m.job i j x)).bind fun _ => pure (R.push i j x)
    else (look D guess m.job).bind fun v => (static (.deliver m.job i j)).bind fun _ => pure ((next (v.messages i j)).elim R (R.push i j))

/-- The view own for the guessed members, and the static view v for the others. -/
def splice (corrupt : List D.G.Party) (own : View D.G.n Output) (v : View D.G.n Bits) : View D.G.n Output where
  messages i j := if i ∈ guess then own.messages i j else if j ∈ corrupt then v.messages i j else (v.messages i j).map (·.map fun _ => 0)
  status i := if i ∈ guess then own.status i else
    match v.status i with | .waiting => .waiting | .stopped => .stopped | .output opened => .output ⟨opened, fun _ => []⟩

def relayBox : Box D.G (Api D.G) := fun corrupt m R => do
  let R ← relay D guess corrupt m R
  pure (splice D guess corrupt (view D corrupt m.job R) (← look D guess m.job), R)

def copyOwner (start : Dealt G) : Option (Owner G) := start.map fun x => ⟨0, x.1, fun i => (x.2 i).getD default⟩

def pairName (ses : Session D.G) (i j : D.G.Party) : Static.KeyName D.G := (D.pairLabel ses.sid, [(D.G.pair i j).1, (D.G.pair i j).2])

def copy (start : Dealt D.G) (q : Request D.G) (s : Game D.G) : Prog (Keyed D.G (Api D.G)) ((Requests D.G).R q × Game D.G) :=
  let own q := oracles D (relayBox D guess) (copyOwner start) q s
  let pass q := (static q).bind fun r => pure (r, s)
  match q with
  | .call (.round1 ses i Q msg key) =>
    if i ∈ guess then own (.call (.round1 ses i Q msg key)) else
    (mapList (β := D.G.Seed) (fun j => ask (S := Keyed D.G (Api D.G)) (.inr (pairName D ses i j))) guess).bind fun pairKeys =>
      pass (.round1 ses i Q msg fun j => if j ∈ s.corrupt then key j else pairKeys.getD (guess.idxOf j) 0)
  | .call (.round2 ses i msg a m) => if i ∈ guess then own (.call (.round2 ses i msg a m)) else pass (.round2 ses i msg a m)
  | .call (.sign msg rho) => pass (.sign msg rho)
  | q => own q

def guessing (A : Attacker D.G) : Adversary D.G := fun start =>
  (((A (start.map (·.1))).simulate (copy D guess start) {}).simulate (drawKeys D.G _) []).bind (.pure ·.1.1)

/-! ## The statements -/

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => sublists l ++ (sublists l).map (a :: ·)

/-- The sets of fewer than t among n members. -/
def guesses (n t : Nat) : List (List (Fin n)) := (sublists (finRange n)).filter (·.length < t)

def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomial n k + binomial n (k + 1)

/-- The factor of cor:guess. -/
def GuessCount : Prop := (∀ n t, (guesses n t).length = ((range t).map (binomial n)).sum) ∧
  (guesses 5 3).length = 16 ∧ (guesses 21 11).length = 2 ^ 20

def overGuesses (G : Group) (f : List G.Party → Rat) : Rat := (guesses G.n G.t).foldr (f · + ·) 0

def Guessing : Prop := ∀ (D : Scenario) (A : Attacker D.G), 0 < D.G.t →
  (∀ strong, advantage D strong A ≤ overGuesses D.G fun c => (D.corrupting c).advantage strong (guessing D c A)) ∧
  ∀ c qr qs, A.Bounded qr qs → (guessing D c A).Bounded qr qs

/-- The sum of the static bounds. -/
def AdaptiveComposes : Prop := ∀ (D : Scenario) M, D.Standard → D.Realised M (200 / 2 ^ 128) →
  ∀ (A : Attacker D.G) qr qs, A.Bounded qr qs → ∀ strong η, 0 ≤ η →
    advantage D strong A ≤ overGuesses D.G fun c => (D.corrupting c).bound M strong (guessing D c A) qr η

def AdaptiveUnforgeable : Prop := ∀ (D : Scenario) L, (D.running L).Standard → D.ValidMenu L →
  ∀ (A : Attacker D.G) qr qs, A.Bounded qr qs → ∀ strong η, 0 ≤ η → advantage (D.running L) strong A ≤
    overGuesses D.G fun c => ((D.running L).corrupting c).bound (D.simulation L) strong (guessing (D.running L) c A) qr η

/-- Corrupt the members of c at once, and run a static adversary. -/
def atOnce (c : List G.Party) (A : Adversary G) : Attacker G := fun pk => do
  let e ← mapList (β := Option (Exposed G)) (fun i => ask (S := Requests G) (.corrupt i)) c
  (A (pk.map (·, fun i => (e.getD (c.idxOf i) none).bind (·.share)))).lift (S := Api G) fun q => ask (S := Requests G) (.call q)

/-- This game is at least as easy to win as that of RealGame.lean. -/
def StaticIsAdaptive : Prop := ∀ (D : Scenario), ∀ c ∈ guesses D.G.n D.G.t, ∀ (A : Adversary D.G) strong,
  (D.corrupting c).advantage strong A ≤ advantage D strong (atOnce c A)

end Adaptive
end Faest.Shamir.E2E
