import Rep3.Spec.Statement
import Rep3.Basic.Fields
import Faest.Proof.AvgReg
/-! The steps of the proof of `Secure`, as propositions. -/
namespace Faest.Rep3.Three
open List (range)

/-! ## The check (lemma `lem:check`) -/

def Secret.Additive (f : Secret) : Prop := ∀ M N, f (fun c => M c + N c) = f M + f N

/-- `c + ⟨u, v⟩` in step V5. -/
def Plan.defect (p : Plan) (T : Tosses) (M : Memory) : K := (p.claim T p.folds.length).c M + inner (p.claim T p.folds.length).uv M

/-- `M` holds the values of a check in which the products and reshares have the errors `E`. -/
structure Plan.HasErrors (p : Plan) (ps : List Product) (T : Tosses) (M E : Memory) : Prop where
  operands : ∃ s : State, ∀ t, M (.x t) = Memory.load ps (· s) (.x t) ∧ M (.y t) = Memory.load ps (· s) (.y t)
  z : ∀ t, M (.z t) = M (.x t) * M (.y t) + E (.z t)
  reshared : ∀ s slot, s ≤ p.folds.length → slot ∈ p.slots s → M (.reshared s slot) = inner (p.sum T s slot) M + E (.reshared s slot)

structure CheckFacts (p : Plan) (ps : List Product) : Prop where
  length : ∀ T, (p.claim T p.folds.length).uv.length = p.length
  sumAdditive : ∀ T s slot, ∀ q ∈ p.sum T s slot, q.1.Additive ∧ q.2.Additive
  revealedAdditive : ∀ T, ∀ f ∈ p.revealed T, f.Additive
  /-- a step reads only earlier tosses, the operands and, if it is the last, the random parts -/
  sumTosses : ∀ T T' s, (∀ t, t ≤ s → T t = T' t) → p.sum T s = p.sum T' s
  sumReads : ∀ T s slot (M N : Memory), s ≤ p.folds.length → slot ∈ p.slots s → (∀ t, M (.x t) = N (.x t) ∧ M (.y t) = N (.y t)) →
    (s = p.folds.length → ∀ l, M (.part l) = N (.part l)) → ∀ q ∈ p.sum T s slot, q.1 M = q.1 N ∧ q.2 M = q.2 N
  /-- the vectors of step V5 are the random parts plus functions of the operands -/
  hides : ∀ T l, l < 2 * p.length → ∃ f : Secret, f.OfOperands ∧
    (p.revealed T)[l]? = some fun M => (if l < p.length then p.scale (T 0) l else 1) * M (.part l) + f M
  oblivious : ∀ T M N E, p.stops (T 0) = false → p.HasErrors ps T M E → p.HasErrors ps T N E → p.defect T M = p.defect T N
  complete : ∀ T M, p.stops (T 0) = false → p.HasErrors ps T M (fun _ => 0) → p.defect T M = 0
  /-- `lucky s T E t`: toss `s`, with the value `t`, hides an error -/
  sound : ∃ lucky : Nat → Tosses → Memory → (Nat → K) → Prop,
    (∀ s T T' E E', (∀ t, t < s → T t = T' t) → (∀ t, E (.z t) = E' (.z t)) →
      (∀ t slot, t < s → E (.reshared t slot) = E' (.reshared t slot)) → lucky s T E = lucky s T' E') ∧
    (∀ s T E, s ≤ p.folds.length + 1 → avg (fun v : BitVec (128 * p.tossed s) => ind (lucky s T E (element (toBits v)))) ≤
      ((if s = 0 then 130 else if s = 1 then 28 else 2 : Nat) : Rat) / 2 ^ 128) ∧
    ∀ T M E, p.stops (T 0) = false → p.HasErrors ps T M E → InFields ps (fun t => E (.z t)) → (∃ t, E (.z t) ≠ 0) →
      p.defect T M = 0 → ∃ s, s ≤ p.folds.length + 1 ∧ lucky s T E (T s)

def CheckStep : Prop := ∀ (p : Plan) ps, p.Valid ps → CheckFacts p ps

/-! ## The completed run -/

abbrev Sent := Party → List Bits
def Sub (a b : Sent) : Prop := ∀ i, a i <+: b i

namespace Full
variable (F : Full)

/-- `F` follows a branch of a valid listing, and its strings have the right lengths. -/
structure Good (C : Choice) (P : Program) (B : Nat) : Prop where
  valid : C.Valid P B
  path : F.path = C.path P.inputs F.out.1
  blocks : ∀ j r u, (F.blocks j r u).length = (F.op r).need j u
  got : ∀ i r, (F.got i r).length = ((F.op r).size F.c i).getD 0

/-- In a layer or reshare: what the corrupt party sends to `L`, plus what it should send. -/
def errors (r : Nat) : Bits := F.got (F.c + 2) r ⊻ (F.nominal r).toPrev (F.op r)

/-- The errors of all products before step `r`, and those of the current check. -/
def slips : Nat → (Name → K) × Memory
  | 0 => (fun _ => 0, fun _ => 0)
  | r + 1 =>
    let s := slips r
    match F.op r with
    | .layer ps _ => (fun n => s.1 n + unpack ps (F.errors r) n, s.2)
    | .load ps => (s.1, fun | .z t => ps[t]?.elim 0 (s.1 ·.name) | _ => 0)
    | .reshare p k => (s.1, fun
      | .reshared k' slot => if k' = k then element (F.errors r) ((p.slots k).idxOf slot) else s.2 (.reshared k' slot)
      | c => s.2 c)
    | _ => s

/-- No product before step `r` has an error. -/
def Clean (r : Nat) : Prop := ∀ s ps sh, s < r → F.op s = .layer ps sh → ∀ p ∈ ps, unpack ps (F.errors s) p.name = 0

/-- The secret values of the current check. -/
def memory (r : Nat) : Memory := fun c => (F.left r).nxt.memory c + (F.right r).own.memory c + (F.left r).own.memory c
def tosses (r : Nat) : Tosses := (F.left r).own.tosses

/-- The sum of the three streams in step `r`: a coin, a mask or a toss. -/
def drawn (r : Nat) : Bits := F.blocks F.c r .main ⊻ F.blocks (F.c + 1) r .main ⊻ F.blocks (F.c + 2) r .main

def HasCoins (coins : Nat → Bool) : Prop := ∀ r j G, F.op r = .random (.coin j) G → F.drawn r = [coins j]

/-- The inputs of all three parties. -/
def inputs (P : Program) (i : Party) : BitVec (P.inputs i) :=
  ofBits _ (if i = F.c then F.got (F.c + 2) 0 ⊻ F.blocks (F.c + 1) 0 .main else F.input i)

/-- The value that step `r` reveals to `i`. -/
def secret (r : Nat) (i : Party) : Bits :=
  (F.left r).nxt.secret i (F.op r) ⊻ (F.right r).own.secret i (F.op r) ⊻ (F.left r).own.secret i (F.op r)

/-- The corrupt party has sent `i` the well-formed message `m` for step `r`, or the step has none and `m = []`. -/
def Gets (sent : Sent) (i : Party) (r : Nat) (m : Bits) : Prop :=
  incoming F.path F.c i (sent i) r = some m ∧ m.length = ((F.op r).size F.c i).getD 0

/-- The honest party `i` reaches step `r`, if all honest messages are delivered. -/
def reach (sent : Sent) : Nat → Party → Prop
  | 0, i => i ≠ F.c
  | r + 1, i => reach sent r i ∧ r < F.path.length ∧ (∀ j, j ≠ F.c → ((F.op r).size j i).isSome → reach sent r j) ∧
    ∃ m, F.Gets sent i r m ∧ (F.line i r).accepts m = true

def Reached (sent : Sent) (r : Nat) : Prop := ∃ i, F.reach sent r i

/-- For each party and each step that it reaches: the step, or `none` at the end, and its message to the corrupt party. -/
abbrev Seen := Party → Nat → Option (Option Op × Bits)

open Classical in
noncomputable def seen (sent : Sent) : Seen := fun i r =>
  if F.reach sent r i then some (F.path[r]?, fit (((F.op r).size i F.c).getD 0) (F.line i r).message) else none

/-- The real test of `R` on a tag. -/
def tagOk (r : Nat) (m : Bits) : Bool := (F.right r).tagMatches (F.op r) m ((F.left r).toPrev (F.op r))

/-- A reveal passes the real test of `R` but not the ideal one. -/
def Forged (sent : Sent) : Prop := ∃ r m, ((F.op r).shows (F.c + 1)).isSome ∧ F.reach sent r (F.c + 1) ∧ F.reach sent r (F.c + 2) ∧
  F.Gets sent (F.c + 1) r m ∧ F.tagOk r m = true ∧ ¬ (F.agreed r = true ∧ m = (F.nominal r).toNext (F.op r))

/-- An honest party accepts a check although a product has an error. -/
def Miss (sent : Sent) : Prop := ∃ r p, F.op r = .verify p ∧ F.Reached sent (r + 1) ∧ ¬ F.Clean r

def body (i : Party) : Proc Result := scripted (some F.c) i (F.line i) F.path 0

end Full

/-- The corrupt party has sent its input, or has none. -/
def Supplied (P : Program) (c : Party) (sent : Sent) : Prop := P.inputs c = 0 ∨ sent (c + 2) ≠ []

/-- Before an equivocation, the shares are a sharing of the values with errors. -/
structure ValueFacts (F : Full) (P : Program) : Prop where
  hidden : ∀ r, F.agreed r = true → (F.right r).nxt = (F.left r).own
  pub : ∀ r, F.agreed r = true → (F.left r).nxt.state.pub = (F.left r).own.state.pub ∧ (F.right r).own.state.pub = (F.left r).own.state.pub
  /-- `b` is the first step of a check and `r` its last -/
  errors : ∀ b r p ps, F.op b = .load ps → F.op r = .verify p → r = b + 2 * p.folds.length + 5 → F.agreed r = true →
    p.HasErrors ps (F.tosses r) (F.memory r) (F.slips r).2
  accepts : ∀ r p i m, F.op r = .verify p → m.length = 128 * (2 * p.length + 1) → (F.line i r).accepts m = true →
    p.defect (F.tosses r) (F.memory r) = 0
  opens : ∀ coins : BitVec P.coins, F.HasCoins coins.getLsbD → F.out.1 = (P.run (F.inputs P) coins).opened →
    ∀ r all x i, F.op r = .opening all x → F.agreed r = true → F.Clean r →
      F.secret r i = target F.path i ((P.run (F.inputs P) coins).to i) r

def ValueStep : Prop := ∀ (F : Full) C P B, F.Good C P B → ValueFacts F P

/-! ## One instance after its set-up -/

structure Inst where
  P : Program
  C : Choice
  B : Nat
  valid : C.Valid P B
  c : Party
  /-- the streams other than the hidden one -/
  known : Party → Stream

/-- The hidden stream `σ = σ_{c+2}`, changed so that the coins that `path` draws have the values `coins`. -/
def setCoins {B : Nat} (path : List Op) (c : Party) (known : Party → Stream) (coins : Nat → Bool) (σ : BitVec B) : BitVec B :=
  bvOfFn B fun n => ((range path.length).findSome? fun r =>
    match opAt path r with
    | .random (.coin j) _ =>
      if n = bitsRead (path.take r) (c + 2) then
        some (coins j ^^ known c (bitsRead (path.take r) c) ^^ known (c + 1) (bitsRead (path.take r) (c + 1)))
      else none
    | _ => none).getD (σ.getLsbD n)

namespace Inst
variable (I : Inst)

def streams (σ : BitVec I.B) (j : Party) : Stream := if j = I.c + 2 then σ.getLsbD else I.known j
def path (out : Result) : List Op := I.C.path I.P.inputs out.1
def full (σ : BitVec I.B) (input : Party → Bits) (sent : Sent) (out : Result) : Full := I.C.full I.P.inputs I.c (I.streams σ) input sent out

/-- The simulator's run. `box` is what it is told, as a function of the corrupt party's input. -/
def sim (box : Bits → Result) (σ : BitVec I.B) (sent : Sent) : Full :=
  I.full σ (fun _ => []) sent (box (extract (I.P.inputs I.c) (I.known (I.c + 1)) (sent (I.c + 2))))

/-- `final σ` are the messages that a deterministic environment has sent in the end: it acts differently only after it has seen a difference. -/
def Adaptive (box : Bits → Result) (final : BitVec I.B → Sent) : Prop := ∀ σ σ', final σ' = final σ ∨
  ∃ a, Sub a (final σ) ∧ Sub a (final σ') ∧ (I.sim box σ' a).seen a ≠ (I.sim box σ a).seen a

end Inst

/-- Step 2 of the paper. -/
structure OrderFacts (F : Full) (P : Program) (sent : Sent) : Prop where
  alive : ∀ r, F.Reached sent r → F.dead r = false
  opening : ∀ r all x, F.Reached sent r → F.op r = .opening all x → F.agreed r = true ∧ (¬ F.Miss sent → F.Clean r) ∧ Supplied P F.c sent
  ends : F.Reached sent F.path.length → Supplied P F.c sent

def OrderStep : Prop := ∀ (F : Full) C P B sent, F.Good C P B → OrderFacts F P sent

/-- What has been seen depends neither on later messages nor, before the input is supplied, on the box. -/
def CausalStep : Prop := ∀ (I : Inst) σ input a b out out', Sub a b → (Supplied I.P I.c a → out' = out) →
  (I.full σ input b out').seen a = (I.full σ input a out).seen a

/-- Step 1 of the paper. -/
def TagStep : Prop := ∀ (I : Inst) box final, I.Adaptive box final →
  avg (fun σ => ind ((I.sim box σ (final σ)).Forged (final σ))) ≤ 2 / 2 ^ 128

/-- Step 5 of the paper. -/
def MissStep : Prop := ∀ (I : Inst) box final, I.Adaptive box final →
  avg (fun σ => ind ((I.sim box σ (final σ)).Miss (final σ))) ≤ 168 / 2 ^ 128

/-- Step 4 of the paper: a change of variables turns the simulator's run into the one with the true inputs and coins. -/
def PrivacyStep : Prop := ∀ (I : Inst) input sent out coins, ∃ Ψ : BitVec I.B → BitVec I.B, (∀ σ σ', Ψ σ = Ψ σ' → σ = σ') ∧ ∀ σ,
  let F := I.full (setCoins (I.path out) I.c I.known coins (Ψ σ)) input sent out
  let G := I.full σ (fun _ => []) sent out
  F.seen = G.seen ∧ (F.Forged sent → G.Forged sent) ∧ (F.Miss sent → G.Miss sent)

/-- A uniform stream can be made by drawing the program's coins first, although where they lie depends on what is opened. -/
def CoinStep : Prop := ∀ (I : Inst) input,
  Reg fun x : BitVec I.P.coins × BitVec I.B => setCoins (I.C.path I.P.inputs (I.P.run input x.1).opened) I.c I.known x.1.getLsbD x.2

/-! ## The network -/

def sentOf (h : List Action) : Sent := fun j => (queue h j).drop 2
def identOf (h : List Action) (i : Party) : Bits := ((joined h i).getD ([], [])).1
def inputOf (h : List Action) (i : Party) : Bits := ((joined h i).getD ([], [])).2

/-- All honest parties have joined with one identifier, and the corrupt party has sent them its strings. -/
def Ready (E : Setting) (h : List Action) : Prop := allJoined E.corrupt h = true ∧
  ∀ i, E.corrupt ≠ some i → identOf h i = identOf h E.hidden ∧ (E.corrupt ≠ none → queue h i ≠ [])

def withOutput (o : Output) (v : View Result) : View Result :=
  ⟨v.messages, fun i => match v.status i with | .output _ => .output (o.to i) | s => s⟩

structure SetupFacts (E : Setting) (h : List Action) : Prop where
  real : ∀ π σ, E.real π σ h =
    play E (fun i => π i (identOf h E.hidden) (inputOf h i) (streamsAfter E σ h i) (streamsAfter E σ h (i + 1))) h
  honest : ∀ body body', (∀ i, E.corrupt ≠ some i → body i = body' i) → play E body h = play E body' h
  hide : ∀ body, play E body (h.map Action.hide) = play E body h
  idle : ¬ Ready E h → ∀ body body', play E body h = play E body' h ∧ ∀ i out, (play E body h).status i ≠ .output out

def SetupStep : Prop := ∀ E h, SetupFacts E h

/-- Under any schedule, scripted parties show no more than `seen`. -/
def ScriptStep : Prop := ∀ (E : Setting) h (F : Full), E.corrupt = some F.c →
  (∀ G : Full, G.c = F.c → G.seen (sentOf h) = F.seen (sentOf h) → play E G.body h = play E F.body h) ∧
  ∀ i out, (play E F.body h).status i = .output out → F.reach (sentOf h) F.path.length i

def Inst.real (I : Inst) (σ : BitVec I.B) (input : Party → Bits) (i : Party) : Proc Result :=
  protocol I.P.inputs (fun _ => I.C) i [] (input i) (I.streams σ i) (I.streams σ (i + 1))

/-- The actual run is part of the completed run. -/
def AgreeStep : Prop := ∀ (I : Inst) (E : Setting) h σ input sent (o : Output) (coins : BitVec I.P.coins), E.corrupt = some I.c →
  let F := I.full σ input sent (o.to I.c)
  Sub (sentOf h) sent → F.HasCoins coins.getLsbD → o = I.P.run (F.inputs I.P) coins → ¬ F.Forged sent → ¬ F.Miss sent →
  play E (I.real σ input) h = withOutput o (play E F.body h)

/-- The same if nobody is corrupt. -/
def HonestStep : Prop := ∀ (I : Inst) (E : Setting) h σ input (coins : BitVec I.P.coins), E.corrupt = none →
  let o := I.P.run (fun i => ofBits _ (input i)) coins
  let path := I.C.path I.P.inputs o.opened
  play E (I.real (setCoins path I.c I.known coins.getLsbD σ) input) h =
    withOutput o (play E (fun i => scripted none i (honestLine path (I.streams σ)) path 0) h)

def ReadsStep : Prop := ∀ (P : Program) (choice : Bits → Choice) B, (∀ ident, (choice ident).Valid P B) → (protocol P.inputs choice).Reads B

end Faest.Rep3.Three
