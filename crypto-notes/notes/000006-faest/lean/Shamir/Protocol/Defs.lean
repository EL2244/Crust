import Shamir.Spec.Statement
import Rep3.Protocol.Defs
/-! The steps of the proof of Secure, as propositions. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses)
open List (finRange range)
variable {n : Nat}

def Sub (a b : Sent n) : Prop := ∀ c i, a c i <+: b c i

def Op.core : Op n → Op n | .spread op => op | op => op
def Op.isOpening (op : Op n) : Bool := match op.core with | .opening .. | .give .. => true | _ => false

namespace Full
variable {G : Committee n} (F : Full G)

abbrev Honest (i : Fin n) : Prop := F.corrupt i = false

structure Good (C : Choice n) (P : Program) (D : Nat) : Prop where
  laws : G.scheme.Laws
  valid : C.Valid G P D
  few : F.corrupt.size ≤ G.scheme.d
  path : F.path = C.path P.inputs F.out.opened
  same : ∀ s, hidden F.corrupt s = true → ∀ i j, F.streams i s = F.streams j s

/-- The honest member i reaches step r, if all honest messages are delivered and the corrupt members have sent a. -/
def reach (a : Sent n) : Nat → Fin n → Prop
  | 0, i => F.Honest i
  | r + 1, i => reach a r i ∧ r < F.path.length ∧ F.passes r i = true ∧
    ∀ j, G.link (F.op r) j i = true → if F.corrupt j then G.place F.path j i r < (a j i).length else reach a r j

abbrev Seen (n : Nat) := Fin n → Nat → Option (Option (Op n) × (Fin n → Msg))

open Classical in
noncomputable def seen (a : Sent n) : Seen n := fun i r =>
  if F.reach a r i then some (F.path[r]?, fun j => if F.corrupt j ∧ G.link (F.op r) i j then F.message r i j else []) else none

def sharing (r : Nat) (it : Item) : Sharing n G.ν := fun i => (F.state r i).share it
def Consistent (x : Sharing n G.ν) : Prop := ∃ y, G.scheme.valid y = true ∧ ∀ i, F.Honest i → x i = y i
def cells (r q : Nat) (ps : List Product) (c : Cell) : Sharing n G.ν := fun i k => (F.me r i).memory q ps k c
/-- The secret values of a check. -/
def memory (r q : Nat) (ps : List Product) : Memory := fun c => F.worth (F.cells r q ps c)
def errors (r q : Nat) (p : Plan) (ps : List Product) (T : Tosses) : Memory
  | .z t => F.memory r q ps (.z t) + F.memory r q ps (.x t) * F.memory r q ps (.y t)
  | .reshared s slot => F.memory r q ps (.reshared s slot) + Three.inner (p.sum T s slot) (F.memory r q ps)
  | _ => 0

def Coll (a : Sent n) : Prop := ∃ r i j, F.op r = .compare ∧ F.reach a r i ∧ F.reach a r j ∧
  (F.state r i).published ≠ (F.state r j).published ∧ G.hash (F.state r i).published = G.hash (F.state r j).published
def Uncert (a : Sent n) : Prop := ∃ r q s mono fresh i, F.op r = .certify q s mono fresh ∧ F.reach a (r + 1) i ∧
  ∃ e ∈ fresh, ¬ F.Consistent (F.sharing r e.1)
def Miss (a : Sent n) : Prop := ∃ r q p ps b i, F.op r = .verify q p ps b ∧ F.reach a (r + 1) i ∧
  ∃ t, F.memory r q ps (.z t) ≠ F.memory r q ps (.x t) * F.memory r q ps (.y t)
def Bad (a : Sent n) : Prop := F.Coll a ∨ F.Uncert a ∨ F.Miss a

def HasCoins (coins : Nat → Bool) : Prop :=
  ∀ r j u, F.op r = .draw [(.wire (.coin j), .F2)] u → F.worth (F.sharing (r + 1) (.wire (.coin j))) = .ofBool (coins j)

def inputs (P : Program) : (a : Party) → BitVec (P.inputs a) :=
  G.roles.inputs P fun i => if F.corrupt i then extract G P.inputs (F.op 0).supply F.corrupt F.streams F.sent else F.input i

/-- All honest members hold the same published values. -/
def Agreed (r : Nat) : Prop := ∀ i j, F.Honest i → F.Honest j → (F.state r i).pub = (F.state r j).pub

end Full

/-! ## Order, agreement and values -/

structure OrderFacts {G : Committee n} (F : Full G) (P : Program) (a : Sent n) : Prop where
  mono : ∀ r s i, s ≤ r → F.reach a r i → F.reach a s i
  sub : ∀ b r i, Sub a b → F.reach a r i → F.reach b r i
  barrier : ∀ r i j, F.op r = .compare → F.reach a (r + 1) i → F.Honest j → F.reach a r j
  afterCompare : ∀ r i, F.op r = .compare → F.reach a (r + 1) i → supplied G P.inputs F.corrupt a = true
  opening : ∀ r i, (F.op r).isOpening = true → F.reach a r i → supplied G P.inputs F.corrupt a = true
  ends : ∀ i, F.reach a F.path.length i → supplied G P.inputs F.corrupt a = true

def OrderStep : Prop := ∀ n (G : Committee n) (F : Full G) C P D a, F.Good C P D → OrderFacts F P a

structure ValueFacts {G : Committee n} (F : Full G) (P : Program) : Prop where
  /-- two members that accept a public reveal get the same values -/
  sameValues : ∀ r i j, F.Honest i → F.Honest j → (∀ x b, F.op r ≠ .give x b) → (∀ o, F.op r ≠ .spread o) → F.passes r i = true → F.passes r j = true →
    G.values i (F.op r) (F.inbox r i) = G.values j (F.op r) (F.inbox r j)
  /-- equal published lists give equal published values and equal sums in all earlier reshares -/
  published : ∀ r i j, F.Honest i → F.Honest j → (F.state r i).published = (F.state r j).published → (F.state r i).pub = (F.state r j).pub ∧
    ∀ s q p ps k, s < r → F.op s = .reshare q p ps k → ∀ m, m < (p.slots k).length →
      (F.inbox s i).total .big (.sum m) = (F.inbox s j).total .big (.sum m)
  verify : ∀ a r q p ps b i, (F.op r).core = .verify q p ps b → F.reach a r i → ¬ F.Coll a → ¬ F.Uncert a →
    F.Agreed r ∧ (∀ j, F.Honest j → (F.state r j).tosses q = (F.state r i).tosses q) ∧ (∀ c, F.Consistent (F.cells r q ps c)) ∧
    p.stops ((F.state r i).tosses q 0) = false ∧
    p.HasErrors ps ((F.state r i).tosses q) (F.memory r q ps) (F.errors r q p ps ((F.state r i).tosses q)) ∧
    Three.InFields ps (fun t => F.errors r q p ps ((F.state r i).tosses q) (.z t)) ∧
    (F.op r = .verify q p ps b → F.reach a (r + 1) i → p.defect ((F.state r i).tosses q) (F.memory r q ps) = 0)
  agreed : ∀ a r i, (F.op r).isOpening = true → F.reach a r i → ¬ F.Coll a → F.Agreed r
  consistent : ∀ a r i, (F.op r).isOpening = true → F.reach a r i → ¬ F.Coll a → ¬ F.Uncert a → ∀ j k, F.Consistent (F.secret r j k)
  opens : ∀ (coins : BitVec P.coins) a r i, F.HasCoins coins.getLsbD → F.out.opened = (P.run (F.inputs P) coins).opened →
    (F.op r).isOpening = true → F.reach a r i → ¬ F.Bad a → ∀ j k, k < G.shows j (F.op r) →
      F.worth (F.secret r j k) = (G.targets (P.run (F.inputs P) coins) j (F.op r)).getD k 0

def ValueStep : Prop := ∀ n (G : Committee n) (F : Full G) C P D, F.Good C P D → ValueFacts F P

/-! ## Offsets (Step 1 of the paper) -/

structure Offsets (n : Nat) where
  /-- for double sharing t of step r -/
  o : (r t : Nat) → Fin n → K
  /-- for the zero shares of product t of step r -/
  z : (r t : Nat) → Fin n → K
  /-- the honest inputs -/
  x : Party → Nat → Bool

structure Offsets.Fits {G : Committee n} (θ : Offsets n) (F : Full G) (P : Program) : Prop where
  o : ∀ r t i, θ.o r t i = if F.H i then (F.op r).draws[t]?.elim 0 (·.2.proj (θ.o r t i)) else 0
  z : ∀ r t i, θ.z r t i = if F.H i then (F.op r).products[t]?.elim 0 (fun p => if p.masked then p.field.proj (θ.z r t i) else 0) else 0
  sum : ∀ r t, sum (θ.z r t) = 0
  x : ∀ a b, θ.x a b = true → b < P.inputs a ∧ F.Honest (G.roles.owner a b)

/-- The randomness and the inputs of F are those of E with the offsets added. -/
structure Shifted {G : Committee n} (F E : Full G) (θ : Offsets n) : Prop where
  corrupt : F.corrupt = E.corrupt
  path : F.path = E.path
  sent : F.sent = E.sent
  out : F.out = E.out
  double : ∀ r i t e, E.Honest i → (E.op r).draws[t]? = some e → ∀ p,
    (F.me r i).shamirShare (E.op r) (F.inbox r i) e.2 t p = (E.me r i).shamirShare (E.op r) (E.inbox r i) e.2 t p + (G.scheme.one E.H).scale (sum (θ.o r t)) i p
  additive : ∀ r i t e, E.Honest i → (E.op r).draws[t]? = some e → (F.me r i).additiveShare (E.op r) e.2 t = (E.me r i).additiveShare (E.op r) e.2 t + θ.o r t i
  zero : ∀ r i t p, E.Honest i → (E.op r).products[t]? = some p → p.masked = true → (F.source r i).zero p.field t = (E.source r i).zero p.field t + θ.z r t i
  input : ∀ bits u i a b, E.Honest i → E.op 0 = .input bits u → (a, b) ∈ bits → ∀ p,
    (F.source 0 i).inputShare (F.inbox 0 i) a b p = (E.source 0 i).inputShare (E.inbox 0 i) a b p + (G.scheme.one E.H).scale (.ofBool (θ.x a b)) i p
  dealing : ∀ r i c key, E.Honest i → E.corrupt c = true → key ∈ G.keys (E.op r) i c → (F.source r i).dealing c key = (E.source r i).dealing c key

/-- The hidden value of each sharing before step r. -/
def Offsets.hid (θ : Offsets n) (path : List (Op n)) : Nat → Item → K
  | 0, _ => 0
  | r + 1, it =>
    let d := ((opAt path r).draws.zipIdx.find? (·.1.1 = it)).elim (hid θ path r it) fun e => Shamir.sum (θ.o r e.2)
    match opAt path r, it with
    | .take items, it => hid θ path r ((items.lookup it).elim it .stock)
    | .input bits _, .wire (.input a b) => if (a, b) ∈ bits then .ofBool (θ.x a b) else 0
    | .layer ps .., .wire (.result m) => if (named (Three.maskedOf ps) m).isSome then hid θ path r (.wire (.mask m)) else d
    | _, _ => d

def Offsets.hidPlus (θ : Offsets n) (path : List (Op n)) : Nat → Item → Fin n → K
  | 0, _ => fun _ => 0
  | r + 1, it => match opAt path r with
    | .take items => hidPlus θ path r ((items.lookup it).elim it .stock)
    | op => (op.draws.zipIdx.find? (·.1.1 = it)).elim (hidPlus θ path r it) fun e => θ.o r e.2

section
variable {G : Committee n} (F E : Full G) (θ : Offsets n)

structure TwinAt (r : Nat) (i : Fin n) : Prop where
  share : ∀ it p, (F.state r i).share it p = (E.state r i).share it p + (G.scheme.one E.H).scale (θ.hid E.path r it) i p
  plus : ∀ it, (F.state r i).plus it = (E.state r i).plus it + θ.hidPlus E.path r it i
  pub : (F.state r i).pub = (E.state r i).pub
  heard : (F.state r i).heard = (E.state r i).heard
  tosses : (F.state r i).tosses = (E.state r i).tosses
  gamma : (F.state r i).gamma = (E.state r i).gamma
  published : (F.state r i).published = (E.state r i).published
  entry : ∀ q p s, E.op r = .toss q p s true → (F.state r i).entry = (E.state r i).entry

def Twin (r : Nat) : Prop := ∀ i, E.Honest i → TwinAt F E θ r i

/-- The honest messages that change a state are the same in both runs. -/
def Quiet (r : Nat) : Prop := match (E.op r).core with
  | .layer ps .. => ∀ i, E.Honest i → ∀ p ∈ ps, (F.me r i).word (E.op r) p = (E.me r i).word (E.op r) p
  | .reshare q p ps s => ∀ i, E.Honest i → ∀ slot ∈ p.slots s, (F.me r i).reshareWord q p ps s slot = (E.me r i).reshareWord q p ps s slot
  | .toss q p s _ => ∀ k, k < p.tossed s → θ.hid E.path r (.toss q s k) = 0
  | .gamma q s => ∀ k, k < s → θ.hid E.path r (.gamma q k) = 0
  | _ => True

def Calm (r : Nat) (j : Fin n) : Prop := (E.op r).parts = true ∨ match (E.op r).core with
  | .certify .. | .verify .. => ∀ to, F.message r j to = E.message r j to
  | .opening .. | .give .. => E.Agreed r ∨ ∀ w, θ.hid E.path r (.wire w) = 0
  | _ => True

structure Balanced : Prop where
  quiet : ∀ r, Quiet F E θ r
  certify : ∀ r q s mono fresh j, E.op r = .certify q s mono fresh → E.reach E.sent r j → Calm F E θ r j
  verify : ∀ r q p ps b j, (E.op r).core = .verify q p ps b → ¬ E.Coll E.sent → E.reach E.sent r j →
    ∀ to l, l < 2 * p.length → F.secret r to l j = E.secret r to l j
end

def TwinStep : Prop := ∀ n (G : Committee n) (F E : Full G) θ C P D, E.Good C P D → Shifted F E θ →
  ∀ r, (∀ s, s < r → Quiet F E θ s) → Twin F E θ r

def ReachStep : Prop := ∀ n (G : Committee n) (F E : Full G) θ C P D a, E.Good C P D → Shifted F E θ →
  ∀ r, (∀ s, s < r → Quiet F E θ s) → (∀ s j, s < r → E.reach a s j → Calm F E θ s j) →
    (∀ s i, s ≤ r → (F.reach a s i ↔ E.reach a s i)) ∧ ∀ s i, s < r → F.seen a i s = E.seen a i s

def PrivacyStep : Prop := ∀ n (G : Committee n) (F E : Full G) θ C P D, E.Good C P D → F.Good C P D → θ.Fits E P → Shifted F E θ →
  Balanced F E θ → ¬ E.Bad E.sent → (∀ a, Sub a E.sent → F.seen a = E.seen a) ∧ ¬ F.Bad E.sent

/-! ## One instance after its set-up -/

structure Inst (n : Nat) where
  G : Committee n
  P : Program
  C : Choice n
  D : Nat
  laws : G.scheme.Laws
  valid : C.Valid G P D
  corrupt : Members n
  few : corrupt.size ≤ G.scheme.d
  /-- each member's copy of the streams that are not hidden -/
  known : Fin n → Streams n

namespace Inst
variable (I : Inst n)

abbrev Ω := BitVec (I.G.ids.length * I.D)
def streams (σ : I.Ω) (i : Fin n) : Streams n := fun s => if hidden I.corrupt s then cut I.G.ids I.D σ s else I.known i s
def path (out : Output) : List (Op n) := I.C.path I.P.inputs out.opened
def full (σ : I.Ω) (input : Fin n → Input) (sent : Sent n) (out : Output) : Full I.G := ⟨I.corrupt, I.path out, I.streams σ, input, sent, out⟩
def extract (sent : Sent n) : Input := Shamir.extract I.G I.P.inputs I.C.settings.first I.corrupt I.known sent
def supplied (sent : Sent n) : Prop := Shamir.supplied I.G I.P.inputs I.corrupt sent = true
/-- The simulator's run. box is what it is told, as a function of the corrupt inputs. -/
def sim (box : Input → Output) (σ : I.Ω) (sent : Sent n) : Full I.G := I.full σ (fun _ _ => []) sent (box (I.extract sent))

def Adaptive (box : Input → Output) (final : I.Ω → Sent n) : Prop := ∀ σ σ', final σ' = final σ ∨
  ∃ a, Sub a (final σ) ∧ Sub a (final σ') ∧ (I.sim box σ' a).seen a ≠ (I.sim box σ a).seen a

theorem good (σ input sent out) : (I.full σ input sent out).Good I.C I.P I.D :=
  ⟨I.laws, I.valid, I.few, rfl, fun s h i j => by simp only [full, streams] at h ⊢; simp [h]⟩

/-- shift realises every offset by adding a constant to the hidden streams. -/
def Shifts (shift : List (Op n) → Offsets n → I.Ω) : Prop := ∀ σ input input' sent out (θ : Offsets n),
  θ.Fits (I.full σ input sent out) I.P →
  (∀ a b, b < I.P.inputs a → (input' (I.G.roles.owner a b) a).getD b false = ((input (I.G.roles.owner a b) a).getD b false ^^ θ.x a b)) →
  Shifted (I.full (σ ^^^ shift (I.path out) θ) input' sent out) (I.full σ input sent out) θ

def inputs (input : Fin n → Input) (sent : Sent n) : (a : Party) → BitVec (I.P.inputs a) :=
  I.G.roles.inputs I.P fun i => if I.corrupt i then I.extract sent else input i

def real (σ : I.Ω) (input : Fin n → Input) (i : Fin n) : Proc n Output :=
  protocol I.G I.P.inputs (fun _ => I.C) i [] (input i) (I.streams σ i)

end Inst

def OffsetStep : Prop := ∀ n (I : Inst n), ∃ shift, I.Shifts shift

def ExtractStep : Prop := ∀ n (I : Inst n),
  (∀ σ sent, extract I.G I.P.inputs I.C.settings.first I.corrupt (I.streams σ) sent = I.extract sent) ∧
  ∀ a b, Sub a b → I.supplied a → I.extract b = I.extract a

/-- What has been seen depends neither on later messages nor, before the inputs are supplied, on the box. -/
def CausalStep : Prop := ∀ n (I : Inst n) σ input a b b' out out', Sub a b → Sub a b' → (I.supplied a → out' = out) →
  let F := I.full σ input b out
  let F' := I.full σ input b' out'
  F'.seen a = F.seen a ∧ ∀ r i, F.reach a r i → F'.state r i = F.state r i ∧ F'.path.take (r + 1) = F.path.take (r + 1)

def ClashStep : Prop := ∀ n (I : Inst n) σ input a out out', (I.supplied a → out' = out) → (I.full σ input a out).Coll a →
  let x := (I.full σ input a out').clash
  x.1 ≠ x.2 ∧ I.G.hash x.1 = I.G.hash x.2

/-- Step 4 of the paper: a change of variables turns the simulator's run into the one with the true inputs and coins. The inputs of corrupt
members are empty. -/
def CoupleStep : Prop := ∀ n (I : Inst n) (input : Fin n → Input) sent, (∀ i, I.corrupt i = true → input i = fun _ => []) →
  let out (c : BitVec I.P.coins) := I.G.roles.only I.corrupt (I.P.run (I.inputs input sent) c)
  ∃ Ψ : BitVec I.P.coins × I.Ω → I.Ω, Reg Ψ ∧ ∀ c σ,
    let F := I.full (Ψ (c, σ)) input sent (out c)
    let E := I.full σ (fun _ _ => []) sent (out c)
    F.HasCoins c.getLsbD ∧ ∃ θ : Offsets n, θ.Fits E I.P ∧ Shifted F E θ ∧ Balanced F E θ

def CertStep : Prop := ∀ n (I : Inst n) box final, I.Adaptive box final →
  avg (fun σ => ind ((I.sim box σ (final σ)).Uncert (final σ))) ≤ 32 / 2 ^ 128

def MissStep : Prop := ∀ n (I : Inst n) box final, I.Adaptive box final →
  avg (fun σ => let F := I.sim box σ (final σ); ind (F.Miss (final σ) ∧ ¬ F.Coll (final σ) ∧ ¬ F.Uncert (final σ))) ≤ 168 / 2 ^ 128

/-! ## The network -/

def Ready (E : Setting n) (h : List (Action n)) : Prop := allJoined E.corrupt h = true ∧
  (∀ i, E.corrupt i = false → ((joined h i).map (·.1)) = some (identOf E.corrupt h)) ∧
  ∀ c i, E.corrupt c = true → E.corrupt i = false → queue h c i ≠ []

def withOutput (R : Roles n) (o : Output) (v : View n Output) : View n Output :=
  ⟨v.messages, fun i => match v.status i with | .output _ => .output (R.only (· = i) o) | s => s⟩

structure SetupFacts (E : Setting n) (ids : List (StreamId n)) (h : List (Action n)) : Prop where
  real : ∀ π σ, E.real π ids σ h = play E ids (fun i => π i (identOf E.corrupt h) (inputOf h i) (streamsAfter E ids σ h i)) h
  honest : ∀ body body', (∀ i, E.corrupt i = false → body i = body' i) → play E ids body h = play E ids body' h
  hide : ∀ body, play E ids body (h.map Action.hide) = play E ids body h
  idle : ¬ Ready E h → ∀ body body', play E ids body h = play E ids body' h ∧ ∀ i out, (play E ids body h).status i ≠ .output out

def SetupStep : Prop := ∀ n (E : Setting n) ids h, SetupFacts E ids h

/-- Under any schedule, scripted members show no more than seen. -/
def ScriptStep : Prop := ∀ n (G : Committee n) (E : Setting n) ids h (F : Full G), E.corrupt = F.corrupt →
  (∀ F' : Full G, F'.corrupt = F.corrupt → F'.seen (sentOf h) = F.seen (sentOf h) → play E ids F'.body h = play E ids F.body h) ∧
  ∀ i out, (play E ids F.body h).status i = .output out → F.reach (sentOf h) F.path.length i

/-- The actual run is part of the completed run. -/
def AgreeStep : Prop := ∀ n (I : Inst n) (E : Setting n) h σ input sent (coins : BitVec I.P.coins), E.corrupt = I.corrupt →
  let o := I.P.run (I.inputs input sent) coins
  let F := I.full σ input sent (I.G.roles.only I.corrupt o)
  Sub (sentOf h) sent → F.HasCoins coins.getLsbD → ¬ F.Bad sent →
  play E I.G.ids (I.real σ input) h = withOutput I.G.roles o (play E I.G.ids F.body h)

def ReadsStep : Prop := ∀ n (G : Committee n) (P : Program) (choice : Bits → Choice n) (D : Nat), G.scheme.Laws →
  (∀ ident, (choice ident).Valid G P D) → (protocol G P.inputs choice).Reads G.ids D

structure Steps : Prop where
  reads : ReadsStep
  order : OrderStep
  extract : ExtractStep
  causal : CausalStep
  clash : ClashStep
  couple : CoupleStep
  privacy : PrivacyStep
  cert : CertStep
  miss : MissStep
  setup : SetupStep
  script : ScriptStep
  agree : AgreeStep

end Faest.Shamir
