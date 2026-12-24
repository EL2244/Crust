import Shamir.Spec.Worlds
import Rep3.Spec.Simulator
/-!
# A member of a larger committee (figure fig:shamir of the paper), after the set-up

Each step is one round, or has no messages. A message lists one element of K for each of its keys. An element of a smaller field is read
from a message by projection.
-/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined
open Rep3.Three (Plan Memory Cell Tosses Secret Pairs productOf element)
open List (finRange range)
variable {n : Nat}

/-- A certification is named by the number of its instruction and its place in a check. -/
abbrev Tag := Nat × Nat

/-- What is shared. q is the number of the instruction of a check. -/
inductive Item where
  | wire (w : Wire)
  | toss (q s k : Nat)
  | reshared (q s : Nat) (slot : Nat × Nat)
  | part (q l : Nat)
  | stock (id : Nat)
  | gamma (c : Tag) (k : Nat)
  /-- e₀ -/
  | pad (c : Tag)
  deriving DecidableEq

abbrev Items := List (Item × Subfield)

/-! ## Layouts. An implementation may order bits as it likes, and choose its own bases. -/

/-- For each coordinate of an element, the bits whose sum it is. -/
abbrev Sums (α : Type) := (coordinate : Nat) → List α

def gather {α : Type} (F : Subfield) (sums : Sums α) (x : α → Bool) : K :=
  F.decode ((range F.size).map fun b => (sums b).foldr (x · ^^ ·) false)

/-- The bits from place a on. -/
def consecutive (a : Nat) : Sums Nat := fun b => [a + b]

/-- A linear map from strings to lists of elements of K. -/
structure Layout where
  count : Nat
  sums : (element : Nat) → Sums Nat

def Layout.element (L : Layout) (x : Bits) (j : Nat) : K := gather .big (L.sums j) (x.getD · false)
def Layout.elements (L : Layout) (x : Bits) : List K := (range L.count).map (L.element x)
/-- The map is injective on strings of this length. -/
def Layout.Keeps (L : Layout) (size : Nat) : Prop := ∀ x y : Bits, x.length = size → y.length = size → L.elements x = L.elements y → x = y
/-- The string, cut into elements. -/
def Layout.plain (size : Nat) : Layout := ⟨(size + 127) / 128, fun j => consecutive (128 * j)⟩

/-- Who adds up the words of each ordinary product. -/
structure Kings (n : Nat) where
  /-- without via, the court of this member does -/
  first : Name → Fin n
  /-- with via, each king gets a piece of the word, a linear function of its coordinates -/
  piece : Name → Fin n → Sums Nat

def Kings.has (king : Kings n) (p : Product) (j : Fin n) : Bool := (range p.field.size).any fun b => !(king.piece p.name j b).isEmpty
def Kings.part (king : Kings n) (p : Product) (j : Fin n) (w : K) : K := gather p.field (king.piece p.name j) ((p.field.encode w).getD · false)
/-- One king for each coordinate. -/
def Kings.each (king : Name → (coordinate : Nat) → Fin n) : Kings n := ⟨(king · 0), fun m j b => if j = king m b then [b] else []⟩

/-- A dealt bit: one bit of one output of a batch that was dealt this many steps ago. A batch is dealt in K, as 128 batches of bits. -/
structure Origin where
  (back batch output bit : Nat)

/-- The bits of one output from o on. -/
def Origin.onwards (o : Origin) : Sums Origin := fun b => [{ o with bit := o.bit + b }]

/-- The randomness of a step, and the form in which it hashes the values of masked products. -/
structure Supply (n : Nat) where
  /-- the bits of a stream that make the value with these indices -/
  place : StreamId n → (item lane plane : Nat) → Sums Nat
  /-- the number of batches that are dealt in this step -/
  batches : Nat
  /-- the dealt bits that make a double sharing -/
  origin : (item : Nat) → Sums Origin
  hashed : Layout

/-- How a certification reads the fresh sharings as elements e₁, e₂, … of K, and the number of the monomial of each. -/
structure Weights extends Layout where
  mono : Nat → Nat

inductive Op (n : Nat) where
  | input (bits : List (Party × Nat)) (u : Supply n)
  /-- double sharings -/
  | draw (l : Items) (u : Supply n)
  /-- the first round of products; via says that the sums go through the kings -/
  | layer (ps : List Product) (king : Kings n) (via : Bool) (u : Supply n)
  /-- the kings announce the sums -/
  | settle (ps : List Product) (king : Kings n) (via : Bool)
  | compare
  | gamma (c : Tag) (s : Nat)
  | certify (c : Tag) (s : Nat) (weights : Weights) (fresh : Items)
  /-- random values of a check, from the stock -/
  | take (l : List (Item × Nat))
  /-- the first round of a reveal in two rounds; the second is op, with parts set -/
  | spread (op : Op n)
  | toss (q : Nat) (p : Plan) (s : Nat) (parts : Bool)
  | reshare (q : Nat) (p : Plan) (ps : List Product) (s : Nat)
  | verify (q : Nat) (p : Plan) (ps : List Product) (parts : Bool)
  /-- before is the number of bits opened so far -/
  | opening (x : List Lin) (before : Nat) (parts : Bool)
  | give (x : Party → List Lin) (before : Party → Nat)

inductive Key (ν : Nat) where
  /-- a plane of the dealing of element k of a batch -/
  | deal (batch : Nat) (k p : Fin ν)
  | input (a : Party) (b : Nat) (p : Fin ν)
  | product (name : Name)
  | sum (j : Nat)
  | plane (group : Nat) (p : Fin ν)
  deriving DecidableEq

structure Committee (n : Nat) where
  scheme : Scheme n
  /-- seeded or dealt double sharings -/
  seeded : Bool
  roles : Roles n
  hash : Msg → K × K

/-! ## The steps of a listing -/

/-- The choices that the figure leaves open. They may depend on the earlier instructions. -/
structure Settings (n : Nat) where
  king : List Instr → Kings n
  via : List Instr → Bool
  plan : List Instr → Plan
  /-- for the inputs, and for each place m of an instruction -/
  first : Supply n
  supply : List Instr → (m : Nat) → Supply n
  /-- the length s of γ, and the weights of a certification of these sharings -/
  vars : List Instr → (m : Nat) → Nat
  weights : List Instr → (m : Nat) → Items → Weights
  /-- what is added to the stock, and what each random value is taken from -/
  refill : List Instr → (m : Nat) → List Nat
  taken : List Instr → Item → Nat
  /-- whether a public reveal takes two rounds -/
  parts : List Instr → (m : Nat) → Bool

def ordinary (ps : List Product) : List Product := ps.filter (!·.masked)
def results (ps : List Product) : Items := (ordinary ps).map fun p => (.wire (.result p.name), p.field)
def inputBits (inputs : Party → Nat) : List (Party × Nat) := (finRange 3).flatMap fun a => (range (inputs a)).map (a, ·)

/-- The wires that have not been certified. -/
def freshWires (inputs : Party → Nat) (before : List Instr) : Items :=
  before.foldl (init := (inputBits inputs).map fun (a, b) => (.wire (.input a b), .F2)) fun l i => match i with
    | .coin j => l ++ [(.wire (.coin j), .F2)]
    | .mask m F => l ++ [(.wire (.mask m), F)]
    | .layer ps => l ++ results ps
    | _ => []

/-- The random values that a check needs at place m. Toss s has place 2s and reshare s has place 2s + 1. -/
def needs (q : Nat) (p : Plan) (m : Nat) : List Item :=
  if m % 2 = 0 then (range (p.tossed (m / 2))).map (.toss q (m / 2))
  else (p.slots (m / 2)).map (.reshared q (m / 2)) ++ if m / 2 = p.folds.length then (range (2 * p.length)).map (.part q) else []

def reveal (parts : Bool) (op : Op n) : List (Op n) := if parts then [.spread op, op] else [op]

def Settings.certify (S : Settings n) (before : List Instr) (m : Nat) (fresh extra : Items) : List (Op n) :=
  let c := (before.length, m)
  let s := S.vars before m
  [.draw (extra ++ (.pad c :: (range s).map (Item.gamma c)).map (·, .big)) (S.supply before m), .compare, .gamma c s,
   .certify c s (S.weights before m (fresh ++ extra)) (fresh ++ extra)]

/-- Place m of a check. The first one certifies the fresh wires, and each refill of the stock is certified. -/
def Settings.stage (S : Settings n) (before : List Instr) (fresh : Items) (m : Nat) : List (Op n) :=
  let q := before.length
  let p := S.plan before
  let extra : Items := (S.refill before m).map fun id => (.stock id, .big)
  (if m = 0 then S.certify before m fresh extra else if extra.isEmpty then [] else S.certify before m [] extra) ++
    .take ((needs q p m).map fun it => (it, S.taken before it)) ::
    if m % 2 = 0 then reveal (S.parts before m) (.toss q p (m / 2) (S.parts before m)) else [.reshare q p (unchecked before) (m / 2)]

def openedBefore (before : List Instr) : Nat := (before.map (·.opens.length)).sum
def givenBefore (before : List Instr) (a : Party) : Nat := (before.map fun i => (i.gives a).length).sum

def Settings.ops (S : Settings n) (inputs : Party → Nat) (before : List Instr) (i : Instr) : List (Op n) :=
  let fresh := freshWires inputs before
  let certify : List (Op n) := if fresh.isEmpty then [] else S.certify before 0 fresh []
  match i with
  | .coin j => [.draw [(.wire (.coin j), .F2)] (S.supply before 0)]
  | .mask m F => [.draw [(.wire (.mask m), F)] (S.supply before 0)]
  | .layer ps => [.layer ps (S.king before) (S.via before) (S.supply before 0), .settle ps (S.king before) (S.via before)]
  | .check =>
    let last := 2 * (S.plan before).folds.length + 3
    (range last).flatMap (S.stage before fresh) ++
      .compare :: reveal (S.parts before last) (.verify before.length (S.plan before) (unchecked before) (S.parts before last))
  | .opening x => certify ++ reveal (S.parts before 0) (.opening x (openedBefore before) (S.parts before 0))
  | .give _ => certify ++ [.give i.gives (givenBefore before)]

/-- The double sharings that a step draws. -/
def Op.draws : Op n → Items | .draw l _ => l | .layer ps .. => results ps | _ => []
def Op.products : Op n → List Product | .layer ps .. => ps | _ => []
def Op.supply : Op n → Supply n | .input _ u | .draw _ u | .layer _ _ _ u => u | _ => ⟨fun _ _ _ _ _ => [], 0, fun _ _ => [], .plain 0⟩
def Op.batches : Op n → Nat | .draw _ u | .layer _ _ _ u => u.batches | _ => 0
/-- The second round of a reveal. -/
def Op.parts : Op n → Bool | .toss _ _ _ b | .verify _ _ _ b | .opening _ _ b => b | _ => false

/-- The private outputs of member j: the slot, the position in it, and the operand. -/
def givenTo (R : Roles n) (x : Party → List Lin) (before : Party → Nat) (j : Fin n) : List (Party × Nat × Lin) :=
  (finRange 3).flatMap fun a => ((x a).mapIdx fun k l => (a, before a + k, l)).filter fun e => R.receiver a e.2.1 = j

namespace Committee
variable (G : Committee n)

abbrev ν : Nat := G.scheme.ν

/-- The sets of n - d members. -/
def quorums : List (BitVec n) := ((range (2 ^ n)).map (BitVec.ofNat n)).filter fun Q => (setOf Q).size = n - G.scheme.d

def ids : List (StreamId n) :=
  (finRange n).flatMap (fun i => .own i :: (finRange n).flatMap fun j => if j = i then [] else [.share i j, .pad i j]) ++
    if G.seeded then G.quorums.map .group else []

def frame (B : Nat) : Frame n := ⟨G.scheme.d, G.roles, G.ids, B, G.hash⟩

/-- How many values the step reveals to member j. -/
def shows (j : Fin n) : Op n → Nat
  | .gamma _ s => s
  | .toss _ p s _ => p.tossed s
  | .verify _ p .. => 2 * p.length + 1
  | .opening x .. => x.length
  | .give x before => (givenTo G.roles x before j).length
  | .spread op => shows j op
  | _ => 0

/-- How many values a vector of n shares or entries carries. -/
def width (op : Op n) : Nat := if op.parts ∨ op matches .spread _ then G.scheme.batch else G.ν
def groups (j : Fin n) (op : Op n) : Nat := (G.shows j op + G.width op - 1) / G.width op

def dealKeys (op : Op n) (i j : Fin n) : List (Key G.ν) :=
  if G.seeded ∨ G.scheme.court i j = false then [] else
    (range op.batches).flatMap fun b => (finRange G.ν).flatMap fun k => (finRange G.ν).map (.deal b k)

/-- The keys of the message from i to j. A member also sends a message to itself, off the network. -/
def keys (op : Op n) (i j : Fin n) : List (Key G.ν) :=
  match op with
  | .input bits _ => (bits.filter fun (a, b) => G.roles.owner a b = i ∧ G.scheme.court i j).flatMap fun (a, b) => (finRange G.ν).map (.input a b)
  | .draw .. => G.dealKeys op i j
  | .layer ps king via _ => G.dealKeys op i j ++
      (ps.filter fun p => p.masked ∨ if via then king.has p j else G.scheme.court (king.first p.name) j).map (.product ·.name)
  | .settle ps king via => ((ordinary ps).filter fun p => via ∧ king.has p i ∧ G.scheme.court i j).map (.product ·.name)
  | .compare => [.sum 0, .sum 1]
  | .certify .. => (finRange G.ν).map (.plane 0)
  | .reshare _ p _ s => (range (p.slots s).length).map .sum
  | op => (range (G.groups j op)).flatMap fun g => (finRange G.ν).map (.plane g)

def link (op : Op n) (i j : Fin n) : Bool := i ≠ j ∧ !(G.keys op i j).isEmpty

end Committee

variable {ν : Nat}

/-- A message, by keys. What is missing is read as 0. -/
def readKey (keys : List (Key ν)) (m : Msg) (key : Key ν) : K := if key ∈ keys then m.getD (keys.idxOf key) 0 else 0

abbrev Inbox (n ν : Nat) := Fin n → Key ν → K

/-! ## Dealings and double sharings -/

/-- A member's streams at one step. -/
structure Source (G : Committee n) where
  i : Fin n
  step : Nat
  supply : Supply n
  streams : Streams n
  input : Input

/-- The element of F with these origins at step r, where x gives each output of each batch of each step. -/
def pick (F : Subfield) (origin : Sums Origin) (r : Nat) (x : (step batch output : Nat) → K) : K :=
  gather F origin fun o => (x (r - o.back) o.batch o.output).val.getLsbD o.bit

/-- A member's shares of both kinds of each element that each dealer has dealt in each batch of each step. -/
structure Pool (n ν : Nat) where
  share : (step batch : Nat) → Fin n → Fin ν → Share ν := fun _ _ _ _ _ => 0
  plus : (step batch : Nat) → Sharing n ν := fun _ _ _ _ => 0

namespace Source
variable {G : Committee n} (s : Source G)

def read (id : StreamId n) (F : Subfield) (t k p : Nat) : K := gather F (s.supply.place id t k p) (s.streams id)

/-- The valid sharing of v whose shares outside the member's court come from its share streams. -/
def deal (F : Subfield) (v : K) (t k : Nat) : Sharing n G.ν := fun j p =>
  (G.scheme.one (G.scheme.court s.i)).scale v j p + G.scheme.filled (G.scheme.court s.i) (fun j p => s.read (.share s.i j) F t k p) j p

def secret (b : Nat) (k : Fin G.ν) : K := s.read (.own s.i) .big b k 0

/-- The dealings in the message to j. -/
def dealing (j : Fin n) : Key G.ν → K
  | .deal b k p => s.deal .big (s.secret b k) b k j p
  | .input a b p => s.deal .F2 (.ofBool ((s.input a).getD b false)) b a j p
  | _ => 0

/-- The member's share of a dealing of j, of which m is the part in j's message. -/
def dealt (F : Subfield) (j : Fin n) (t k : Nat) (m : Share G.ν) : Share G.ν := fun p =>
  if G.scheme.court j s.i then F.proj (m p) else s.read (.share j s.i) F t k p

def inputShare (inbox : Inbox n G.ν) (a : Party) (b : Nat) : Share G.ν :=
  let j := G.roles.owner a b
  s.dealt .F2 j b a fun p => inbox j (.input a b p)

def zeroShare (F : Subfield) (t lane : Nat) : K :=
  sum fun j => if j = s.i then 0 else s.read (if s.i < j then .pad s.i j else .pad j s.i) F t lane 0

def seededShare (F : Subfield) (t : Nat) : Share G.ν := fun p =>
  total G.quorums fun Q => (G.scheme.one (setOf Q)).scale (s.read (.group Q) F t 0 0) s.i p

/-- The additive shares of the batches of this step need no message. -/
def pads (count : Nat) (pool : Pool n G.ν) : (step batch : Nat) → Sharing n G.ν := fun r b j k =>
  let pad (j l : Fin n) := s.read (.pad j l) .big b k 0
  if r = s.step ∧ b < count then (if j = s.i then s.secret b k + sum fun l => if l = j then 0 else pad j l else pad j s.i) else pool.plus r b j k

/-- The pool with the batches of this step. -/
def receive (count : Nat) (pool : Pool n G.ν) (inbox : Inbox n G.ν) : Pool n G.ν where
  share r b j k := if r = s.step ∧ b < count then s.dealt .big j b k fun p => inbox j (.deal b k p) else pool.share r b j k
  plus := s.pads count pool

/-- rᵢ for double sharing number t -/
def double (pool : Pool n G.ν) (F : Subfield) (t : Nat) : Share G.ν :=
  if G.seeded then s.seededShare F t else fun p =>
    pick F (s.supply.origin t) s.step fun r b a => (G.scheme.mix a).eval fun j k => pool.share r b j k p

/-- rᵢ⁺ -/
def additive (plus : Nat → Nat → Sharing n G.ν) (F : Subfield) (t : Nat) : K :=
  if G.seeded then sum (s.seededShare F t) + s.zeroShare F t G.ν else
    pick F (s.supply.origin t) s.step fun r b a => (G.scheme.mix a).eval (plus r b)

/-- The zero share for product number t of a layer. -/
def zero (F : Subfield) (t : Nat) : K := s.zeroShare F t (G.ν + 1)

end Source

/-! ## One step of a member -/

structure Local (n ν : Nat) where
  pool : Pool n ν := {}
  share : Item → Share ν := fun _ _ => 0
  /-- the additive shares -/
  plus : Item → K := fun _ => 0
  pub : Name → K := fun _ => 0
  /-- the sums w of the last layer -/
  heard : Name → K := fun _ => 0
  tosses : Nat → Tosses := fun _ _ _ => 0
  gamma : Tag → Nat → K := fun _ _ => 0
  /-- the member's entries of the codewords of a reveal in two rounds -/
  entry : Nat → Share ν := fun _ _ => 0
  published : Msg := []

def named (ps : List Product) (m : Name) : Option Product := ps.find? (·.name = m)
/-- The words of product m go to kings. -/
def toKings (ps : List Product) (via : Bool) (m : Name) : Bool := via && (named (Three.maskedOf ps) m).isNone

/-- Mⱼ(γ), with the variables given by the binary digits of j -/
def monomial (s : Nat) (γ : Nat → K) (j : Nat) : K := productOf (range s) fun b => if j.testBit b then γ b else 1
def bitCount (fresh : Items) : Nat := (fresh.map (·.2.size)).sum
/-- Σⱼ Mⱼ(γ) eⱼ, where x gives one plane of each sharing -/
def combination (s : Nat) (w : Weights) (γ : Nat → K) (fresh : Items) (x : Item → K) : K :=
  let bits := fresh.flatMap fun e => e.2.encode (x e.1)
  total (range w.count) fun j => monomial s γ (w.mono j) * w.element bits j

structure Me (G : Committee n) extends Source G, Local n G.ν

namespace Me
variable {G : Committee n} (me : Me G)

/-- Apply the map to a plane. The constant is multiplied by the constant polynomial. -/
def get (l : Lin) : Share G.ν := fun p =>
  l ⟨fun w => me.share (.wire w) p, me.pub⟩ + times (!G.scheme.unit me.i p) (l ⟨fun _ => 0, me.pub⟩)

def operand (p : Product) (l : Lin) : Share G.ν := fun k => p.field.proj (me.get l k)

def memory (q : Nat) (ps : List Product) (p : Fin G.ν) : Memory
  | .reshared s slot => me.share (.reshared q s slot) p
  | .part l => me.share (.part q l) p
  | c => Memory.load ps (me.get · p) c

/-- rᵢ and rᵢ⁺ in a step -/
def shamirShare (op : Op n) (inbox : Inbox n G.ν) : Subfield → Nat → Share G.ν := me.double (me.receive op.batches me.pool inbox)
def additiveShare (op : Op n) : Subfield → Nat → K := me.additive (me.pads op.batches me.pool)

/-- wᵢ -/
def word (op : Op n) (p : Product) : K :=
  let ps := op.products
  dot (me.operand p p.x) (me.operand p p.y) + sum (me.operand p p.a) +
    if p.masked then sum (me.share (.wire (.mask p.name))) + me.zero p.field ((ps.map (·.name)).idxOf p.name)
    else me.additiveShare op p.field (((ordinary ps).map (·.name)).idxOf p.name)

def reshareWord (q : Nat) (p : Plan) (ps : List Product) (s : Nat) (slot : Nat × Nat) : K :=
  (sum fun k => Three.inner (p.sum (me.tosses q) s slot) (me.memory q ps k)) + me.plus (.reshared q s slot)

/-- The member's shares of the values that are revealed to j. -/
def secrets (j : Fin n) : Op n → List (Share G.ν)
  | .gamma q s => (range s).map fun k => me.share (.gamma q k)
  | .toss q p s _ => (range (p.tossed s)).map fun k => me.share (.toss q s k)
  | .verify q p ps _ => (p.revealed (me.tosses q)).map fun f k => f (me.memory q ps k)
  | .opening x .. => x.map fun l k => Subfield.F2.proj (me.get l k)
  | .give x before => (givenTo G.roles x before j).map fun e k => Subfield.F2.proj (me.get e.2.2 k)
  | .spread op => secrets j op
  | _ => []

/-- The shares of ν values at a time, combined. The padding is zero. -/
def packed (xs : List (Share G.ν)) (g : Nat) : Share G.ν := fun q => (G.scheme.pack me.i q).eval fun k => xs.getD (g * G.ν + k) fun _ => 0

/-- What j is sent in order to reveal the values with the shares xs. -/
def reveal (op : Op n) (j : Fin n) (xs : List (Share G.ν)) : Key G.ν → K
  | .plane g q =>
    if op matches .spread _ then (G.scheme.extend j q).eval fun m => me.packed xs (g * (G.scheme.d + 1) + m)
    else if op.parts then me.entry g q
    else me.packed xs g q
  | _ => 0

def content (op : Op n) (j : Fin n) (key : Key G.ν) : K :=
  match op, key with
  | .layer ps king via _, .product m => (named ps m).elim 0 fun p => if toKings ps via m then king.part p j (me.word op p) else me.word op p
  | .settle .., .product m => me.heard m
  | .compare, .sum k => if k = 0 then (G.hash me.published).1 else (G.hash me.published).2
  | .reshare q p ps s, .sum k => me.reshareWord q p ps s ((p.slots s).getD k (0, 0))
  | .certify c s w fresh, .plane _ p => me.share (.pad c) p + combination s w (me.gamma c) fresh (me.share · p)
  | op, .plane .. => me.reveal op j (me.secrets j op) key
  | _, key => me.dealing j key

def message (op : Op n) (j : Fin n) : Msg := (G.keys op me.i j).map (me.content op j)

/-- The messages of a round by keys, with the member's own. -/
def inbox (op : Op n) (got : Fin n → Msg) : Inbox n G.ν := fun j =>
  readKey (G.keys op j me.i) (if j = me.i then me.message op j else got j)

end Me

def Inbox.group (inbox : Inbox n ν) (g : Nat) : Sharing n ν := fun j p => inbox j (.plane g p)
def Inbox.total (inbox : Inbox n ν) (F : Subfield) (key : Key ν) : K := sum fun j => F.proj (inbox j key)

/-- The values that a step reveals to member i. -/
def Committee.values (G : Committee n) (i : Fin n) (op : Op n) (inbox : Inbox n G.ν) : List K :=
  ((range (G.groups i op)).flatMap fun g =>
    if op.parts then (finRange _).flatMap fun m => (finRange G.ν).map fun k => (G.scheme.decode m k).eval (inbox.group g)
    else (finRange G.ν).map (G.scheme.unpacked (inbox.group g))).take (G.shows i op)

/-- Each message has one element for each key. -/
def Committee.wellFormed (G : Committee n) (op : Op n) (i : Fin n) (got : Fin n → Msg) : Bool :=
  (finRange n).all fun j => !G.link op j i || (got j).length = (G.keys op j i).length

namespace Me
variable {G : Committee n} (me : Me G) (op : Op n) (inbox : Inbox n G.ν)

def accepts : Bool :=
  let v := ((G.values me.i op inbox).getD · 0)
  ((range (G.groups me.i op)).all fun g =>
    if op.parts then G.scheme.codeword (inbox.group g) else G.scheme.lowDegree (inbox.group g)) &&
  match op with
  | .compare => (finRange n).all fun j => inbox j (.sum 0) = inbox me.i (.sum 0) ∧ inbox j (.sum 1) = inbox me.i (.sum 1)
  | .certify .. => G.scheme.valid (inbox.group 0)
  | .toss _ p 0 _ => !p.stops v
  | .verify _ p .. => v (2 * p.length) = total (range p.length) fun l => v l * v (p.length + l)
  | _ => true

/-- The state with the double sharings of the step. -/
def drawn : Local n G.ν :=
  let find (it : Item) := op.draws.zipIdx.find? (·.1.1 = it)
  { me.toLocal with
    pool := me.receive op.batches me.pool inbox
    share it := (find it).elim (me.share it) fun e => me.shamirShare op inbox e.1.2 e.2
    plus it := (find it).elim (me.plus it) fun e => me.additiveShare op e.1.2 e.2 }

def update : Local n G.ν :=
  let v := ((G.values me.i op inbox).getD · 0)
  let l := me.drawn op inbox
  match op with
  | .input bits _ => { l with share := fun
    | .wire (.input a b) => if (a, b) ∈ bits then me.inputShare inbox a b else fun _ => 0
    | it => l.share it }
  | .layer ps _ _ u =>
    let w (p : Product) := inbox.total p.field (.product p.name)
    let masked m := named (Three.maskedOf ps) m
    { l with
      share := fun
        | .wire (.result m) => (masked m).elim (l.share (.wire (.result m))) fun p k =>
            me.share (.wire (.mask m)) k + G.scheme.unit.scale (w p) me.i k
        | it => l.share it
      pub m := (masked m).elim (l.pub m) w
      heard m := (named ps m).elim 0 w
      published := l.published ++ u.hashed.elements (Three.pack (Three.maskedOf ps) w) }
  | .settle ps king via => { l with share := fun
    | .wire (.result m) => (named (ordinary ps) m).elim (l.share (.wire (.result m))) fun p k =>
        let w (j : Fin n) := if via then p.field.proj (inbox j (.product m)) else times (j = king.first m) (l.heard m)
        l.share (.wire (.result m)) k + sum fun j => (G.scheme.one (G.scheme.court j)).scale (w j) me.i k
    | it => l.share it }
  | .gamma q _ => { l with gamma := fun q' => if q' = q then v else l.gamma q' }
  | .take items =>
    let source (it : Item) := (items.lookup it).elim it .stock
    { l with share := fun it => l.share (source it), plus := fun it => l.plus (source it) }
  | .spread _ => { l with entry := fun g => G.scheme.unpacked (inbox.group g) }
  | .toss q _ s _ => { l with tosses := fun q' s' => if q' = q ∧ s' = s then v else l.tosses q' s' }
  | .reshare q p _ s =>
    let w (k : Nat) := inbox.total .big (.sum k)
    { l with
      share := fun
        | .reshared q' s' slot => fun k => l.share (.reshared q' s' slot) k +
            if q' = q ∧ s' = s ∧ slot ∈ p.slots s then G.scheme.unit.scale (w ((p.slots s).idxOf slot)) me.i k else 0
        | it => l.share it
      published := l.published ++ (range (p.slots s).length).map w }
  | _ => l

def record (out : Output) : Output :=
  let v := G.values me.i op inbox
  match op with
  | .opening .. => ⟨out.opened ++ v.map K.bit, out.given⟩
  | .give x before =>
    let mine := (givenTo G.roles x before me.i).map fun e => (e.1, e.2.1)
    ⟨out.opened, fun a => out.given a ++ (range (x a).length).map fun k =>
      mine.contains (a, before a + k) && K.bit (v.getD (mine.idxOf (a, before a + k)) 0)⟩
  | _ => out

end Me

/-! ## The whole run of a member -/

structure Progress (n ν : Nat) where
  state : Local n ν := {}
  step : Nat := 0
  output : Output := ⟨[], fun _ => []⟩

structure Member (G : Committee n) where
  settings : Settings n
  inputs : Party → Nat
  i : Fin n
  input : Input
  streams : Streams n

namespace Member
variable {G : Committee n} (m : Member G)

def steps (k : Progress n G.ν → Proc n Output) : List (Op n) → Progress n G.ν → Proc n Output
  | [], l => k l
  | op :: ops, l =>
    let me : Me G := ⟨⟨m.i, l.step, op.supply, m.streams, m.input⟩, l.state⟩
    .round (fun j => if G.link op m.i j then some (me.message op j) else none) (G.link op · m.i) fun got =>
      let inbox := me.inbox op got
      if G.wellFormed op m.i got && me.accepts op inbox then steps k ops ⟨me.update op inbox, l.step + 1, me.record op inbox l.output⟩ else .stop

def run : Listing → (before : List Instr) → Progress n G.ν → Proc n Output
  | .done, _, l => .done l.output
  | .step i next, before, l =>
    m.steps (fun l' => run (next (l'.output.opened.drop l.output.opened.length)) (before ++ [i]) l') (m.settings.ops m.inputs before i) l

end Member

/-- What an extended identifier names. -/
structure Choice (n : Nat) where
  listing : Listing
  settings : Settings n

def protocol (G : Committee n) (inputs : Party → Nat) (choice : Bits → Choice n) : Protocol n := fun i ident input streams =>
  let m : Member G := ⟨(choice ident).settings, inputs, i, input, streams⟩
  m.steps (m.run (choice ident).listing []) [.input (inputBits inputs) m.settings.first] {}

/-! ## The hypotheses of the theorem -/

def Settings.opsFrom (S : Settings n) (inputs : Party → Nat) : (before rest : List Instr) → List (Op n)
  | _, [] => []
  | before, i :: rest => S.ops inputs before i ++ S.opsFrom inputs (before ++ [i]) rest

def Settings.path (S : Settings n) (inputs : Party → Nat) (branch : List Instr) : List (Op n) :=
  .input (inputBits inputs) S.first :: S.opsFrom inputs [] branch

/-- Step r, or one without messages after the end. -/
def opAt (path : List (Op n)) (r : Nat) : Op n := path.getD r (.take [])

/-- The step reads an element of F from the stream, with these indices. -/
inductive Committee.Reads (G : Committee n) (op : Op n) : StreamId n → Subfield → (item lane plane : Nat) → Prop where
  | input {bits u a b j} (p : Fin G.ν) : op = .input bits u → (a, b) ∈ bits → G.scheme.court (G.roles.owner a b) j = false →
      Reads G op (.share (G.roles.owner a b) j) .F2 b a p
  | own {b} (i) (k : Fin G.ν) : b < op.batches → Reads G op (.own i) .big b k 0
  | share {b} (i j) (k p : Fin G.ν) : b < op.batches → G.scheme.court i j = false → Reads G op (.share i j) .big b k p
  | pad {b} (i j) (k : Fin G.ν) : b < op.batches → i ≠ j → Reads G op (.pad i j) .big b k 0
  | group {t e} (Q) : G.seeded → op.draws[t]? = some e → Reads G op (.group Q) e.2 t 0 0
  | additive {t e} (i j) : G.seeded → op.draws[t]? = some e → i < j → Reads G op (.pad i j) e.2 t G.ν 0
  | zero {t p} (i j) : op.products[t]? = some p → p.masked → i < j → Reads G op (.pad i j) p.field t (G.ν + 1) 0

def Op.stocked (op : Op n) : List Nat := op.draws.filterMap fun | (.stock id, _) => some id | _ => none
def Op.taken : Op n → List Nat | .take l => l.map (·.2) | _ => []

/-- The random values are independent, the layouts lose nothing, and a certification has distinct non-constant monomials in at most 32
variables. -/
structure Committee.Fits (G : Committee n) (B : Nat) (path : List (Op n)) : Prop where
  inRange : ∀ r s F t k p, G.Reads (opAt path r) s F t k p → ∀ b, b < F.size → ∀ m ∈ (opAt path r).supply.place s t k p b, m < B
  /-- all values that are read from streams can take any values v together, so they are uniform and independent if the streams are -/
  apart : ∀ v : (r : Nat) → StreamId n → (t k p : Nat) → K, ∃ τ : Streams n, ∀ r s F t k p, G.Reads (opAt path r) s F t k p →
    gather F ((opAt path r).supply.place s t k p) (τ s) = F.proj (v r s t k p)
  dealt : G.seeded = false → ∀ r t e, (opAt path r).draws[t]? = some e → ∀ b, b < e.2.size → ∀ o ∈ (opAt path r).supply.origin t b,
    o.back ≤ r ∧ o.batch < (opAt path (r - o.back)).batches ∧ o.output < G.scheme.batch
  /-- the same for the double sharings and the dealt batches -/
  once : G.seeded = false → ∀ v : (r t : Nat) → K, ∃ x, ∀ r t e, (opAt path r).draws[t]? = some e →
    pick e.2 ((opAt path r).supply.origin t) r x = e.2.proj (v r t)
  pieces : ∀ ps king u, .layer ps king true u ∈ path → ∀ p ∈ ordinary ps, ∀ w, (sum fun j => king.part p j w) = p.field.proj w
  hashed : ∀ ps king via u, .layer ps king via u ∈ path → u.hashed.Keeps (Three.packedSize (Three.maskedOf ps))
  stocked : (path.flatMap Op.stocked).Nodup
  taken : (path.flatMap Op.taken).Nodup
  inStock : ∀ r, ∀ id ∈ (opAt path r).taken, id ∈ (path.take r).flatMap Op.stocked
  monomials : ∀ c s w fresh, .certify c s w fresh ∈ path → s ≤ 32 ∧ w.Keeps (bitCount fresh) ∧ ∀ j, j < w.count →
    0 < w.mono j ∧ w.mono j < 2 ^ s ∧ ∀ j', j' < w.count → w.mono j = w.mono j' → j = j'

structure Choice.Valid (C : Choice n) (G : Committee n) (P : Program) (B : Nat) : Prop where
  listing : C.listing.Valid P
  plans : ∀ before after, C.listing.Branch (before ++ .check :: after) → (C.settings.plan before).Valid (unchecked before)
  fits : ∀ branch, C.listing.Branch branch → G.Fits B (C.settings.path P.inputs branch)

end Faest.Shamir
