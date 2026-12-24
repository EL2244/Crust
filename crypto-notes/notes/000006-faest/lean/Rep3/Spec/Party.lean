import Rep3.Spec.Check
import Rep3.Spec.Network
/-!
# A party of the three-party protocol (figure `fig:rep3` of the paper), after the set-up

Messages are strings of bits, and each stream is read in sequence. Where the figure leaves the order of bits open, this file fixes one.
Party `i` holds the shares and the streams with indices `i` and `i + 1`.
-/
namespace Faest.Rep3.Three
open List (range)

/-! ## Strings -/

def xorBits (a b : Bits) : Bits := List.zipWith (· ^^ ·) a b
scoped infixl:65 " ⊻ " => xorBits

/-- Cut to `n` bits, or padded with zeros. -/
def fit (n : Nat) (l : Bits) : Bits := (range n).map (l.getD · false)

def elements (l : List K) : Bits := l.flatMap (toBits ·.val)
/-- Element `n` of a string that is cut into elements of `K`. -/
def element (l : Bits) (n : Nat) : K := ⟨ofBits 128 (l.drop (128 * n))⟩

/-- One element of its field for each product. -/
def pack (ps : List Product) (f : Product → K) : Bits := ps.flatMap fun p => p.field.encode (f p)
def packedSize (ps : List Product) : Nat := (ps.map (·.field.size)).sum
/-- The element for the product `n` in such a string. -/
def unpack : List Product → Bits → Name → K
  | [], _, _ => 0
  | p :: ps, l, n => if p.name = n then p.field.decode l else unpack ps (l.drop p.field.size) n

def maskedOf (ps : List Product) : List Product := ps.filter (·.masked)
/-- The part of a layer's message that belongs to its masked products. -/
def maskedPart (ps : List Product) (w : Bits) : Bits := pack (maskedOf ps) (unpack ps w ·.name)

/-- `h(y)`. The keys are the 16 elements `d` and then the `e`. -/
def hash (keys y : Bits) : K :=
  total (range ((y.length + 127) / 128)) fun j => element keys (16 + j / 16) * element keys (j % 16) * element y j
def keySize (bits : Nat) : Nat := 128 * (16 + (bits + 2047) / 2048)

/-- The choices that the figure leaves open in a layer. -/
structure Manner where
  /-- whether a product outside `F₂` uses `[x]ᵢ [y]ᵢ` -/
  shamir : Product → Bool
  /-- the published values may be rewritten for the hash, with `extra` more bits -/
  form : Bits → Bits := id
  extra : Nat := 0

def Manner.hashed (m : Manner) (v : Bits) : Bits := if v = [] then [] else fit (v.length + m.extra) (m.form v)
/-- The rewriting is injective on strings of `n` bits. -/
def Manner.Keeps (m : Manner) (n : Nat) : Prop := ∀ x y : Bits, x.length = n → y.length = n → m.hashed x = m.hashed y → x = y

/-! ## The steps of a listing. Each is one round, or has no messages. -/

inductive Op where
  | input (sizes : Party → Nat)
  /-- a coin or a mask -/
  | random (w : Wire) (F : Subfield)
  | layer (ps : List Product) (manner : Manner)
  /-- start a check of these products -/
  | load (ps : List Product)
  | toss (p : Plan) (s : Nat)
  | reshare (p : Plan) (s : Nat)
  /-- draw the random parts -/
  | parts (p : Plan)
  /-- step V5 -/
  | verify (p : Plan)
  /-- the empty messages -/
  | sync
  /-- reveal `x i` to party `i`, as a value opened to all or as a private output -/
  | opening (toAll : Bool) (x : Party → Option (List Lin))

/-- The choices that the figure leaves open. They may depend on the earlier instructions. -/
structure Settings where
  /-- the share to which constants are added -/
  fixed : Party
  manner : List Instr → Manner
  plan : List Instr → Plan

def Plan.ops (p : Plan) (ps : List Product) : List Op :=
  let f := p.folds.length
  [.load ps, .toss p 0] ++ ((range f).flatMap fun s => [.reshare p s, .toss p (s + 1)]) ++
    [.parts p, .reshare p f, .toss p (f + 1), .verify p]

/-- The empty messages, if there has been no check or opening yet. -/
def syncOps (before : List Instr) : List Op := if before.any fun i => (i matches .check) || i.isOpening then [] else [.sync]

def Settings.ops (S : Settings) (before : List Instr) : Instr → List Op
  | .coin j => [.random (.coin j) .F2]
  | .mask n F => [.random (.mask n) F]
  | .layer ps => [.layer ps (S.manner before)]
  | .check => (S.plan before).ops (unchecked before)
  | .opening x => syncOps before ++ [.opening true fun _ => some x]
  | .give x => syncOps before ++ [.opening false x]

/-- A step reads from a stream, in this order: shares and the pads of messages, the pad `b` of a reveal, and the keys of a hash. -/
inductive Use where | main | pad | keys
  deriving DecidableEq

namespace Op

/-- The length of the value that is revealed to party `i`, if there is one. -/
def shows (i : Party) : Op → Option Nat
  | .toss p s => some (128 * p.tossed s)
  | .opening _ x => (x i).map (·.length)
  | _ => none

/-- How many bits both holders read from `σ_j`. -/
def need (j : Party) : Op → Use → Nat
  | .input sizes, .main => sizes (j + 2)
  | .random _ F, .main => F.size
  | .layer ps _, .main => packedSize ps
  | .toss p s, .main => 128 * p.tossed s
  | .reshare p s, .main => 128 * (p.slots s).length
  | .parts p, .main => 128 * (2 * p.length)
  | _, .main => 0
  | op, .pad => (op.shows (j + 1)).elim 0 fun _ => 128
  | .layer ps m, .keys => if (maskedOf ps).isEmpty then 0 else keySize (packedSize (maskedOf ps) + m.extra)
  | op, .keys => (op.shows (j + 2)).elim 0 keySize

def start (op : Op) (j : Party) : Use → Nat | .main => 0 | .pad => op.need j .main | .keys => op.need j .main + op.need j .pad
def reads (op : Op) (j : Party) : Nat := op.need j .main + op.need j .pad + op.need j .keys

/-- The bits that the step reads, if `used` bits of `σ = σ_j` have been read before. -/
def draw (op : Op) (j : Party) (σ : Stream) (used : Nat) (u : Use) : Bits := (range (op.need j u)).map fun n => σ (used + op.start j u + n)

/-- The length of the message from `P_i` to `P_{i-1}`, if there is one. -/
def sizeToPrev (i : Party) : Op → Option Nat
  | .input sizes => if sizes i = 0 then none else some (sizes i)
  | .layer ps _ => some (packedSize ps)
  | .reshare p s => some (128 * (p.slots s).length)
  | .verify p => some (128 * (2 * p.length + 1))
  | .sync => some 0
  | op => (op.shows (i + 2)).map fun _ => 128

/-- The length of the message from `P_i` to `P_{i+1}`, if there is one. -/
def sizeToNext (i : Party) : Op → Option Nat
  | .layer ps _ => if (maskedOf ps).isEmpty then none else some (packedSize (maskedOf ps))
  | .verify p => some (128 * (2 * p.length + 1))
  | .sync => some 0
  | op => (op.shows (i + 1)).map (· + 128)

/-- Party `i` sends those of the two messages that the step has, waits for its own, and stops if one has the wrong length. -/
def round {α : Type} (op : Op) (i : Party) (toPrev toNext : Bits) (k : (fromPrev fromNext : Bits) → Proc α) : Proc α :=
  let fromPrev := op.sizeToNext (i + 2)
  let fromNext := op.sizeToPrev (i + 1)
  .round ((op.sizeToPrev i).map fun _ => toPrev) ((op.sizeToNext i).map fun _ => toNext) fromPrev.isSome fromNext.isSome fun a b =>
    if a.length = fromPrev.getD 0 ∧ b.length = fromNext.getD 0 then k a b else .stop

end Op

/-! ## What a party keeps for one index `j` -/

/-- The shares `x_j` and the running sum `H_j`, with a copy of the party's published and tossed values. For a masked product too,
`.result` holds the share of `z + a`, but only the check reads it. -/
structure Share where
  state : State := ⟨fun _ => 0, fun _ => 0⟩
  memory : Memory := fun _ => 0
  tosses : Tosses := fun _ _ => 0
  H : K := 0

/-- The same during a step, with the bits that it reads from `σ_j`. -/
structure Hand extends Share where
  (j fixed : Party)
  drawn : Use → Bits

namespace Hand
variable (h : Hand)

/-- Apply the map to the share, with the constant only if it is the fixed one. -/
def get (l : Lin) : K := l h.state + if h.j = h.fixed then 0 else l ⟨fun _ => 0, h.state.pub⟩
def operand (p : Product) (l : Lin) : K := p.field.proj (h.get l)
def mask (p : Product) : K := if p.masked then h.state.val (.mask p.name) else 0

/-- The share of the value that is revealed to party `i`. -/
def secret (i : Party) : Op → Bits
  | .toss .. => h.drawn .main
  | .opening _ x => ((x i).getD []).map fun l => K.bit (h.get l)
  | _ => []

/-- `b + h_j(x) + H_j` -/
def tag (b x : Bits) : Bits := elements [element b 0 + hash (h.drawn .keys) x + h.H]

/-- `w` is the message from `P_j` to `P_{j-1}`, and `v` is the published or tossed value. -/
def update (w v : Bits) : Op → Share
  | .input _ => { h.toShare with
    state := .start fun i n => (if i = h.j then w else if i + 1 = h.j then h.drawn .main else []).getD n false }
  | .random wire F => { h.toShare with state := h.state.set wire (F.decode (h.drawn .main)) }
  | .layer ps m => { h.toShare with
    state := ps.foldl (init := h.state) fun s p =>
      let s := s.set (.result p.name) (unpack ps w p.name + h.mask p)
      if p.masked then s.publish p.name (unpack (maskedOf ps) v p.name) else s
    H := h.H + hash (h.drawn .keys) (m.hashed v) }
  | .load ps => { h.toShare with memory := .load ps h.get, tosses := fun _ _ => 0 }
  | .toss _ s => { h.toShare with tosses := fun s' => if s' = s then element v else h.tosses s' }
  | .reshare p s => { h.toShare with memory := fun
    | .reshared s' slot => if s' = s then element w ((p.slots s).idxOf slot) else h.memory (.reshared s' slot)
    | c => h.memory c }
  | .parts _ => { h.toShare with memory := fun | .part l => element (h.drawn .main) l | c => h.memory c }
  | _ => h.toShare

end Hand

/-! ## One step of party `i` -/

/-- `[x]ᵢ`, from `xᵢ` and `xᵢ₊₁` -/
def toShamir (x : K × K) : K := K.g * x.1 + K.g * K.g * x.2
/-- `tᵢ` -/
def cross (shamir : Bool) (x y : K × K) : K := if shamir then toShamir x * toShamir y else x.1 * y.1 + x.1 * y.2 + x.2 * y.1

structure Me where
  /-- for the indices `i` and `i + 1` -/
  (own nxt : Hand)
  input : Bits

namespace Me
variable (me : Me)

abbrev i : Party := me.own.j
def operand (p : Product) (l : Lin) : K × K := (me.own.operand p l, me.nxt.operand p l)
def shares (f : Secret) : K × K := (f me.own.memory, f me.nxt.memory)

def toPrev : Op → Bits
  | .input sizes => fit (sizes me.i) me.input ⊻ me.nxt.drawn .main
  | .layer ps m =>
    (pack ps fun p => cross (m.shamir p && p.field != .F2) (me.operand p p.x) (me.operand p p.y) + me.own.operand p p.a + me.own.mask p)
      ⊻ me.own.drawn .main ⊻ me.nxt.drawn .main
  | .reshare p s =>
    elements ((p.slots s).map fun slot => total (p.sum me.own.tosses s slot) fun q => cross (p.shamir s) (me.shares q.1) (me.shares q.2))
      ⊻ me.own.drawn .main ⊻ me.nxt.drawn .main
  | .verify p => elements ((p.revealed me.own.tosses).map fun f => toShamir (me.shares f))
  | op => if (op.shows (me.i + 2)).isSome then me.own.tag (me.nxt.drawn .pad) (me.nxt.secret (me.i + 2) op) else []

def toNext (op : Op) : Bits :=
  match op with
  | .layer ps _ => maskedPart ps (me.toPrev op)
  | .verify _ => me.toPrev op
  | _ => me.own.secret (me.i + 1) op ++ me.own.drawn .pad

/-- What the party learns: the values `m` of a layer, `(u, v, c)`, or a revealed value. -/
def value (op : Op) (fromPrev fromNext : Bits) : Bits :=
  match op with
  | .layer ps _ => me.toNext op ⊻ fromPrev ⊻ maskedPart ps fromNext
  | .verify _ => me.toNext op ⊻ fromPrev ⊻ fromNext
  | _ => me.own.secret me.i op ⊻ me.nxt.secret me.i op ⊻ fromPrev.take ((op.shows me.i).getD 0)

/-- The test of a reveal. -/
def tagMatches (op : Op) (fromPrev fromNext : Bits) : Bool :=
  (op.shows me.i).all fun n => fromNext = me.nxt.tag (fromPrev.drop n) (fromPrev.take n)

/-- The tests of steps V1 and V5. The equation `Σ gⁱ [x]ᵢ = 0` is divided by `gⁱ`. -/
def passes (op : Op) (fromPrev fromNext : Bits) : Bool :=
  let v := element (me.value op fromPrev fromNext)
  match op with
  | .toss p 0 => !p.stops v
  | .verify p =>
    let mine := me.toNext op
    ((range (2 * p.length + 1)).all fun l => element mine l + K.g * element fromNext l + K.g * K.g * element fromPrev l = 0) &&
      v (2 * p.length) = total (range p.length) fun l => v l * v (p.length + l)
  | _ => true

def accepts (op : Op) (fromPrev fromNext : Bits) : Bool := me.tagMatches op fromPrev fromNext && me.passes op fromPrev fromNext

def update (op : Op) (fromPrev fromNext : Bits) : Share × Share :=
  let v := me.value op fromPrev fromNext
  (me.own.update (me.toPrev op) v op, me.nxt.update fromNext v op)

end Me

/-! ## The whole run of a party -/

def Op.record (v : Bits) (out : Result) : Op → Result
  | .opening true _ => (out.1 ++ v, out.2)
  | .opening false _ => (out.1, out.2 ++ v)
  | _ => out

structure Local where
  shares : Share × Share := ({}, {})
  /-- how many bits of `σᵢ` and of `σᵢ₊₁` have been read -/
  used : Nat × Nat := (0, 0)
  output : Result := ([], [])

structure Member where
  settings : Settings
  i : Party
  input : Bits
  (own nxt : Stream)

namespace Member
variable (m : Member)

def me (op : Op) (l : Local) : Me :=
  ⟨⟨l.shares.1, m.i, m.settings.fixed, op.draw m.i m.own l.used.1⟩,
   ⟨l.shares.2, m.i + 1, m.settings.fixed, op.draw (m.i + 1) m.nxt l.used.2⟩, m.input⟩

def steps (k : Local → Proc Result) : List Op → Local → Proc Result
  | [], l => k l
  | op :: ops, l =>
    let me := m.me op l
    op.round m.i (me.toPrev op) (me.toNext op) fun a b =>
      if me.accepts op a b then
        steps k ops ⟨me.update op a b, (l.used.1 + op.reads m.i, l.used.2 + op.reads (m.i + 1)), op.record (me.value op a b) l.output⟩
      else .stop

def run : Listing → (before : List Instr) → Local → Proc Result
  | .done, _, l => .done l.output
  | .step i next, before, l =>
    m.steps (fun l' => run (next (l'.output.1.drop l.output.1.length)) (before ++ [i]) l') (m.settings.ops before i) l

end Member

/-- What an extended identifier names. -/
structure Choice where
  listing : Listing
  settings : Settings

/-- The protocol for a program whose inputs have the lengths `inputs`. -/
def protocol (inputs : Party → Nat) (choice : Bits → Choice) : Protocol := fun i ident input own nxt =>
  let m : Member := ⟨(choice ident).settings, i, input, own, nxt⟩
  m.steps (m.run (choice ident).listing []) [.input inputs] {}

/-! ## The hypotheses of the theorem -/

def Settings.opsFrom (S : Settings) : (before rest : List Instr) → List Op
  | _, [] => []
  | before, i :: rest => S.ops before i ++ S.opsFrom (before ++ [i]) rest

/-- All the steps of a branch. -/
def Settings.path (S : Settings) (inputs : Party → Nat) (branch : List Instr) : List Op := .input inputs :: S.opsFrom [] branch

def bitsRead (path : List Op) (j : Party) : Nat := (path.map (·.reads j)).sum

def Choice.Keeps (C : Choice) : Prop :=
  ∀ before ps after, C.listing.Branch (before ++ .layer ps :: after) → (C.settings.manner before).Keeps (packedSize (maskedOf ps))

/-- The listing is valid for `P`, each check is as the paper describes, the hash covers all that a layer publishes, and no branch reads more
than `B` bits of a stream. -/
structure Choice.Valid (C : Choice) (P : Program) (B : Nat) : Prop where
  listing : C.listing.Valid P
  plans : ∀ before after, C.listing.Branch (before ++ .check :: after) → (C.settings.plan before).Valid (unchecked before)
  keeps : C.Keeps
  reads : ∀ branch j, C.listing.Branch branch → bitsRead (C.settings.path P.inputs branch) j ≤ B

end Faest.Rep3.Three
