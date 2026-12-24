import Rep3.Spec.Fields
import Rep3.Spec.Program
/-!
# Listings, and when they are valid (definition `def:listing` of the paper)

The inputs come first and are implicit. An operand stands for the linear instructions that compute it.
-/
namespace Faest.Rep3

abbrev Name := List Nat

inductive Wire where
  /-- bit `j` of the input of party `i` -/
  | input (i : Party) (j : Nat)
  /-- bit `j` of the program's coins -/
  | coin (j : Nat)
  /-- the mask that belongs to the masked product `n` -/
  | mask (n : Name)
  /-- the result of the ordinary product `n` -/
  | result (n : Name)
  deriving DecidableEq

/-- The wires (or one share of each), and the values that masked products have published. -/
structure State where
  val : Wire → K
  pub : Name → K

def State.set (s : State) (w : Wire) (v : K) : State := { s with val := fun w' => if w' = w then v else s.val w' }
def State.publish (s : State) (n : Name) (v : K) : State := { s with pub := fun n' => if n' = n then v else s.pub n' }

/-- An operand. In a valid listing it is affine in the wires. -/
abbrev Lin := State → K

/-- A masked product publishes `x y + a + ρ`. An ordinary one makes the wire `x y + a`; it has `a = 0` unless it uses the
remark after `fig:rep3`. The operands are read as elements of `field`. -/
structure Product where
  name : Name
  field : Subfield
  (x y : Lin)
  a : Lin := fun _ => 0
  masked : Bool := false

inductive Instr where
  | coin (j : Nat)
  | mask (n : Name) (field : Subfield)
  /-- products that share a round, in the order that (L1) refers to -/
  | layer (products : List Product)
  | check
  /-- open these bits to all members -/
  | opening (x : List Lin)
  /-- open bits to single members, in one round -/
  | give (x : Party → Option (List Lin))

/-- What follows an instruction depends only on the bits that it opens to all members (`[]` unless it is an `opening`).
With the type of `Lin`, this is condition (L2). -/
inductive Listing where
  | done
  | step (i : Instr) (next : Bits → Listing)

/-! ## What a listing computes if all its products are correct -/

def Product.value (p : Product) (s : State) : K :=
  p.field.proj (p.x s) * p.field.proj (p.y s) + p.field.proj (p.a s)

def readBits (x : List Lin) (s : State) : Bits := x.map fun l => K.bit (l s)

def State.start (input : Party → Nat → Bool) : State := ⟨fun | .input i j => .ofBool (input i j) | _ => 0, fun _ => 0⟩

def Instr.run (coins : Nat → Bool) (masks : Name → K) (s : State) : Instr → State
  | .coin j => s.set (.coin j) (.ofBool (coins j))
  | .mask n F => s.set (.mask n) (F.proj (masks n))
  | .layer ps => ps.foldl (init := s) fun t p =>
    if p.masked then t.publish p.name (p.value s + s.val (.mask p.name)) else t.set (.result p.name) (p.value s)
  | _ => s

def Instr.opens : Instr → List Lin | .opening x => x | _ => []
def Instr.gives : Instr → Party → List Lin | .give x, i => (x i).getD [] | _, _ => []

def Listing.run (coins : Nat → Bool) (masks : Name → K) : Listing → State → Output
  | .done, _ => ⟨[], fun _ => []⟩
  | .step i next, s =>
    let v := readBits i.opens s
    let o := (next v).run coins masks (i.run coins masks s)
    ⟨v ++ o.opened, fun j => readBits (i.gives j) s ++ o.given j⟩

/-! ## Validity -/

/-- The instructions along one branch. The opened values may be any bits, even ones that cannot occur. -/
inductive Listing.Branch : Listing → List Instr → Prop where
  | done : Branch .done []
  | step {i : Instr} {next : Bits → Listing} {rest : List Instr} (v : Bits) :
    v.length = i.opens.length → Branch (next v) rest → Branch (.step i next) (i :: rest)

def Instr.products : Instr → List Product | .layer ps => ps | _ => []
def Instr.isOpening : Instr → Bool | .opening _ | .give _ => true | _ => false

def products (l : List Instr) : List Product := l.flatMap Instr.products

/-- The products since the last check, in order. -/
def unchecked (l : List Instr) : List Product := l.foldl (init := []) fun ps i => match i with | .check => [] | _ => ps ++ i.products

def Publishes (ps : List Product) (n : Name) : Prop := ∃ p ∈ ps, p.name = n ∧ p.masked = true

/-- The wires that exist after the instructions `before`. -/
def Defined (inputs : Party → Nat) (before : List Instr) : Wire → Prop
  | .input i j => j < inputs i
  | .coin j => .coin j ∈ before
  | .mask n => ∃ F, .mask n F ∈ before
  | .result n => ∃ p ∈ products before, p.name = n ∧ p.masked = false

/-- Affine over `F₂` in the wires, for all published values. -/
def Lin.Affine (l : Lin) : Prop :=
  ∀ pub x y, l ⟨fun w => x w + y w, pub⟩ = l ⟨x, pub⟩ + l ⟨y, pub⟩ + l ⟨fun _ => 0, pub⟩

def Lin.ReadsOnly (l : Lin) (wires : Wire → Prop) (names : Name → Prop) : Prop :=
  ∀ s t : State, (∀ w, wires w → s.val w = t.val w) → (∀ n, names n → s.pub n = t.pub n) → l s = l t

/-- Linear instructions can compute `l` after the instructions `before`. -/
def Lin.Available (l : Lin) (inputs : Party → Nat) (before : List Instr) : Prop :=
  l.Affine ∧ l.ReadsOnly (Defined inputs before) (Publishes (products before))

def Product.operands (p : Product) : List Lin := [p.x, p.y, p.a]

/-- The instruction may follow `before`. -/
def Instr.Allowed (inputs : Party → Nat) (coins : Nat) (before : List Instr) : Instr → Prop
  | .coin j => j < coins ∧ ¬ Defined inputs before (.coin j)
  | .mask n _ => ¬ Defined inputs before (.mask n)
  | .layer ps => ∀ p ∈ ps, (∀ l ∈ p.operands, l.Available inputs before) ∧ (p.masked = true → .mask p.name p.field ∈ before)
  | .check => True
  | .opening x => unchecked before = [] ∧ ∀ l ∈ x, l.Available inputs before
  | .give x => unchecked before = [] ∧ ∀ i, ∀ l ∈ (x i).getD [], l.Available inputs before

/-- The coefficient of the wire `w` is non-zero for some published values. -/
def Lin.Uses (l : Lin) (w : Wire) : Prop := ∃ (s : State) (v : K), l (s.set w v) ≠ l s

def Product.Uses (p : Product) (w : Wire) : Prop := ∃ l ∈ p.operands, l.Uses w

/-- The mask `n` has a path to the wire. -/
inductive Path (ps : List Product) (n : Name) : Wire → Prop where
  | start : Path ps n (.mask n)
  | through {p : Product} {w : Wire} : Path ps n w → p ∈ ps → p.masked = false → p.Uses w → Path ps n (.result p.name)

structure WellFormed (inputs : Party → Nat) (coins : Nat) (branch : List Instr) : Prop where
  allowed : ∀ before i after, branch = before ++ i :: after → i.Allowed inputs coins before
  names : ((products branch).map (·.name)).Nodup
  ends : ∃ i, branch.getLast? = some i ∧ i.isOpening = true
  /-- Condition (L1). -/
  masks : ∀ before p after, products branch = before ++ p :: after → p.masked = true →
    ∀ n w, Path (products branch) n w → p.Uses w → Publishes before n

structure Listing.Valid (L : Listing) (P : Program) : Prop where
  wellFormed : ∀ branch, L.Branch branch → WellFormed P.inputs P.coins branch
  /-- Condition (L3). -/
  computes : ∀ (input : (i : Party) → BitVec (P.inputs i)) (coins : BitVec P.coins) (masks : Name → K),
    L.run coins.getLsbD masks (.start fun i => (input i).getLsbD) = P.run input coins

end Faest.Rep3
