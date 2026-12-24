import ExactSeeds.Prep.Statement.KeyIdeal
import ExactSeeds.Prep.Statement.Design
/-! # Key generation as a program of the engine

Squares of drawn residues are kept and their cubes open. Differences of five coefficients open, and lines from a code absorb them.
The folds modulo `p` open in two stages, then the drawn bits of the seed, and then `t`. Public tests refuse a cube with no root
and, before the seed, a run that gives no key. All other places are kept bits. They may form any straight-line program that computes
the folds of `Statement.KeyBatch`, with coefficients that read public values. This is the premise `Computes`.

**Not covered.** Lines from leaders and their set, packing, keys for tags and covers, and counts of places.

**The key generation of the specification is no instance,** in these points, beside the order of digits and lines. Here all columns modulo `q` enter after the differences
open, and there only the columns that absorb them do. Here differences, the digits of folds and `t` open from one panel, and there the digits vector by vector
and the others in pieces, from panels
in turn. Here the low digits open on all lines whose top is not zero, and there on the first ones that are needed. Here zero cubes
are skipped in order, and there eight spares stand ready. Here one map names the dealers of all groups of lines, and there dealers take turns if the code has
fewer dealers than holders. Here ties absorb the offsets of the code and those modulo `p` read `-ξ`, and there the differences subtract the offset and ties
modulo `p` read `ξ` and absorb nothing. Here ExpandA is a total function, and there a test refuses a seed whose
336 candidates do not suffice. -/
noncomputable section
namespace ExactSeeds.Prep.Key
open Classical Finset Function KeyBatch Lines Matrix
open Common hiding shown
open SeedEngine (Setting)
open SeedEngine.Setting (Wire known)
open Prep.Design (bits)
open scoped BigOperators

/-! ## Names -/

instance : Fintype Family := ⟨{.wide, .small}, fun F => by cases F <;> simp⟩
def width : Family → ℕ | .wide => 23 | .small => 10
/-- A column of a group of lines, and one of its bits. -/
abbrev Col (n : ℕ) (ι : Type) := Family × Fin n × ι
abbrev In (n : ℕ) (ι : Type) := Col n ι × Fin 23
/-- The top four digits of a fold, and the six below them. -/
abbrev Opening (g : ℕ) := Fin (g * 5) × (Fin 4 ⊕ Fin 6)
inductive Place (c g n : ℕ) (ι Node : Type)
  | enter (x : In n ι) | node (x : Node) | opens (x : Opening g) | square (l : Fin c) | cube (l : Fin c) | diff (j : Fin g)
  | seed (i : Fin 32) (e : Fin 8) | image (k : Fin (6 * 256))
instance (c g n : ℕ) (ι Node : Type) [Fintype ι] [Fintype Node] : Fintype (Place c g n ι Node) :=
  Fintype.ofEquiv _ (proxy_equiv% Place c g n ι Node)
@[reducible] def Place.ring {c g n ι Node} : Place c g n ι Node → Ring
  | .square _ | .cube _ | .diff _ | .image _ => .large | _ => .bit
/-- Squares stand in round 1 and cubes in round 2. These are the rounds of inputs, of differences, of the first stage of folds and of
the seed, the last round that a tie reads, and the last round. -/
structure Times where (enter : Family → ℕ) (diff high seed tied depth : ℕ)
def Times.Ok (T : Times) : Prop := (∀ F, 1 ≤ T.enter F ∧ T.enter F ≤ T.tied ∧ T.enter F < T.high) ∧ 2 < T.diff ∧
  T.diff < T.enter .wide ∧ T.high + 1 < T.seed ∧ T.seed < T.depth ∧ T.tied ≤ T.depth
def Times.opens {g : ℕ} (T : Times) (x : Opening g) : ℕ := x.2.elim (fun _ => T.high) fun _ => T.high + 1
/-- A sum of bits with public coefficients, and a constant. -/
structure Lin (c g : ℕ) (α : Type) where (coef : Early c g → α → Bit) (const : Early c g → Bit)

/-- A setting with its set for the proof and the two moduli, the function in place of ExpandA, the numbers of cubes and groups of coefficients, a code with `M`
rows and its chains, a bound `n` on groups of lines, the rounds, and a straight-line program on bits. -/
structure Design where
  base : Setting
  chosen : base.Chosen
  (large small : base.Mod)
  toQ : Fq ≃+* base.Res large
  toP : Fp ≃+* base.Res small
  expandA : Rho → Mat
  (c g M n : ℕ) [pos : NeZero M]
  (ι Node : Type) [cols : Fintype ι] [nodes : Fintype Node]
  E : Matrix (ZMod M) ι ℤ
  chain : ZMod M → Chain ι
  takes : ZMod M ↪ ι
  times : Times
  round : Node → ℕ
  prods : Node → List (Lin c g (In n ι ⊕ Node) × Lin c g (In n ι ⊕ Node))
  lin : Node → Lin c g (In n ι ⊕ Node)
  opens : Opening g → Lin c g (In n ι ⊕ Node)
attribute [instance] Design.chosen Design.pos Design.cols Design.nodes

namespace Design
variable (D : Design)
@[reducible] def mod : Family → D.base.Mod | .wide => D.large | .small => D.small
@[reducible] def kind : Ring → SeedEngine.Kind D.base.H D.base.σ
  | .bit => D.base.bits | .large => D.base.residue D.large | .small => D.base.residue D.small
/-- The sources in a stream: pieces of columns, of the drawn residues and of the bits of the seed. -/
abbrev Src := ((x : Col D.n D.ι) → D.base.Res (D.mod x.1)) × (Fin D.c → Fq) × (Fin 32 → Fin 8 → Bit)
abbrev Masks := (p : Place D.c D.g D.n D.ι D.Node) → (D.kind p.ring).V
instance : Fintype D.Src := inferInstance
instance : Fintype D.Masks := inferInstance
/-- The setting with the names of key generation. An output is a place of `s₁` or `s₂`, in this order. -/
@[reducible] def setting : Setting :=
  { D.base with
    S := Ring, kind := D.kind, Place := Place D.c D.g D.n D.ι D.Node, Claim := Empty, Num := Col D.n D.ι, Digit := Fin 23
    Tie := fun m => {x : Col D.n D.ι // D.mod x.1 = m}, sort := Place.ring, claimSort := Empty.elim
    Car := fun _ => Empty, Las := fun _ => Empty, Out := fun _ => Fin 2816, lasSlot := fun _ => Empty.elim
    Stream := D.Src × D.Masks, Priv := Unit, Entry := Unit, Read := Unit, Tag := Fin 2816, Rest := (D.Src × D.Masks) × D.Masks
    places := inferInstance, claims := inferInstance, ties := fun _ => inferInstance, nums := inferInstance
    digits := inferInstance, sorts := inferInstance, cars := fun _ => inferInstance, lass := fun _ => inferInstance
    outs := fun _ => inferInstance, stream := inferInstance, stream' := inferInstance }
/-- The set of the proof is that of the base. -/
instance : D.setting.Chosen := ⟨D.base.plus⟩
@[simp] theorem plus_eq : D.setting.plus = D.base.plus := rfl
def count : Family → ℕ | .wide => D.g | .small => D.g * 5
def Used (x : Col D.n D.ι) : Prop := D.M * x.2.1 < D.count x.1
/-- The public values as openings. -/
def decode (e : D.setting.Replies) : Opened D.c D.g where
  cube l := D.toQ.symm (e (.cube l))
  diff j := D.toQ.symm (e (.diff j))
  top i := let h := bits 4 fun k => e (.opens (i, .inl k))
    if h = 0 then none else some (2 ^ 6 * h + bits 6 fun k => e (.opens (i, .inr k)))
  rho i := .ofNat _ (number fun k => e (.seed i k))
  t := some fun k => D.toQ.symm (e (.image k))
/-- The values of open places, from the openings `o`. -/
def read (o : Opened D.c D.g) : D.setting.Replies
  | .opens (i, .inl k) => bit ((o.top i).getD 0) (6 + k)
  | .opens (i, .inr k) => bit ((o.top i).getD 0) k
  | .cube l => D.toQ (o.cube l)
  | .diff j => D.toQ (o.diff j)
  | .seed i k => bit (o.rho i) k
  | .image k => D.toQ (o.t.getD 0 k)
  | .enter _ | .node _ | .square _ => 0

/-! ## What the straight-line program computes -/

/-- The round of an input bit or a node. A bit that is not entered has none. -/
def since : In D.n D.ι ⊕ D.Node → Option ℕ
  | .inl x => if D.Used x.1 ∧ x.2.val < width x.1.1 then some (D.times.enter x.1.1) else none
  | .inr x => some (D.round x)
def when : Place D.c D.g D.n D.ι D.Node → ℕ
  | .enter x => (D.since (.inl x)).getD 0
  | .node x => D.round x
  | .opens x => D.times.opens x
  | .square _ => 1
  | .cube _ => 2
  | .diff _ => D.times.diff
  | .seed .. => D.times.seed
  | .image _ => D.times.seed + 1
/-- The openings `o` as far as they stand before round `ρ`. -/
def before (o : Opened D.c D.g) (ρ : ℕ) : Early D.c D.g := (D.decode fun p => if D.when p < ρ then D.read o p else 0).toEarly
def eval (o : Opened D.c D.g) (ρ : ℕ) (v : In D.n D.ι ⊕ D.Node → Bit) (x : Lin D.c D.g (In D.n D.ι ⊕ D.Node)) : Bit :=
  ∑ y with ∃ a ∈ D.since y, a < ρ, x.coef (D.before o ρ) y * v y + x.const (D.before o ρ)
/-- The bits through round `ρ`, from the entered bits `v`. -/
def through (o : Opened D.c D.g) (v : In D.n D.ι → Bit) : ℕ → In D.n D.ι ⊕ D.Node → Bit
  | 0 => Sum.elim v 0
  | ρ + 1 => Sum.elim v fun x => if D.round x = ρ + 1 then
      ((D.prods x).map fun t => D.eval o (ρ + 1) (through o v ρ) t.1 * D.eval o (ρ + 1) (through o v ρ) t.2).sum +
        D.eval o (ρ + 1) (through o v ρ) (D.lin x) else through o v ρ (.inr x)
/-- The integer of line `l` of a family: the row of its group, on the entered bits. -/
def line (v : In D.n D.ι → Bit) (F : Family) (l : ℕ) : ℕ := num ((D.chain l).most (width F)).size ((D.chain l).bits (width F)
  fun d i => if h : l / D.M < D.n ∧ i < 23 then v ((F, ⟨_, h.1⟩, d), ⟨i, h.2⟩) else 0)
def entries (v : In D.n D.ι → Bit) : Entries D.g := ⟨fun j => D.line v .wide j, fun i => D.line v .small i⟩
/-- On each run, the sums that open have the digits of its folds. -/
def Computes : Prop := ∀ ξ v, let x : Run D.c D.g := ⟨D.expandA, ξ, D.entries v⟩
  ∀ y, D.eval x.opened (D.times.opens y) (D.through x.opened v (D.times.opens y - 1)) (D.opens y) = D.read x.opened (.opens y)

/-! ## Wires, places and ties -/

/-- What a request fixes: the dealers of the columns, and a frame with parties, panels and the layout of link and check. -/
structure Order where (dealer : D.ι → D.base.H) (frame : D.setting.Program)
section Wires
variable {D} {k : SeedEngine.Kind D.base.H D.base.σ}
/-- The sum of a family of wires, each times a public coefficient, and a public constant. -/
def linear {α : Type} [Fintype α] (w : α → D.setting.Wire k) (a : D.setting.Replies → α → k.W) (z : D.setting.Replies → k.W) :
    D.setting.Wire k := univ.toList.foldr (fun i y => ((w i).map fun e => .times k (a e i)).add y) (.public' D.base.base z)
abbrev res {m : D.base.Mod} (x : D.base.Res m) : (D.base.residue m).W := ⟨x, trivial⟩
abbrev one (x : Bit) : D.base.bits.W := ⟨D.base.bits.up x, D.base.bits.up_mem x⟩
/-- The mask of a place with its reply. -/
def kept (p : Place D.c D.g D.n D.ι D.Node) (owner : Option D.base.H) : D.setting.Wire (D.kind p.ring) :=
  .held (G := D.setting) p D.base.base owner fun t => t.2 p
def drawn (l : Fin D.c) : D.setting.Wire (D.base.residue D.large) := .drawn (G := D.setting) D.base.base fun t => res (D.toQ (t.1.2.1 l))
/-- The weight of the digit at cube `l` in coefficient `i`. -/
def weight (o : Early D.c D.g) (i : ℕ) (l : Fin D.c) : Fq :=
  if o.cube l = 0 then 0 else if rank (o.cube · ≠ 0) l = 2 * i then 3 else if rank (o.cube · ≠ 0) l = 2 * i + 1 then 1 else 0
/-- The sum of the coefficients with public factors `a`, and a constant, as a form in drawn residues and their squares. -/
def combine (a : Opened D.c D.g → Fin (D.g * 5) → Fq) (z : Fq) : D.setting.Wire (D.base.residue D.large) :=
  let w (o : Opened D.c D.g) (l : Fin D.c) : Fq := ∑ i, a o i * weight o.toEarly i l
  linear (Sum.elim drawn fun l => kept (.square l) none)
    (fun e => let o := D.decode e
      Sum.elim (fun l => res (D.toQ (w o l * (1898495 : Fq)⁻¹ * (root (o.cube l))⁻¹)))
        fun l => res (D.toQ (-(w o l * (1898495 : Fq)⁻¹ * (root (o.cube l))⁻¹ ^ 2))))
    fun e => res (D.toQ (∑ l, w (D.decode e) l - 4 * ∑ i, a (D.decode e) i + z))
/-- Coefficient `i` stands at place `x` of the key. -/
def Stands (o : Early D.c D.g) (i : Fin (D.g * 5)) (x : ℕ) : Prop := o.Full ∧ o.top i ≠ none ∧ rank (o.top · ≠ none) i = x
variable (y : D.Order)
def column (x : Col D.n D.ι) : D.setting.Wire (D.base.residue (D.mod x.1)) :=
  .known (G := D.setting) D.base.base (y.dealer x.2.2) fun t => res (t.1.1 x)
/-- The residues of lines with public factors, and a constant. -/
def rows (F : Family) (a : Early D.c D.g → Fin (D.count F) → D.base.Res (D.mod F)) (z : Early D.c D.g → D.base.Res (D.mod F)) :
    D.setting.Wire (D.base.residue (D.mod F)) :=
  linear (fun x : Fin D.n × D.ι => column y (F, x))
    (fun e x => res (∑ l : Fin (D.count F) with l.val / D.M = x.1.val, a (D.decode e).toEarly l * D.E l.val x.2))
    fun e => res (z (D.decode e).toEarly)
def bitWire (ρ : ℕ) (x : Lin D.c D.g (In D.n D.ι ⊕ D.Node)) : D.setting.Wire D.base.bits :=
  linear (fun a : {a // ∃ b ∈ D.since a, b < ρ} => match a.1 with
    | .inl i => kept (.enter i) (some (y.dealer i.1.2.2))
    | .inr i => kept (.node i) none) (fun e a => one (x.coef (D.decode e).toEarly a)) fun e => one (x.const (D.decode e).toEarly)
def code (F : Family) : Matrix (ZMod D.M) D.ι (D.base.Res (D.mod F)) := D.E.map (↑)
/-- The public part `Δ` of the tie of a column. Lines modulo `q` absorb the differences `δ`. -/
def shift (δ : Fin D.g → Fq) (x : Col D.n D.ι) : D.base.Res (D.mod x.1) :=
  let absorbed : (F : Family) → ℕ → D.base.Res (D.mod F) | .wide, l => if h : l < D.g then D.toQ (δ ⟨l, h⟩) else 0 | .small, _ => 0
  extend D.takes (((code x.1).submatrix id D.takes)⁻¹ *ᵥ fun i : ZMod D.M =>
    absorbed x.1 (D.M * x.2.1 + i.val) - ((D.chain i).off (width x.1) : D.base.Res (D.mod x.1))) 0 x.2.2
/-- The ties modulo `p` read `-ξ`. -/
def sign : Family → ℤ | .wide => 1 | .small => -1
def role : (p : Place D.c D.g D.n D.ι D.Node) → D.setting.Role (D.kind p.ring)
  | .enter x => if D.since (.inl x) = none then .idle else .input (y.dealer x.1.2.2) fun o e =>
    bit (sign x.1.1 * ∑ U, ((o.t U).map fun t => t.1.1 x.1).getD 0 + shift (D.decode e).diff x.1).val x.2
  | .node x => .kept y.frame.wide ⟨(D.prods x).map fun t => (bitWire y (D.round x) t.1, bitWire y (D.round x) t.2),
    [bitWire y (D.round x) (D.lin x)]⟩
  | .opens x => .opened y.frame.narrow ⟨[], [bitWire y (D.times.opens x) (D.opens x)]⟩ .bare
  | .square l => .kept y.frame.wide ⟨[(drawn l, drawn l)], []⟩
  | .cube l => .opened y.frame.wide ⟨[(drawn l, kept (.square l) none)], []⟩ .bare
  | .diff j => .opened y.frame.narrow ⟨[], [combine (fun _ i => if i.divNat = j then 16 ^ i.modNat.val else 0)
    (4 * 69905 + 2 ^ 20 - 8191), rows y .wide (fun _ l => if l = j then -1 else 0) 0]⟩ .bare
  | .seed i e => .opened y.frame.narrow ⟨[], [.drawn (G := D.setting) D.base.base fun t => one (t.1.2.2 i e)]⟩ .fixed
  | .image k => .opened y.frame.narrow ⟨[], [combine (fun o i => ∑ x : Fin (5 * 256) with Stands o.toEarly i x.val,
    (D.expandA o.rho).app (Pi.single x 1) k + if Stands o.toEarly i (1280 + k) then 1 else 0) 0]⟩ .bare
def out : (s : Ring) → Fin 2816 → Option (D.setting.Wire (D.kind s))
  | .large, x => some (combine (fun o i => if Stands o.toEarly i x then 1 else 0) 0)
  | .small, x => some (rows y .small (fun o i => if Stands o i x then 1 else 0) fun o =>
    ∑ i with Stands o i x, D.toP (((o.top i).getD 0 : ℕ) - 7))
  | .bit, _ => none
/-- The program of an order. -/
def program : D.setting.Program :=
  { y.frame with
    round := D.when, role := role y, mask := fun p t => t.2 p, maskSlot := fun _ => D.base.base, depth := D.times.depth
    test := fun r e => (r = 2 → ∀ l, root ((D.decode e).cube l) ^ 3 = (D.decode e).cube l) ∧
      (r = D.times.high → (D.decode e).Full)
    allowed := fun _ _ => True, claim := fun x => x.elim
    needs := fun _ x => x.elim, reads := fun _ x => x.elim, out := fun s x => (out y s x).map fun w => ⟨w, some x, ∅⟩
    early := fun _ _ => (), late := fun _ _ => ()
    dealers := {j | ∃ x, D.Used x ∧ y.dealer x.2.2 = j}, numbers := fun j => {x | D.Used x ∧ y.dealer x.2.2 = j}
    weight := fun _ x i => if i.val < width x.1 then 2 ^ i.val else 0
    bit := fun j x i => if i.val < width x.1 then kept (.enter (x, i)) (some j) else .public' D.base.base 0
    factor := fun _ x ι _ => if ι.2.1 = x then 1 else 0
    side := fun ⟨_, x, rfl⟩ => if D.Used x then ((column y x).map fun _ => .times _ (sign x.1)).add
      (.public' D.base.base fun e => res (shift (D.decode e).diff x)) else .public' D.base.base 0
    tied := D.times.tied }

/-! ## The link to streams and replies, and the matching -/

variable (t : D.setting.Sets → Option D.setting.Stream)
/-- The sum of the known pieces over the sets without `j`. -/
def part {α : Type} [AddCommMonoid α] (j : Option D.base.H) (a : D.setting.Stream → α) : α :=
  ∑ U : D.setting.Sets with ∀ i ∈ j, i ∉ U.1, ((t U).map a).getD 0
/-- The value of a column with the hidden pieces `z`. -/
def value (z : (x : Col D.n D.ι) → D.base.Res (D.mod x.1)) (x : Col D.n D.ι) : D.base.Res (D.mod x.1) :=
  part t (y.dealer x.2.2) (·.1.1 x) + if y.dealer x.2.2 ∈ D.base.plus.1 then 0 else z x
/-- A right inverse of the code that is zero on the columns of dealers in `C⁺`. -/
def inverse (F : Family) : Matrix D.ι (ZMod D.M) (D.base.Res (D.mod F)) :=
  epsilon fun B => code (D := D) F * B = 1 ∧ ∀ d, y.dealer d ∈ D.base.plus.1 → B d = 0
/-- Residues for rows out of use, and a stream. -/
abbrev Rest (D : Design) := ((F : Family) → Fin D.n → ZMod D.M → D.base.Res (D.mod F)) × D.setting.Stream
/-- The stream of `C⁺`: the pieces of the rest, moved so that rows in use, drawn residues and bits are those of `ξ`. -/
def build (ξ : Residues D.c D.g) (κ : Rest D) : D.setting.Stream :=
  let row : (F : Family) → (a : Fin D.n) → ZMod D.M → D.base.Res (D.mod F)
    | .wide, a, i => if h : D.M * a + i.val < D.g then D.toQ (ξ.wide ⟨_, h⟩) else κ.1 .wide a i
    | .small, a, i => if h : D.M * a + i.val < D.g * 5 then D.toP (ξ.small ⟨_, h⟩) else κ.1 .small a i
  ((fun x => κ.2.1.1 x + (inverse y x.1 *ᵥ (row x.1 x.2.1 - code x.1 *ᵥ fun d => value y t κ.2.1.1 (x.1, x.2.1, d))) x.2.2,
    fun l => ξ.drawn l - part t none (·.1.2.1 l), fun i e => ξ.bits i e - part t none (·.1.2.2 i e)), κ.2.2)
/-- The number of a dealer in `C⁺`, from replies and masks, less what it must meet. -/
def slip (e : D.setting.Replies) (δ : Fin D.g → Fq) (x : Col D.n D.ι) : D.base.Res (D.mod x.1) :=
  ((bits (width x.1) fun i => e (.enter (x, i)) + part t (y.dealer x.2.2) (·.2 (.enter (x, i))) : ℕ) : D.base.Res (D.mod x.1)) -
    (sign x.1 * part t (y.dealer x.2.2) (·.1.1 x) + shift δ x)
def Order.matching : D.setting.Matching := (program y).natural
  ⟨D.Src × D.Masks, fun a => (a.1, fun p => if (program y).Masked p then 0 else a.2 p), .refl _⟩ fun t _ e _ ⟨_, x, rfl⟩ =>
    if D.Used x ∧ y.dealer x.2.2 ∈ D.base.plus.1 then slip y t e (D.decode e).diff x else 0
end Wires

/-! ## The claims -/

/-- The chains form the code within the bounds on `Q`, the columns that absorb are invertible, the groups fit, the rounds are in
order, and the straight-line program computes the folds. -/
structure Ok : Prop where
  setting : D.setting.Ok
  rows : ∀ i, (D.chain i).row = D.E i
  unit : ∀ F, IsUnit ((code (D := D) F).submatrix id D.takes).det
  most : ∀ i, (D.chain i).most 23 / 2 ^ 23 ≤ 126 ∧ ((D.chain i).most 10 + 15) / 2 ^ 10 ≤ 19
  fits : D.g * 5 ≤ D.M * D.n
  times : D.times.Ok
  computes : D.Computes
/-- The public way to read the order of a program. Its code hides its rows from `f` holders. -/
structure Picker where
  get : D.setting.Program → Option D.Order
  ok : ∀ P y, get P = some y → program y = P ∧
    (⟨D.E, y.dealer⟩ : Code _ _ _).Hides q D.base.f ∧ (⟨D.E, y.dealer⟩ : Code _ _ _).Hides 1021 D.base.f
def reading : Reading D.setting where
  wire _ k
    | .large, x => D.toQ ((List.ofFn k.1.1 ++ List.ofFn k.1.2).getD x 0)
    | .small, x => D.toP ((List.ofFn k.2.1 ++ List.ofFn k.2.2).getD x 0)
    | .bit, _ => 0
  shows _ e := ((D.decode e).rho, (D.decode e).t.getD 0)
variable {D}
/-- Programs with no order get empty data. They are never run. -/
def Picker.link (π : D.Picker) : Link D.setting D.c D.g where
  Rest := Rest D
  rest _ := unif (Rest D)
  build P t ξ κ := (π.get P).elim κ.2 (build · t ξ κ)
  seed _ := D.times.seed
  Ties P t e r o := ∀ y ∈ π.get P, ∀ x, D.times.enter x.1 ≤ r → D.Used x → y.dealer x.2.2 ∈ D.base.plus.1 → slip y t e o.diff x = 0
  read _ := D.read
def Picker.matching (π : D.Picker) (P : D.setting.Program) : D.setting.Matching :=
  (π.get P).elim ⟨0, fun t => (t D.base.plus, 0), 0, 0⟩ (·.matching)

/-- **The program meets the rules of the engine,** once its frame has the sizes and layouts that the engine asks for and its rows separate. -/
def Matched : Prop := ∀ D : Design, D.Ok → ∀ (X : D.setting.Profile) (y : D.Order),
  (program y).Shape X → (program y).Separates → (program y).Good y.matching X
/-- **The program computes a run of key generation.** -/
def Computed : Prop := ∀ (D : Design) (π : D.Picker), D.Ok → ∀ (X : D.setting.Profile) (P : D.setting.Program),
  π.get P ≠ none → P.Shape X → Generates π.link D.reading D.expandA P
/-- **Such straight-line programs exist,** for each setting, code, count and bound. -/
def Exists : Prop := ∀ D : Design, D.g * 5 ≤ D.M * D.n → ∃ (T : Times) (Node : Type) (_ : Fintype Node) (round : Node → ℕ),
  ∃ prods lin opens, T.Ok ∧ T.tied + 4 ≤ T.depth ∧ (∀ x, 1 ≤ round x ∧ round x ≤ T.depth) ∧ Computes { D with
    times := T, Node := Node, nodes := inferInstance, round := round, prods := prods, lin := lin, opens := opens }
end Design
end ExactSeeds.Prep.Key
