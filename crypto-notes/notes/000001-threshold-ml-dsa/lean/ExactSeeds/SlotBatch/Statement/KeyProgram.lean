import ExactSeeds.SlotBatch.Statement.Layout
import ExactSeeds.Prep.Statement.KeyProgram
/-! # Key generation as a program of the packed engine

This is `Prep.Statement.KeyProgram` under a layout. Key generation may lie in any slots, with any bundles that the engine admits. It gives out
each coefficient of the key in the slots that the order names. These sharings come from the same pieces and replies, or the program
keeps each coefficient once more in its last round, under a mask of its own that is held in these slots. The design, its
straight-line program on bits and the ideal step are those of `Prep`, and so are the limits in the headers there, but for packing. No
claim says that the gates of key generation keep to slots, and Verdict sends whole elements of the check fields.

**The specified key generation on slots is no instance.** There each slot has stocks, drops and a test of its own, the key is kept once more
modulo `q` before the seed opens and modulo `p` in the round of the seed, and `t` opens from these wires modulo `q`. Here all lines rank in one order, and the
key is kept once more in the last round. In
the witness among 25 holders gates read bits of other slots, which the specification refuses. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key
open Classical Finset Function KeyBatch Lines Matrix
open Common hiding shown
open SeedEngine (Setting)
open SeedEngine.Setting (Wire known)
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Design (bits)
open scoped BigOperators

export ExactSeeds.Prep.Key (Reading Ask Ask.Ans State generating step Link Generates Page Acts Book simulator simulated width Col In
  Opening Times Times.Ok Times.opens Lin)

/-! ## Names -/

/-- The places of `Prep`, and one more for each coefficient modulo `q` and modulo `p`. -/
inductive Place (c g n : ℕ) (ι Node : Type)
  | enter (x : In n ι) | node (x : Node) | opens (x : Opening g) | square (l : Fin c) | cube (l : Fin c) | diff (j : Fin g)
  | seed (i : Fin 32) (e : Fin 8) | image (k : Fin (6 * 256)) | againQ (x : Fin 2816) | againP (x : Fin 2816)
instance (c g n : ℕ) (ι Node : Type) [Fintype ι] [Fintype Node] : Fintype (Place c g n ι Node) :=
  Fintype.ofEquiv _ (proxy_equiv% Place c g n ι Node)
@[reducible] def Place.ring {c g n ι Node} : Place c g n ι Node → Ring
  | .square _ | .cube _ | .diff _ | .image _ | .againQ _ => .large | .againP _ => .small | _ => .bit
/-- A design of `Prep`, and whether coefficients are kept once more. -/
structure Design extends ExactSeeds.Prep.Key.Design where again : Bool

namespace Design
variable (D : Design)
abbrev Masks := (p : Place D.c D.g D.n D.ι D.Node) → (D.kind p.ring).V
instance : Fintype D.Masks := inferInstance
/-- The setting with the names of key generation. An output is a place of `s₁` or `s₂`, in this order, with a slot. -/
@[reducible] def setting : Setting :=
  { D.base with
    S := Ring, kind := D.kind, Place := Place D.c D.g D.n D.ι D.Node, Claim := Empty, Num := Col D.n D.ι, Digit := Fin 23
    Tie := fun m => {x : Col D.n D.ι // D.mod x.1 = m}, sort := Place.ring, claimSort := Empty.elim
    Car := fun _ => Empty, Las := fun _ => Empty, Out := fun _ => Fin 2816 × D.base.σ, lasSlot := fun _ => Empty.elim
    Stream := D.Src × D.Masks, Priv := Unit, Entry := Unit, Read := Unit, Tag := Fin 2816, Rest := (D.Src × D.Masks) × D.Masks
    places := inferInstance, claims := inferInstance, ties := fun _ => inferInstance, nums := inferInstance
    digits := inferInstance, sorts := inferInstance, cars := fun _ => inferInstance, lass := fun _ => inferInstance
    outs := fun _ => inferInstance, stream := inferInstance, stream' := inferInstance }
/-- The set of the proof is that of the base. -/
instance : D.setting.Chosen := ⟨D.base.plus⟩
@[simp] theorem plus_eq : D.setting.plus = D.base.plus := rfl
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
  | .enter _ | .node _ | .square _ | .againQ _ | .againP _ => 0

def when : Place D.c D.g D.n D.ι D.Node → ℕ
  | .enter x => (D.since (.inl x)).getD 0
  | .node x => D.round x
  | .opens x => D.times.opens x
  | .square _ => 1
  | .cube _ => 2
  | .diff _ => D.times.diff
  | .seed .. => D.times.seed
  | .image _ => D.times.seed + 1
  | .againQ _ | .againP _ => if D.again then D.times.depth else 0

/-! ## Wires, places and ties -/

/-- The slots of a request: for the form and mask of each place, for the bits and for the tie of each column, and the slots in which each
coefficient goes out. -/
structure Slots where
  place : Place D.c D.g D.n D.ι D.Node → D.base.σ
  (number tie : Col D.n D.ι → D.base.σ)
  holds : Ring → Fin 2816 → D.base.σ → Prop
/-- What a request fixes: the dealers of the columns, a frame with parties, panels, bundles and the layout of link and check, and slots. -/
structure Order where (dealer : D.ι → D.base.H) (frame : D.setting.Program) (slots : D.Slots)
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
/-- The coefficient at place `x` of the key, modulo `q` and modulo `p`. -/
def keyQ (x : Fin 2816) : D.setting.Wire (D.base.residue D.large) := combine (fun o i => if Stands o.toEarly i x then 1 else 0) 0
def keyP (x : Fin 2816) : D.setting.Wire (D.base.residue D.small) :=
  rows y .small (fun o i => if Stands o i x then 1 else 0) fun o => ∑ i with Stands o i x, D.toP (((o.top i).getD 0 : ℕ) - 7)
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
  | .againQ x => if D.again then .kept y.frame.narrow ⟨[], [keyQ x]⟩ else .idle
  | .againP x => if D.again then .kept y.frame.narrow ⟨[], [keyP y x]⟩ else .idle
def out : (s : Ring) → Fin 2816 → Option (D.setting.Wire (D.kind s))
  | .large, x => some (if D.again then kept (.againQ x) none else keyQ x)
  | .small, x => some (if D.again then kept (.againP x) none else keyP y x)
  | .bit, _ => none
/-- The program of an order with all wires in the first slot. An output stands once for each slot in which it goes out. -/
def flat : D.setting.Program :=
  { y.frame with
    round := D.when, role := role y, mask := fun p t => t.2 p, maskSlot := fun _ => D.base.base, depth := D.times.depth
    test := fun r e => (r = 2 → ∀ l, root ((D.decode e).cube l) ^ 3 = (D.decode e).cube l) ∧
      (r = D.times.high → (D.decode e).Full)
    allowed := fun _ _ => True, claim := fun x => x.elim
    needs := fun _ x => x.elim, reads := fun _ x => x.elim
    out := fun s x => if y.slots.holds s x.1 x.2 then (out y s x.1).map fun w => ⟨w, some x.1, ∅⟩ else none
    early := fun _ _ => (), late := fun _ _ => ()
    dealers := {j | ∃ x, D.Used x ∧ y.dealer x.2.2 = j}, numbers := fun j => {x | D.Used x ∧ y.dealer x.2.2 = j}
    weight := fun _ x i => if i.val < width x.1 then 2 ^ i.val else 0
    bit := fun j x i => if i.val < width x.1 then kept (.enter (x, i)) (some j) else .public' D.base.base 0
    factor := fun _ x ι _ => if ι.2.1 = x then 1 else 0
    side := fun ⟨_, x, rfl⟩ => if D.Used x then ((column y x).map fun _ => .times _ (sign x.1)).add
      (.public' D.base.base fun e => res (shift (D.decode e).diff x)) else .public' D.base.base 0
    tied := D.times.tied }
/-- The program of an order. -/
def program : D.setting.Program := laid (flat y)
  ⟨y.slots.place, fun c => c.elim, fun _ x => x.elim, fun _ x => x.2, y.slots.number, fun ι => y.slots.tie ι.2.1⟩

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
/-- The value of a sharing is that of its coefficient, whatever the slot. -/
def reading : Reading D.setting where
  wire _ k
    | .large, x => D.toQ ((List.ofFn k.1.1 ++ List.ofFn k.1.2).getD x.1 0)
    | .small, x => D.toP ((List.ofFn k.2.1 ++ List.ofFn k.2.2).getD x.1 0)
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

/-- **The program meets the rules of the engine,** under each layout, once it has the sizes, slots and bundles that the engine asks for and
its joined products, if any, keep the weighted sum of the rows, and once its rows separate. -/
def Matched : Prop := ∀ D : Design, D.Ok → ∀ (X : D.setting.Profile) (y : D.Order),
  (program y).Shape X → (program y).Separates → (program y).Good y.matching X
/-- **The program computes a run of key generation,** under each layout and in both ways to give out the key. -/
def Computed : Prop := ∀ (D : Design) (π : D.Picker), D.Ok → ∀ (X : D.setting.Profile) (P : D.setting.Program),
  π.get P ≠ none → P.Shape X → Generates π.link D.reading D.expandA P
end Design
end ExactSeeds.SlotBatch.Prep.Key
