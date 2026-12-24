import ExactSeeds.SlotBatch.Statement.Ideal
import ExactSeeds.Prep.Statement.Design
/-! # The batch as a program of the packed engine: names and circuits

This is `Prep.Statement.Design` with these changes. Kept lines reach their places by routes. The uses of digits may share a stock, and powers
are kept for each place of a digit and not for each line. A request keeps the nodes that the design names for it, and it opens only what
is in use, with the first top. The middle digits open for each place, so their names hold a use and a place. Each instance of this folder keeps all
its nodes. The lines of a stock stand on the rows of the
code in any order, so that a group of lines can keep to one slot and leave rows unused. An output has a name for each slot. One more
output holds the places of `x = (q - 1)/2 - 16 A y`.

Routes, the order of lines and the straight-line program are functions of the counts and names in a request. So the rule of the
profile fixes the slots of bits and of test slots by the index of a part, and a request chooses among them by the order of its
parts. All other slots are free for each request, and no route reads them. So the pools of nonces of specs/yedoma.md, which follow the slot that a request names for the residues of a new part, are not covered. These rules may be any functions, and they can decide any property of a request.
Honest code and the reductions run them, so the bounds say something for cheap rules only. The limits and departures in the header of `Prep.Statement.Design` hold here too,
but for packing and the powers on each line. So lines from leaders, one ripple and differences that do not open are not covered. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep
open Classical Finset Function Batch Lines Matrix
open Common hiding shown
open SeedEngine (Setting)
open Sorter (Layout)
open scoped BigOperators

export ExactSeeds.Prep (Stock Stock.family Stock.width Ring Col In Opening Place Place.ring Times Times.Ok Times.opens)

/-! ## Names -/

/-- The outputs: coefficients of new parts, gates, bits of `w₁`, the wires of test slots, and the places of `x`. -/
inductive Out (n : ℕ)
  | part (fresh : Bool) (i : Fin n) (t : Fin 768) | gate (l : Fin n) | w1 (l : Fin n) (e : Fin 4)
  | vector (u : Use) (l : Fin n) (k : Fin 64) | zeta (P : Part) (l : Fin n)
  | table (P : Part) (l : Fin n) (high : Bool) (k : Fin 34) | lam (P : Part) (l : Fin n) | scaled (l : Fin n)
instance (n : ℕ) : Fintype (Out n) := Fintype.ofEquiv _ (proxy_equiv% Out n)
/-- A sum of bits with public coefficients, and a constant. -/
structure Lin (α : Type) where (coef : Opened → α → Bit) (const : Opened → Bit)

/-! ## The design -/

/-- A setting with its set for the proof and the two moduli, a matrix, a code with `M` rows and its chains, the sortings, the numbers of lines with
their routes and their positions among the rows, a bound `n` on all indices, the rounds, and a straight-line program on bits for each request. -/
structure Design (N : ℕ) where
  base : Setting
  chosen : base.Chosen
  (large small : base.Mod)
  toQ : Fq ≃+* base.Res large
  toP : Fp ≃+* base.Res small
  A : Mat
  (M k n : ℕ) [pos : NeZero M]
  (ι Node : Type) [cols : Fintype ι] [nodes : Fintype Node]
  E : Matrix (ZMod M) ι ℤ
  chain : ZMod M → Chain ι
  takes : ZMod M ↪ ι
  lay : Part → Layout
  lines : BatchReq N → ℕ
  digits : BatchReq N → Use → ℕ
  fill : BatchReq N → Route (Part × ℕ × ℕ)
  seat : BatchReq N → Route (Use × ℕ × ℕ)
  /-- Line `l` of a stock is row `spot l % M` of group `spot l / M`. -/
  spot : BatchReq N → Stock → Equiv.Perm ℕ
  times : Times
  round : Node → ℕ
  /-- The nodes that a request keeps. -/
  keeps : BatchReq N → Node → Prop
  prods : BatchReq N → Node → List (Lin (In n ι ⊕ Node) × Lin (In n ι ⊕ Node))
  lin : BatchReq N → Node → Lin (In n ι ⊕ Node)
  opens : BatchReq N → Opening n → Lin (In n ι ⊕ Node)
  gives : BatchReq N → Out n → Lin (In n ι ⊕ Node)
attribute [instance] Design.chosen Design.pos Design.cols Design.nodes

namespace Design
variable {N : ℕ} (D : Design N)
@[reducible] def batch : Batch.Program N := ⟨⟨8191, folded, rounded D.k, D.lay, D.base.f, D.lines, D.digits⟩, D.fill, D.seat⟩
@[reducible] def mod : Stock → D.base.Mod | .nonce | .round => D.large | _ => D.small
@[reducible] def kind : Ring → SeedEngine.Kind D.base.H D.base.σ
  | .bit => D.base.bits | .large => D.base.residue D.large | .small => D.base.residue D.small
/-- The sources in a stream: pieces of columns, of the drawn `μ` and of the leaders' bits, and the value of a set. -/
abbrev Src := ((c : Col D.n D.ι) → D.base.Res (D.mod c.1)) × (Fin D.n → Fq) × (Fin D.n → Fin D.base.f → Fin 10 → Bit) ×
  (Fin D.n → Fin 1024)
abbrev Masks := (p : Place D.n D.ι D.Node) → (D.kind p.ring).V
instance : Fintype D.Src := inferInstance
instance : Fintype D.Masks := inferInstance
/-- The modulus of the tie of a column, or of a place of a gate. -/
@[reducible] def tieMod (x : Col D.n D.ι ⊕ Fin D.n) : D.base.Mod := x.casesOn (fun c => D.mod c.1) fun _ => D.large
/-- The setting with the names of the batch. A sharing of an output is named by the output and its slot, and its address has the
output as its tag. -/
@[reducible] def setting : Setting :=
  { D.base with
    S := Ring, kind := D.kind, Place := Place D.n D.ι D.Node, Claim := Empty, Num := Col D.n D.ι ⊕ Fin D.n × Fin D.base.f
    Digit := Fin 23, Tie := fun m => {c // D.tieMod c = m}, sort := Place.ring, claimSort := Empty.elim
    Car := fun _ => Fin D.n × Fin 1280, Las := fun _ => Empty, Out := fun _ => Out D.n × D.base.σ
    lasSlot := fun _ => Empty.elim
    Stream := D.Src × D.Masks, Priv := Unit, Entry := Unit, Read := Unit, Tag := Out D.n
    Rest := (D.Src × D.Masks) × D.Masks
    places := inferInstance, claims := inferInstance, ties := fun _ => inferInstance, nums := inferInstance
    digits := inferInstance, sorts := inferInstance, cars := fun _ => inferInstance, lass := fun _ => inferInstance
    outs := fun _ => inferInstance, stream := inferInstance, stream' := inferInstance }
/-- The set of the proof is that of the base. -/
instance : D.setting.Chosen := ⟨D.base.plus⟩
@[simp] theorem plus_eq : D.setting.plus = D.base.plus := rfl
/-- The number of lines of a stock. -/
def count (r : BatchReq N) : Stock → ℕ
  | .nonce => D.lines r | .round => 1536 * r.attempts.length | .digit u => D.digits r u | .mask P => (D.lay P).slots * made r P
/-- The group of the column holds a line. -/
def Used (r : BatchReq N) (c : Col D.n D.ι) : Prop := ∃ l < D.count r c.1, D.spot r c.1 l / D.M = c.2.1
/-- The openings that a request sends: tops of its lines, and for each place of a digit the middle digits and the sum `ϑ` that its use needs. The
first top opens in each batch. -/
def InUse (r : BatchReq N) : Opening D.n → Prop
  | .top l _ => l < max 1 (D.lines r)
  | .high u l _ => l < D.digits r u
  | .mid u l e => l < D.count r (.mask u.1) ∧ e.val < 6 - u.bits
  | .theta u l e => l < D.count r (.mask u.1) ∧ e.val < u.bits
/-- The place that takes a line of digits. The choice is over public places, and the place is unique. -/
def taker (r : BatchReq N) (high : Use → ℕ → Option ℕ) (x : Use × ℕ) : Option (Use × ℕ × ℕ) :=
  if h : ∃ y : Use × ℕ × ℕ, digitAt D.batch r high y.1 y.2.1 y.2.2 = some x then some h.choose else none
/-- The lines of the request and their positions lie under the bound on indices. -/
def Fits (r : BatchReq N) : Prop := ∀ s, D.count r s ≤ D.n ∧ ∀ l < D.count r s, D.spot r s l < D.n
/-- A function on `Fin n`, read on all numbers. -/
def at' {α : Type} [Zero α] (x : Fin D.n → α) (l : ℕ) : α := if h : l < D.n then x ⟨l, h⟩ else 0
/-- The number on the first `w` of `m` bits. -/
def bits {m : ℕ} (w : ℕ) (x : Fin m → Bit) : ℕ := num w fun e => if h : e < m then x ⟨e, h⟩ else 0
/-- The public values as openings. Sums of gates are not read. -/
def decode (r : BatchReq N) (e : D.setting.Replies) : Opened :=
  let high (u : Use) := D.at' fun l => bits 4 fun i => e (.opens (.high u l i))
  let digit (u : Use) (l : ℕ) : Option ℕ :=
    if high u l = 0 then none else some <| (D.taker r (fun u l => if high u l = 0 then none else some (high u l)) (u, l)).elim (high u l)
      fun y => 2 ^ (6 - y.1.bits) * high u l +
        D.at' (fun p => bits (6 - y.1.bits) fun i => e (.opens (.mid y.1 p i))) ((D.lay y.1.1).slots * y.2.1 + y.2.2)
  ⟨D.at' fun l => bits 3 fun i => e (.opens (.top l i)), fun a k => D.at' (fun l => D.toQ.symm (e (.diff l))) (1536 * a + k), digit,
    fun u i j => (digitAt D.batch r digit u i j).map fun _ =>
      D.at' (fun l => bits u.bits fun i => e (.opens (.theta u l i))) ((D.lay u.1).slots * i + j), 0⟩
/-- The bits of the openings `o`. -/
def opened (r : BatchReq N) (o : Opened) : Opening D.n → Bit
  | .top l e => bit (o.top l) e
  | .high u l e => bit ((o.digit u l).getD 0) (6 - hiddenBits D.batch r o.digit (u, l) + e)
  | .mid u l e => (digitAt D.batch r o.digit u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots)).elim 0 fun x =>
    if e.val < 6 - u.bits then bit ((o.digit x.1 x.2).getD 0) e else 0
  | .theta u l e => bit ((o.theta u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots)).getD 0) e
/-- The value of an output in its ring, from the wires `y`, and 0 in the other rings. -/
def value (y : Handed) : (s : Ring) → Out D.n → (D.kind s).V
  | .large, .part false i t => D.toQ (y.kept i t)
  | .large, .part true i t => if h : t.val < 512 then D.toQ (y.fresh i ⟨t, h⟩) else 0
  | .large, .gate l => D.toQ (y.gate (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩)
  | .large, .scaled l => D.toQ (y.scaled (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩)
  | .bit, .w1 l e => bit (y.w1 (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩).val e
  | .small, .vector u l k =>
    let x := y.slot (l / (D.lay u.1).slots) u.1 (l % (D.lay u.1).slots); D.toP (if u.2 then x.a k else x.b k)
  | .small, .zeta P l => D.toP (y.slot (l / (D.lay P).slots) P (l % (D.lay P).slots)).zeta
  | .bit, .table P l high k => let x := y.slot (l / (D.lay P).slots) P (l % (D.lay P).slots); if high then x.A k else x.B k
  | .bit, .lam P l => (y.slot (l / (D.lay P).slots) P (l % (D.lay P).slots)).lam
  | .bit, _ | .large, _ | .small, _ => 0

/-! ## What the straight-line program computes -/

/-- The round of an input bit or a node. A bit that is not entered has none. -/
def since (r : BatchReq N) : In D.n D.ι ⊕ D.Node → Option ℕ
  | .inl x => if D.Used r x.1 ∧ x.2.val < x.1.1.width then some (D.times.enter x.1.1.family) else none
  | .inr x => if D.keeps r x then some (D.round x) else none
def when (r : BatchReq N) : Place D.n D.ι D.Node → ℕ
  | .enter x => (D.since r (.inl x)).getD 0
  | .node x => if D.keeps r x then D.round x else 0
  | .opens x => if D.InUse r x then D.times.opens x else 0
  | .diff l => if l < D.count r .round then D.times.diff else 0
  | .power u l e => if l < D.count r (.mask u.1) ∧ 2 ≤ e.val ∧ e.val < 2 ^ u.bits then D.times.high + e else 0
  | .sum l => if l < 1536 * r.gates then D.times.sum else 0
/-- The openings `o` as far as they stand before round `ρ`. -/
def before (r : BatchReq N) (o : Opened) (ρ : ℕ) : Opened := D.decode r fun
  | .opens x => if D.times.opens x < ρ then D.opened r o x else 0
  | .diff l => if D.when r (.diff l) < ρ then D.toQ (o.diff (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩) else 0
  | .enter _ | .node _ | .power .. | .sum _ => 0
/-- The value of a sum at round `ρ`, on the bits `v` of earlier rounds. -/
def eval (r : BatchReq N) (o : Opened) (ρ : ℕ) (v : In D.n D.ι ⊕ D.Node → Bit) (x : Lin (In D.n D.ι ⊕ D.Node)) : Bit :=
  ∑ y with ∃ a ∈ D.since r y, a < ρ, x.coef (D.before r o ρ) y * v y + x.const (D.before r o ρ)
/-- The bits through round `ρ`, from the entered bits `v`. -/
def through (r : BatchReq N) (o : Opened) (v : In D.n D.ι → Bit) : ℕ → In D.n D.ι ⊕ D.Node → Bit
  | 0 => Sum.elim v 0
  | ρ + 1 => Sum.elim v fun x => if D.round x = ρ + 1 then
      ((D.prods r x).map fun t => D.eval r o (ρ + 1) (through r o v ρ) t.1 * D.eval r o (ρ + 1) (through r o v ρ) t.2).sum +
        D.eval r o (ρ + 1) (through r o v ρ) (D.lin r x) else through r o v ρ (.inr x)
/-- The integer of line `l` of a stock: the row of its group, on the entered bits. -/
def line (r : BatchReq N) (v : In D.n D.ι → Bit) (s : Stock) (l : ℕ) : ℕ :=
  let p := D.spot r s l
  num ((D.chain p).most s.width).size
    ((D.chain p).bits s.width fun d i => D.at' (fun g => if h : i < 23 then v ((s, g, d), ⟨i, h⟩) else 0) (p / D.M))
def entries (r : BatchReq N) (v : In D.n D.ι → Bit) : Entries D.batch :=
  ⟨D.line r v .nonce, fun a k => D.line r v .round (1536 * a + k), fun u => D.line r v (.digit u),
    fun i P j => D.line r v (.mask P) ((D.lay P).slots * i + j)⟩
/-- On each run, the sums that open have the bits of its openings in use, and the outputs in bits are its wires. -/
def Computes : Prop := ∀ (s : Start D.batch) ξ v, s.b = 0 → D.Fits s.r →
  let x : Run D.batch := ⟨s, ξ, D.entries s.r v⟩
  (∀ y, D.InUse s.r y → D.eval s.r x.opened (D.times.opens y) (D.through s.r x.opened v (D.times.opens y - 1)) (D.opens s.r y) =
    D.opened s.r x.opened y) ∧
  ∀ y, D.eval s.r x.opened (D.times.depth + 1) (D.through s.r x.opened v D.times.depth) (D.gives s.r y) =
    D.value ((computed x).cut D.batch s.r (x.opened.Gives D.batch 0 s.r)) .bit y
end Design
end ExactSeeds.SlotBatch.Prep
