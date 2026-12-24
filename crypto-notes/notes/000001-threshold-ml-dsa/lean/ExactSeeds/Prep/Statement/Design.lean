import ExactSeeds.Prep.Statement.Ideal
import SeedEngine.Statement.Plain
/-! # The batch as a program of the engine

Lines come from a code. Each column has a residue that is known to its dealer, who inputs the bits of a number with a tie. The tops
of nonce lines, the differences, the tops of digits in two stages and the sums `ϑ` open. Powers of digits are kept modulo `p`, and a
gate takes one sum place and one tie for each coefficient. All other places are kept bits. They may form any straight-line
program that computes the forms of `Statement.Batch`, with coefficients that read public values.

**The circuits are a premise.** Fold, rounding, sorting and tables enter as `Computes`, on a free program. `Exists` has no bound on
size, and the program that proves it is a table of indicators, with two rounds for each entered bit. `Statement.Sized` shows that
a program near the size of the design exists, and says how far its counts are from those of the design. `Statement.Written` writes one out.
Neither counts the work for public coefficients.

**The premises do not give output.** The numbers of lines are free. A design with no lines for nonces or digits meets all premises
and never gives output. `Statement.Passes` says that an honest batch passes, and gives output as often as uniform openings fill
its parts. A figure for this chance is shown for the requests of the witnesses only.

**Not covered.** Lines from leaders and their set, one ripple, differences that do not open, and packing. Also columns of one
family that enter in different rounds, a shorter schedule for the powers, and gates with one hidden summand by groups of sets. So
the codes by leaders are out, and the circulant codes are covered only with all columns entering together, where the design lets
the first vector enter last.

**Departures from the design.** One map names the dealers for all groups of lines, one panel serves all kept places and one all open
places, where the design lets dealers and panels take turns. All columns of the rounding enter after the differences. Each digit
line keeps 62 powers in sequence, whether it is kept or dropped. A sum `ϑ` opens for each digit that exists, also at a slot that
lacks the other one. So the program opens more than the design, or fixes a choice that the engine leaves free. The specification joins
the products of dots in the check. A frame may name joined products, but no frame of a witness does, and the written convolutions are no
dots in the sense of the engine's claims. So batches that fold have no instance with the specified check. -/
noncomputable section
namespace ExactSeeds.Prep
open Classical Finset Function Batch Lines Matrix
open Common hiding shown
open SeedEngine (Setting)
open Sorter (Layout)
open scoped BigOperators

/-! ## Names -/

/-- The stocks of lines. Line `1536 a + k` of the rounding serves place `k` of attempt `a`, and line `J i + j` of a mask serves slot
`j` of part `i`. -/
inductive Stock | nonce | round | digit (u : Use) | mask (P : Part)
instance : Fintype Stock := Fintype.ofEquiv _ (proxy_equiv% Stock)
def Stock.family : Stock → Family | .nonce => .nonce | .round => .round | .digit _ => .digit | .mask _ => .mask
def Stock.width : Stock → ℕ | .nonce | .round => 23 | _ => 10
/-- Bits, residues modulo `q` and residues modulo `p`. -/
inductive Ring | bit | large | small
instance : Fintype Ring := Fintype.ofEquiv _ (proxy_equiv% Ring)
/-- A column of a group of lines, and one of its bits. -/
abbrev Col (n : ℕ) (ι : Type) := Stock × Fin n × ι
abbrev In (n : ℕ) (ι : Type) := Col n ι × Fin 23
/-- The bits that open. -/
inductive Opening (n : ℕ)
  | top (l : Fin n) (e : Fin 3) | high (u : Use) (l : Fin n) (e : Fin 4) | mid (u : Use) (l : Fin n) (e : Fin 2)
  | theta (u : Use) (l : Fin n) (e : Fin 6)
instance (n : ℕ) : Fintype (Opening n) := Fintype.ofEquiv _ (proxy_equiv% Opening n)
inductive Place (n : ℕ) (ι Node : Type)
  | enter (x : In n ι) | node (x : Node) | opens (x : Opening n) | diff (l : Fin n) | power (u : Use) (l : Fin n) (e : Fin 64)
  | sum (l : Fin n)
instance (n : ℕ) (ι Node : Type) [Fintype ι] [Fintype Node] : Fintype (Place n ι Node) :=
  Fintype.ofEquiv _ (proxy_equiv% Place n ι Node)
@[reducible] def Place.ring {n ι Node} : Place n ι Node → Ring | .diff _ | .sum _ => .large | .power .. => .small | _ => .bit
/-- The outputs: coefficients of new parts, gates, bits of `w₁`, and the wires of slots. -/
inductive Out (n : ℕ)
  | part (fresh : Bool) (i : Fin n) (t : Fin 768) | gate (l : Fin n) | w1 (l : Fin n) (e : Fin 4)
  | vector (u : Use) (l : Fin n) (k : Fin 64) | zeta (P : Part) (l : Fin n)
  | table (P : Part) (l : Fin n) (high : Bool) (k : Fin 34) | lam (P : Part) (l : Fin n)
instance (n : ℕ) : Fintype (Out n) := Fintype.ofEquiv _ (proxy_equiv% Out n)
/-- The rounds of inputs, of the first top, of differences, of the first stage of digits, of `ϑ` and of sums, the last round that a
tie reads, and the last round. -/
structure Times where (enter : Family → ℕ) (top diff high theta sum tied depth : ℕ)
def Times.Ok (T : Times) : Prop := (∀ F, 1 ≤ T.enter F ∧ T.enter F ≤ T.tied) ∧ T.enter .nonce < T.top ∧ T.top + 2 < T.diff ∧
  T.diff < T.enter .round ∧ T.enter .digit < T.high ∧ T.enter .round < T.theta ∧ T.high + 1 < T.theta ∧ 1 ≤ T.sum ∧
  T.sum ≤ T.tied ∧ T.tied ≤ T.depth ∧ T.theta ≤ T.depth ∧ T.high + 63 ≤ T.depth
def Times.opens {n : ℕ} (T : Times) : Opening n → ℕ
  | .top _ e => T.top + e | .high .. => T.high | .mid .. => T.high + 1 | .theta .. => T.theta
/-- A sum of bits with public coefficients, and a constant. -/
structure Lin (α : Type) where (coef : Opened → α → Bit) (const : Opened → Bit)

/-! ## The design -/

/-- A setting with its set for the proof and the two moduli, a matrix, a code with `M` rows and its chains, the sortings, the numbers of lines, a bound `n` on
all indices, the rounds, and a straight-line program on bits for each request. -/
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
  times : Times
  round : Node → ℕ
  prods : BatchReq N → Node → List (Lin (In n ι ⊕ Node) × Lin (In n ι ⊕ Node))
  lin : BatchReq N → Node → Lin (In n ι ⊕ Node)
  opens : BatchReq N → Opening n → Lin (In n ι ⊕ Node)
  gives : BatchReq N → Out n → Lin (In n ι ⊕ Node)
attribute [instance] Design.chosen Design.pos Design.cols Design.nodes

namespace Design
variable {N : ℕ} (D : Design N)
@[reducible] def batch : Batch.Program N := ⟨8191, folded, rounded D.k, D.lay, D.base.f, D.lines, D.digits⟩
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
/-- The setting with the names of the batch. -/
@[reducible] def setting : Setting :=
  { D.base with
    S := Ring, kind := D.kind, Place := Place D.n D.ι D.Node, Claim := Empty, Num := Col D.n D.ι ⊕ Fin D.n × Fin D.base.f
    Digit := Fin 23, Tie := fun m => {c // D.tieMod c = m}, sort := Place.ring, claimSort := Empty.elim
    Car := fun _ => Fin D.n × Fin 1280, Las := fun _ => Empty, Out := fun _ => Out D.n, lasSlot := fun _ => Empty.elim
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
def Used (r : BatchReq N) (c : Col D.n D.ι) : Prop := D.M * c.2.1 < D.count r c.1
/-- A function on `Fin n`, read on all numbers. -/
def at' {α : Type} [Zero α] (x : Fin D.n → α) (l : ℕ) : α := if h : l < D.n then x ⟨l, h⟩ else 0
/-- The number on the first `w` of `m` bits. -/
def bits {m : ℕ} (w : ℕ) (x : Fin m → Bit) : ℕ := num w fun e => if h : e < m then x ⟨e, h⟩ else 0
/-- The public values as openings. Sums of gates are not read. -/
def decode (r : BatchReq N) (e : D.setting.Replies) : Opened :=
  let digit (u : Use) (l : ℕ) : Option ℕ :=
    let h := D.at' (fun l => bits 4 fun i => e (.opens (.high u l i))) l
    if h = 0 then none else some (2 ^ (6 - u.bits) * h + D.at' (fun l => bits (6 - u.bits) fun i => e (.opens (.mid u l i))) l)
  ⟨D.at' fun l => bits 3 fun i => e (.opens (.top l i)), fun a k => D.at' (fun l => D.toQ.symm (e (.diff l))) (1536 * a + k), digit,
    fun u i j => (digitAt D.batch r digit u i j).map fun _ =>
      D.at' (fun l => bits u.bits fun i => e (.opens (.theta u l i))) ((D.lay u.1).slots * i + j), 0⟩
/-- The bits of the openings `o`. -/
def opened (o : Opened) : Opening D.n → Bit
  | .top l e => bit (o.top l) e
  | .high u l e => bit ((o.digit u l).getD 0) (6 - u.bits + e)
  | .mid u l e => if e.val < 6 - u.bits then bit ((o.digit u l).getD 0) e else 0
  | .theta u l e => bit ((o.theta u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots)).getD 0) e
/-- The value of an output in its ring, from the wires `y`, and 0 in the other rings. -/
def value (y : Handed) : (s : Ring) → Out D.n → (D.kind s).V
  | .large, .part false i t => D.toQ (y.kept i t)
  | .large, .part true i t => if h : t.val < 512 then D.toQ (y.fresh i ⟨t, h⟩) else 0
  | .large, .gate l => D.toQ (y.gate (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩)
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
  | .inr x => some (D.round x)
def when (r : BatchReq N) : Place D.n D.ι D.Node → ℕ
  | .enter x => (D.since r (.inl x)).getD 0
  | .node x => D.round x
  | .opens x => D.times.opens x
  | .diff l => if l < D.count r .round then D.times.diff else 0
  | .power u l e => if l < D.digits r u ∧ 2 ≤ e.val then D.times.high + e else 0
  | .sum l => if l < 1536 * r.gates then D.times.sum else 0
/-- The openings `o` as far as they stand before round `ρ`. -/
def before (r : BatchReq N) (o : Opened) (ρ : ℕ) : Opened := D.decode r fun
  | .opens x => if D.times.opens x < ρ then D.opened o x else 0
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
def line (v : In D.n D.ι → Bit) (s : Stock) (l : ℕ) : ℕ := num ((D.chain l).most s.width).size
  ((D.chain l).bits s.width fun d i => D.at' (fun g => if h : i < 23 then v ((s, g, d), ⟨i, h⟩) else 0) (l / D.M))
def entries (v : In D.n D.ι → Bit) : Entries D.batch := ⟨D.line v .nonce, fun a k => D.line v .round (1536 * a + k),
  fun u => D.line v (.digit u), fun i P j => D.line v (.mask P) ((D.lay P).slots * i + j)⟩
/-- On each run, the sums that open have the bits of its openings, and the outputs in bits are its wires. -/
def Computes : Prop := ∀ (s : Start D.batch) ξ v, s.b = 0 → (∀ c, D.count s.r c ≤ D.n) →
  let x : Run D.batch := ⟨s, ξ, D.entries v⟩
  (∀ y, D.eval s.r x.opened (D.times.opens y) (D.through s.r x.opened v (D.times.opens y - 1)) (D.opens s.r y) =
    D.opened x.opened y) ∧
  ∀ y, D.eval s.r x.opened (D.times.depth + 1) (D.through s.r x.opened v D.times.depth) (D.gives s.r y) =
    D.value ((computed x).cut D.batch s.r (x.opened.Gives D.batch 0 s.r)) .bit y
end Design
end ExactSeeds.Prep
