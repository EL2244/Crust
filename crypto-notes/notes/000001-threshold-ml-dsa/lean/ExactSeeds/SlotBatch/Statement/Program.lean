import ExactSeeds.SlotBatch.Statement.Design
import ExactSeeds.SlotBatch.Statement.Layout
/-! # The wires and places of the batch, under a layout

An *order* holds what a request fixes, as in `Prep.Statement.Program`, and its slots. The wires are written in the first slot, as there.
The program of an order then moves each form with its mask to the slot of its place, and each output to the slots in which it goes
out. Bundles are part of the frame. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Design
open Classical Finset Function Batch Lines Matrix
open Common hiding shown
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Form Role)
open scoped BigOperators

variable {N : ℕ} (D : Design N)
/-- The slots of a request: for the form and mask of each place, for the carried parts of each attempt, for the bits of each number, for
the side of each tie, and the slots in which each output goes out. -/
structure Slots where
  place : Place D.n D.ι D.Node → D.base.σ
  carried : Fin D.n → D.base.σ
  number : D.setting.Num → D.base.σ
  tie : Col D.n D.ι ⊕ Fin D.n → D.base.σ
  holds : Out D.n → D.base.σ → Prop
structure Order where
  r : BatchReq N
  dealer : D.ι → D.base.H
  leader : Fin D.n → Fin D.base.f ↪ D.base.H
  further : Fin D.n → D.base.H
  source : ℕ → D.base.Dg
  frame : D.setting.Program
  slots : D.Slots

/-! ## Wires -/

section Wires
variable {D} {k : SeedEngine.Kind D.base.H D.base.σ}
/-- The sum of a family of wires, each times a public coefficient, and a public constant. -/
def linear {α : Type} [Fintype α] (w : α → D.setting.Wire k) (c : D.setting.Replies → α → k.W) (z : D.setting.Replies → k.W) :
    D.setting.Wire k := univ.toList.foldr (fun a y => ((w a).map fun e => .times k (c e a)).add y) (.public' D.base.base z)
/-- A residue as a value of its ring. -/
abbrev res {m : D.base.Mod} (x : D.base.Res m) : (D.base.residue m).W := ⟨x, trivial⟩
abbrev one (x : Bit) : D.base.bits.W := ⟨D.base.bits.up x, D.base.bits.up_mem x⟩
/-- The mask of a place with its reply. -/
def kept (p : Place D.n D.ι D.Node) (owner : Option D.base.H) : D.setting.Wire (D.kind p.ring) :=
  .held (G := D.setting) p D.base.base owner fun t => t.2 p
variable (y : D.Order)
/-- The public values among the replies. -/
def pub (e : D.setting.Replies) : D.setting.Replies
  | .opens x => if D.InUse y.r x then e (.opens x) else 0
  | .diff l => if l < D.count y.r .round then e (.diff l) else 0
  | .sum l => if l < 1536 * y.r.gates then e (.sum l) else 0
  | .enter _ | .node _ | .power .. => 0
def seen (e : D.setting.Replies) : Opened := D.decode y.r (pub y e)
/-- The residue of a column, which its dealer knows. -/
def column (c : Col D.n D.ι) : D.setting.Wire (D.base.residue (D.mod c.1)) :=
  .known (G := D.setting) D.base.base (y.dealer c.2.2) fun t => res (t.1.1 c)
/-- The residue of line `l`, times a public coefficient, summed over the lines of a stock, with a constant. -/
def rows (s : Stock) (c : Opened → Fin D.n → D.base.Res (D.mod s)) (z : Opened → D.base.Res (D.mod s)) :
    D.setting.Wire (D.base.residue (D.mod s)) :=
  linear (fun x : Fin D.n × D.ι => column y (s, x))
    (fun e x => res (∑ l : Fin D.n with D.spot y.r s l.val / D.M = x.1.val, c (seen y e) l * D.E (D.spot y.r s l.val) x.2))
    fun e => res (z (seen y e))
/-- A sum of bits of rounds before `ρ`. -/
def bitWire (ρ : ℕ) (x : Lin (In D.n D.ι ⊕ D.Node)) : D.setting.Wire D.base.bits :=
  linear (fun a : {a // ∃ b ∈ D.since y.r a, b < ρ} => match a.1 with
    | .inl i => kept (.enter i) (some (y.dealer i.1.2.2))
    | .inr i => kept (.node i) none) (fun e a => one (x.coef (seen y e) a)) fun e => one (x.const (seen y e))
/-- A coefficient of a new part. -/
def partWire (P : Part) (i t : ℕ) : D.setting.Wire (D.base.residue D.large) :=
  rows y .nonce (fun o l => if lineAt D.batch y.r o.top P i t = some l.val then 1 else 0) fun o =>
    (lineAt D.batch y.r o.top P i t).elim 0 fun l => D.toQ (8191 - 2 ^ 20 * o.top l - 524288 + 1)
/-- Coefficient `t` of the nonce of attempt `a` is carried. -/
def Carries (x : Fin D.n × Fin 1280) : Prop :=
  let p := y.r.attempts.getD x.1 default
  x.1 < y.r.attempts.length ∧ (if x.2.val < 768 then p.1.1 else p.2.1) ≠ 0
/-- The address of a carried coefficient: the same place of the part that the attempt names. -/
def address (x : Fin D.n × Fin 1280) : Option D.setting.Address :=
  let p := y.r.attempts.getD x.1 default
  let a := if x.2.val < 768 then p.1 else p.2
  if h : a.2 < D.n then
    some ⟨y.source a.1, .part (768 ≤ x.2.val) ⟨a.2, h⟩ ⟨x.2 % 768, Nat.mod_lt _ (by decide)⟩, D.base.base, ∅⟩ else none
def nonceWire (x : Fin D.n × Fin 1280) : D.setting.Wire (D.base.residue D.large) :=
  let p := y.r.attempts.getD x.1 default
  if Carries y x then .carry (G := D.setting) D.base.base .large x
  else if x.2.val < 768 then partWire y .kept p.1.2 x.2 else partWire y .fresh p.2.2 (x.2 - 768)
/-- `(q - 1)/2 - 16 A y - ξ` at line `l` of the rounding. -/
def diffWire (l : Fin D.n) : D.setting.Wire (D.base.residue D.large) :=
  (linear (fun t : Fin 1280 => nonceWire y (⟨l / 1536, (Nat.div_le_self ..).trans_lt l.2⟩, t))
    (fun _ t => res (D.toQ (-16 * D.A.app (Pi.single t 1) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩))) fun _ => res (D.toQ 4190208)).add
    (rows y .round (fun _ l' => if l' = l then -1 else 0) 0)
/-- The digit of test slot `l`: the residue of the line that it takes, less what has opened. -/
def digitWire (u : Use) (l : Fin D.n) : D.setting.Wire (D.base.residue D.small) :=
  let taken (o : Opened) := digitAt D.batch y.r o.digit u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots)
  linear (fun v : Use => rows y (.digit v) (fun o l' => if taken o = some (v, l'.val) then 1 else 0) 0) (fun _ _ => res 1)
    fun e => res ((taken (seen y e)).elim 0 fun x => D.toP (3 - 2 ^ u.bits * ((seen y e).digit x.1 x.2).getD 0))
/-- Power `e` of this digit. -/
def powerWire (u : Use) (l : Fin D.n) (e : Fin 64) : D.setting.Wire (D.base.residue D.small) :=
  if e.val = 0 then .public' D.base.base fun _ => 1
  else if e.val = 1 then digitWire y u l else kept (.power u l e) none
/-- The drawn `μ` of a place of a gate, and bit `i` of leader `d`. -/
def drawnWire (l : Fin D.n) : D.setting.Wire (D.base.residue D.large) :=
  .drawn (G := D.setting) D.base.base fun t => res (D.toQ (t.1.2.1 l))
def leaderBit (l : Fin D.n) (d : Fin D.base.f) (i : Fin 23) : D.setting.Wire D.base.bits :=
  .known (G := D.setting) D.base.base (y.leader l d) fun t => one (if h : i.val < 10 then t.1.2.2.1 l d ⟨i, h⟩ else 0)
/-- The wire times the public bit that says that its part gives output. -/
def given {m : D.base.Mod} (P : Part) (i : ℕ) (w : D.setting.Wire (D.base.residue m)) : D.setting.Wire (D.base.residue m) :=
  w.map fun e => .times _ (if (seen y e).Gives D.batch 0 y.r P i then 1 else 0)
/-- The wire of an output in its ring. -/
def outForm : (s : Ring) → Out D.n → Option (D.setting.Wire (D.kind s))
  | .large, .part false i t => some (given y .kept i (partWire y .kept i t))
  | .large, .part true i t => some (given y .fresh i (partWire y .fresh i t))
  | .large, .gate l => if l < 1536 * y.r.gates then some (((drawnWire l).add (.public' D.base.base fun e => res (pub y e (.sum l)))).add
      (.ofSet (G := D.setting) D.base.base ⟨univ.map (y.leader l), by simp⟩ fun t _ _ => res (t.1.2.2.2 l).val)) else none
  | .small, .vector u l k =>
    let i := l / (D.lay u.1).slots; let j := l % (D.lay u.1).slots
    some (given y u.1 i (linear (fun x : {x : Fin 64 // x.val < 2 ^ u.bits} => powerWire y u l x.1) (fun e x => res (if k < u.length then
      D.toP ((Lagrange.basis (range (2 ^ u.bits)) (fun i : ℕ => (i : Fp)) (k ^^^ ((seen y e).theta u i j).getD 0)).coeff x.1) else 0)) 0))
  | .small, .zeta P l => some (given y P (l / (D.lay P).slots) (rows y (.mask P) (fun _ l' => if l' = l then 1 else 0) 0))
  | .large, .scaled l => some (given y .low (l / 1536)
    ((rows y .round (fun _ l' => if l' = l then 1 else 0) 0).add (.public' D.base.base fun e => res (pub y e (.diff l)))))
  | .bit, x@(.w1 ..) | .bit, x@(.table ..) | .bit, x@(.lam ..) => some (bitWire y (D.times.depth + 1) (D.gives y.r x))
  | _, _ => none
/-- The request makes the part, attempt or gate that holds the output. -/
def Makes (r : BatchReq N) : Out D.n → Prop
  | .part fresh i t => if fresh then i < r.fresh ∧ t.val < 512 else i < r.kept
  | .gate l => l < 1536 * r.gates
  | .w1 l _ | .scaled l => l < D.count r .round
  | .vector (P, _) l _ | .zeta P l | .table P l .. | .lam P l => l < D.count r (.mask P)
/-- The outputs. What the request does not make has no output, and so no address that a later request could name. -/
def outWire (s : Ring) (x : Out D.n) : Option (D.setting.Wire (D.kind s)) := if Makes y.r x then outForm y s x else none

/-! ## Places and ties -/

/-- What the lines of a stock absorb. -/
def absorbed (o : Opened) : (s : Stock) → ℕ → D.base.Res (D.mod s)
  | .round, l => D.toQ (o.diff (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩)
  | .mask P, _ => if P = .low then -516 else -514
  | .nonce, _ | .digit _, _ => 0
/-- The public part `Δ` of the tie of a column. -/
def shift (r : BatchReq N) (o : Opened) (c : Col D.n D.ι) : D.base.Res (D.mod c.1) :=
  extend D.takes (((D.E.map (↑)).submatrix id D.takes)⁻¹ *ᵥ fun i : ZMod D.M =>
    absorbed o c.1 ((D.spot r c.1).symm (D.M * c.2.1 + i.val)) - ((D.chain i).off c.1.width : D.base.Res (D.mod c.1))) 0 c.2.2
/-- The ties of masks read `-ξ`. -/
def sign (s : Stock) : ℤ := if s.family = .mask then -1 else 1
/-- A value that a party knows, from the streams that it holds. -/
def own {α : Type} [AddCommMonoid α] (o : D.setting.Own) (g : D.Src → α) : α := ∑ U, ((o.t U).map fun t => g t.1).getD 0
def role : (p : Place D.n D.ι D.Node) → D.setting.Role (D.kind p.ring)
  | .enter x => if D.since y.r (.inl x) = none then .idle else .input (y.dealer x.1.2.2) fun o e =>
    bit (sign x.1.1 * own o (·.1 x.1) + shift y.r (seen y e) x.1).val x.2
  | .node x => if D.keeps y.r x then .kept y.frame.wide ⟨(D.prods y.r x).map fun t =>
    (bitWire y (D.round x) t.1, bitWire y (D.round x) t.2), [bitWire y (D.round x) (D.lin y.r x)]⟩ else .idle
  | .opens x => if D.InUse y.r x then .opened y.frame.narrow ⟨[], [bitWire y (D.times.opens x) (D.opens y.r x)]⟩ .bare else .idle
  | .diff l => if l < D.count y.r .round then .opened y.frame.narrow ⟨[], [diffWire y l]⟩ .bare else .idle
  | .power u l e => if l < D.count y.r (.mask u.1) ∧ 2 ≤ e.val ∧ e.val < 2 ^ u.bits then
    .kept y.frame.wide ⟨[(powerWire y u l 1, powerWire y u l (e - 1))], []⟩ else .idle
  | .sum l => if l < 1536 * y.r.gates then .sum (insert (y.further l) (univ.map (y.leader l)))
    (fun j o _ _ => ∑ d with y.leader l d = j, (bits 10 fun i => own o (·.2.2.1 l d i) : ℕ))
    [(drawnWire l).map fun _ => .times _ (-1)] id false else .idle
/-- The side of a tie: `±ξ + Δ` for a column, and `μ` plus the reply for a place of a gate. Ties out of use read 0. -/
def side : (ι : D.setting.Ties) → D.setting.Wire (D.base.residue ι.1)
  | ⟨_, .inl c, rfl⟩ => if D.Used y.r c then ((column y c).map fun _ => .times _ (sign c.1)).add
    (.public' D.base.base fun e => res (shift y.r (seen y e) c)) else .public' D.base.base 0
  | ⟨_, .inr l, rfl⟩ => if l < 1536 * y.r.gates then (drawnWire l).add (.public' D.base.base fun e => res (pub y e (.sum l)))
    else .public' D.base.base 0
/-- The owner of a number that is in use. -/
def owner : D.setting.Num → Option D.base.H
  | .inl c => if D.Used y.r c then some (y.dealer c.2.2) else none
  | .inr x => if x.1 < 1536 * y.r.gates then some (y.leader x.1 x.2) else none
/-- The program of an order with all wires in the first slot. An output stands once for each slot in which it goes out. -/
def flat : D.setting.Program :=
  { y.frame with
    round := D.when y.r, role := role y, mask := fun p t => t.2 p, maskSlot := fun _ => D.base.base, depth := D.times.depth
    test := fun _ _ => True, allowed := fun _ _ => True, claim := fun c => c.elim, needs := fun _ c => c.elim
    reads := fun s x => if s = .large ∧ Carries y x then address y x else none
    out := fun s x => if y.slots.holds x.1 x.2 then (outWire y s x.1).map fun w => ⟨w, some x.1, ∅⟩ else none
    early := fun _ _ => (), late := fun _ _ => ()
    dealers := {j | ∃ l, owner y l = some j}, numbers := fun j => {l | owner y l = some j}
    weight := fun _ l i => if i.val < l.elim (·.1.width) (fun _ => 10) then 2 ^ i.val else 0
    bit := fun j l i => match l with
      | .inl c => if i.val < c.1.width then kept (.enter (c, i)) (some j) else .public' D.base.base 0
      | .inr x => leaderBit y x.1 x.2 i
    factor := fun _ l ι _ => if ι.2.1 = l.map id Prod.fst then 1 else 0
    side := side y, tied := D.times.tied }
/-- The program of an order. -/
def program : D.setting.Program := laid (flat y)
  ⟨y.slots.place, fun c => c.elim, fun _ x => y.slots.carried x.1, fun _ x => x.2, y.slots.number, fun ι => y.slots.tie ι.2.1⟩
end Wires

/-! ## The claims -/

/-- The premises on a design: the chains form the code within the bounds on `Q`, the columns that absorb are invertible, the
sortings cover their parts, the rounds are in order, and the straight-line program computes the forms. -/
structure Ok : Prop where
  setting : D.setting.Ok
  rows : ∀ i, (D.chain i).row = D.E i
  unit : ∀ s, IsUnit (((D.E.map (↑)).submatrix id D.takes : Matrix _ _ (D.base.Res (D.mod s)))).det
  most : 2 ≤ D.k ∧ D.k ≤ 6 ∧ ∀ i, (D.chain i).most 23 / 2 ^ 23 < 2 ^ D.k ∧ ((D.chain i).most 10 + 1024) / 2 ^ 10 ≤ 19
  cover : ∀ P : Part, P.width * P.height = 8 * (D.lay P).size
  times : D.times.Ok
  computes : D.Computes
variable {D}
/-- The premises on an order: its code hides its rows from `f` holders, it fits the bound on indices, and it names each part once. -/
structure Order.Ok (y : D.Order) : Prop where
  hides : (⟨D.E, y.dealer⟩ : Code _ _ _).Hides q D.base.f ∧ (⟨D.E, y.dealer⟩ : Code _ _ _).Hides 1021 D.base.f
  fits : D.Fits y.r ∧ 1536 * y.r.gates ≤ D.n ∧ (∀ P, made y.r P ≤ D.n) ∧ 0 < D.n
  once : ∀ k, (Protocol.partsOf y.r k).Nodup
variable (D)
/-- A way to read the order of a program. The remarks on its cost in `Prep.Statement.Program` hold here too. -/
structure Picker where
  get : D.setting.Program → Option D.Order
  ok : ∀ P y, get P = some y → y.Ok ∧ program y = P
variable {D} in
/-- Programs read as batches. A carried part takes its coefficients from the attempt that names it, as numbers in `[0, q)`. The value
of a sharing is that of its output, whatever the slot. -/
def Picker.reading (π : D.Picker) : Reading D.setting N where
  req P := (π.get P).elim ⟨∅, none, 0, 0, 0, []⟩ (·.r)
  kept P car x t := (π.get P).elim 0 fun y => D.at' (fun a => (D.toQ.symm (car .large (a, ⟨t, by omega⟩))).val)
    ((Protocol.partsOf y.r .kept).idxOf x)
  fresh P car x t := (π.get P).elim 0 fun y => D.at' (fun a => (D.toQ.symm (car .large (a, ⟨768 + t, by omega⟩))).val)
    ((Protocol.partsOf y.r .fresh).idxOf x)
  wire _ w s x := (D.kind s).up (D.value w s x.1)
  gives P e := (π.get P).elim (fun _ _ => False) fun y => (seen y e).Gives D.batch 0 y.r

/-- **Sharings.** An output that the request makes goes out in its ring, in the slots that the order names. Each sharing has the output and its slot in its address, and all
sharings of an output come from one wire, so they hold one value. -/
def Sharings : Prop := ∀ (N : ℕ) (D : Design N) (y : D.Order) s x t, let P := program y
  (P.out s (x, t) ≠ none ↔ y.slots.holds x t ∧ outWire y s x ≠ none) ∧
  ∀ u ∈ P.out s (x, t), u.tag = some x ∧ u.wire.slot = t ∧ ∀ t', ∀ u' ∈ P.out s (x, t'), SameWire P u.wire u'.wire
/-- **A request carries a sharing only from the slot in which it was made** (L2). Let the addresses under the digest that a request names
for a carried wire be those of the outputs of an order. If a party takes the request, then this order makes the part at the address,
and gives it out in the slot of the address. -/
def Carried : Prop := ∀ (N : ℕ) (D : Design N) (y : D.Order) (z : D.setting.Request) i salt x address t s c a,
  z.Fits i salt x address t → z.prog.reads s c = some a →
  (∀ o b, address (z.source s c).1 s o = some b → ∃ u, (program y).out s o = some u ∧ u.tag = some b.tag ∧ u.wire.slot = b.slot) →
  Makes y.r a.tag ∧ y.slots.holds a.tag a.slot
end ExactSeeds.SlotBatch.Prep.Design
