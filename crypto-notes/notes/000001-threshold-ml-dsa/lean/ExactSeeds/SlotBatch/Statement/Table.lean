import ExactSeeds.SlotBatch.Statement.Matching
import ExactSeeds.Statement.RoundsViewsRuns
import ExactSeeds.Prep.Statement.Sized
/-! # The layout of Table 1, and circuits that keep to it

The claims of `Statement.Matching` hold under each layout. This file writes the layout of Table 1 of proofs/exact-on-slots.md. The rule
of a profile gives each part a slot for its bits, each test slot a slot for its wires modulo `p`, and each group of lines one slot. Gates
read bits of their own slot only, so an entered or kept bit needs one sharing, but for the digits of `w₁` under a packed Top. An order may
give outputs out in further slots. A request gives each attempt a slot for its
residues. Coins, whole inputs of the link and masks of levels stand in the first slot by the code of the engine.

The six uses of digits share the stocks, one for each pair of slots, and each place of a digit keeps the powers that its use needs, as in
the batch that Table 3 prices. The circuits of `Sized` keep all their nodes in each request. A group of digit lines may hold
residues for several slots, where proofs/exact-on-slots.md takes whole groups for each pair.

The row on the key stands in `Statement.Met`. A second sharing of `A_j`, `B_j` and `λ_j` is allowed by the slots of an order and is not written here.

The claims say that forms lie in the slot of their mask and carried wires in the slot of their address, that bits and powers are read
in their own slot only, that circuits of the size of `Prep.Statement.Sized` keep to the rule, and how many lines a stock needs. These
margins are for `2⁻⁷⁰` in each stock. The script code/calc/variants/exact_slots_costs.py prices smaller margins, under which parts stay short more often, and no claim covers
them. That patterns divide places evenly, and that bundles are full, bears on cost only and is no part of the definition. Bytes and
work are not counted. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Design
open Classical Finset Batch Lines
open Common hiding shown
open ExactSeeds.Prep.Sizes (carries sorting schedule)
open scoped BigOperators

variable {N : ℕ} (D : Design N)

/-! ## The rule of a profile -/

/-- The slot `s_b` of the bits of each part, the slot `s_p(j)` of each test slot, the slot of the bits of each group of lines, the slot of the
residue of each digit line, and the patterns that spread `w₁` if Top is packed, and `x` and `y` if Low and Release are. -/
structure Pattern where
  part : BatchReq N → Part → ℕ → D.base.σ
  test : BatchReq N → Part → ℕ → ℕ → D.base.σ
  group : BatchReq N → Stock → ℕ → D.base.σ
  digit : BatchReq N → Use → ℕ → D.base.σ
  top : Option (ℕ → Fin 4 → D.base.σ)
  spread : Option ((ℕ → D.base.σ) × (ℕ → D.base.σ))
namespace Pattern
variable {D} (Λ : D.Pattern)
/-- The slot of the bits of a line is that of its group. -/
def line (r : BatchReq N) (s : Stock) (l : ℕ) : D.base.σ := Λ.group r s (D.spot r s l / D.M)
/-- *Drops.* Lines of nonces fill the parts of their own slot in order, and digits fill the test slots with their own pair of slots. The
lines of a rounding or a mask lie in the slot of their part. -/
structure Drops : Prop where
  nonces : ∀ r, (D.fill r).get = byStock (coefficients r) (fun x => Λ.part r x.1 x.2.1) (Λ.line r .nonce)
  digits : ∀ r, (D.seat r).get = byStock (seats r fun P => (D.lay P).slots) (fun x => (Λ.part r x.1.1 x.2.1, Λ.test r x.1.1 x.2.1 x.2.2))
    fun m => (Λ.line r (.digit (joint m).1) (joint m).2, Λ.digit r (joint m).1 (joint m).2)
  rounds : ∀ r, ∀ l < D.count r .round, Λ.line r .round l = Λ.part r .low (l / 1536)
  masks : ∀ r P, ∀ l < D.count r (.mask P), Λ.line r (.mask P) l = Λ.part r P (l / (D.lay P).slots)
/-- The slot of an opening in bits, and of an output in bits. -/
def opening (r : BatchReq N) : Opening D.n → D.base.σ
  | .top l _ => Λ.line r .nonce l
  | .high u l _ => Λ.line r (.digit u) l
  | .mid u l _ | .theta u l _ => Λ.part r u.1 (l / (D.lay u.1).slots)
def output (r : BatchReq N) : Out D.n → D.base.σ
  | .w1 l _ => Λ.part r .low (l / 1536)
  | .table P l .. | .lam P l => Λ.part r P (l / (D.lay P).slots)
  | _ => D.base.base
/-- The sum reads entered bits and nodes of slot `s` only, where `node` gives the slots of nodes. -/
def Only (node : D.Node → D.base.σ) (r : BatchReq N) (s : D.base.σ) (x : Lin (In D.n D.ι ⊕ D.Node)) : Prop :=
  ∀ o a, x.coef o a ≠ 0 → a.elim (fun i => Λ.group r i.1.1 i.1.2.1) node = s
/-- *Gates read each other in one slot,* and each digit of `w₁` is one kept place, so that a second sharing needs one mask. -/
structure Keeps (node : BatchReq N → D.Node → D.base.σ) : Prop where
  nodes : ∀ r x, (∀ t ∈ D.prods r x, Λ.Only (node r) r (node r x) t.1 ∧ Λ.Only (node r) r (node r x) t.2) ∧
    Λ.Only (node r) r (node r x) (D.lin r x)
  opens : ∀ r x, Λ.Only (node r) r (Λ.opening r x) (D.opens r x)
  gives : ∀ r x, Λ.Only (node r) r (Λ.output r x) (D.gives r x)
  digits : ∀ r l e o o' a a', (D.gives r (.w1 l e)).coef o a ≠ 0 → (D.gives r (.w1 l e)).coef o' a' ≠ 0 → a = a' ∧ a.isRight
end Pattern

/-! ## The slots of a request -/

variable {D}
/-- **Table 1.** The slot `s_r` of attempt `a` is `y.slots.carried a`. The side of the tie of a column may stand in any slot. -/
structure Order.Table (y : D.Order) (Λ : D.Pattern) (node : D.Node → D.base.σ) : Prop where
  entered : ∀ x, y.slots.place (.enter x) = Λ.group y.r x.1.1 x.1.2.1 ∧ y.slots.number (.inl x.1) = Λ.group y.r x.1.1 x.1.2.1
  bits : (∀ x, y.slots.place (.node x) = node x) ∧ ∀ x, y.slots.place (.opens x) = Λ.opening y.r x
  /-- The differences of an attempt stand in `s_r`, where they read its carried parts, and its new parts go out in `s_r`. -/
  residues : ∀ a : Fin D.n, ∀ p ∈ y.r.attempts[a.val]?, (∀ l : Fin D.n, l / 1536 = a.val → y.slots.place (.diff l) = y.slots.carried a) ∧
    ∀ (fresh : Bool) (i : Fin D.n) t, (if fresh then p.2 else p.1) = (0, i.val) → y.slots.holds (.part fresh i t) (y.slots.carried a)
  /-- A part that is made ahead goes out whole in one slot. -/
  ahead : ∀ fresh i, ∃ s, ∀ t, y.slots.holds (.part fresh i t) s
  digits : ∀ u (l : Fin D.n), let s := Λ.test y.r u.1 (l / (D.lay u.1).slots) (l % (D.lay u.1).slots)
    (∀ e, y.slots.place (.power u l e) = s) ∧ ∀ k, y.slots.holds (.vector u l k) s
  masks : ∀ P l, (∃ s, y.slots.holds (.zeta P l) s) ∧ y.slots.holds (.lam P l) (Λ.output y.r (.lam P l)) ∧
    ∀ b k, y.slots.holds (.table P l b k) (Λ.output y.r (.table P l b k))
  tops : ∀ l e, y.slots.holds (.w1 l e) (Λ.output y.r (.w1 l e)) ∧ ∀ z ∈ Λ.top, y.slots.holds (.w1 l e) (z (l % 1536) e)
  /-- A place of a gate has its sum, its tie and its output in one slot. -/
  gates : ∀ l, y.slots.tie (.inr l) = y.slots.place (.sum l) ∧ y.slots.holds (.gate l) (y.slots.place (.sum l))
  /-- Under packed Low and Release, `x`, the gate and `y` go out spread. -/
  spread : ∀ z ∈ Λ.spread, (∀ l, y.slots.holds (.scaled l) (z.1 (l % 1536)) ∧ y.slots.holds (.gate l) (z.1 (l % 1536))) ∧
    ∀ (fresh : Bool) i t, y.slots.holds (.part fresh i t) (z.2 (if fresh then 768 + t else t))
  /-- All kept and open places are packed. -/
  packed : ∀ p, (program y).Checked p → y.frame.bundle p ≠ none

/-! ## Sizes -/

variable (D) (Λ : D.Pattern) (b : Stock → ℕ)
/-- The bounds on `Q`, as in the premises on a design. -/
def Narrow : Prop := 2 ≤ D.k ∧ D.k ≤ 6 ∧ ∀ i, (D.chain i).most 23 / 2 ^ 23 < 2 ^ D.k ∧ ((D.chain i).most 10 + 1024) / 2 ^ 10 ≤ 19
/-- Each request that fits the bound on indices has at most `b s` lines in stock `s`. -/
def Within : Prop := ∀ r, D.Fits r → ∀ s, D.count r s ≤ b s
variable {D}
/-- The slots of parts and groups and the positions of lines are the same for all requests. -/
def Pattern.Steady : Prop := ∀ r r', Λ.part r = Λ.part r' ∧ Λ.group r = Λ.group r' ∧ D.spot r = D.spot r'
/-- The size of the program in slot `s`, counted as in `Prep.Statement.Sized` over the groups, lines and parts of this slot. The rounding keeps
the four digits of `w₁` in place of `z` and three borrows. The count has slack: the summand of degree one in a digit counts as a product. -/
def Pattern.size (r : BatchReq N) (s : D.base.σ) : ℕ × ℕ :=
  let lines (c : Stock) := {l ∈ range (b c) | Λ.line r c l = s}
  ∑ c : Stock, #((lines c).image fun l => D.spot r c l / D.M) • (carries D.chain c.width, carries D.chain c.width) +
    #(lines .nonce) • (20, 20) + ∑ u, #(lines (.digit u)) • (15, 15) +
    ∑ P, #{i ∈ range (b (.mask P) / (D.lay P).slots) | Λ.part r P i = s} •
      ((P.width * P.height) • (if P = .low then (40, 46) else (9, 9)) + sorting (D.lay P) + (D.lay P).slots • (106, 106))
variable (D) in
/-- The longest sorting. -/
def sortRounds : ℕ := univ.sup fun P => ExactSeeds.Prep.Sizes.sortRounds (D.lay P)
/-- Some straight-line program computes the forms on this schedule and keeps to the rule, with at most `(c s).1` nodes and `(c s).2` products
in slot `s`. Each request keeps all its nodes. -/
def Pattern.Built (T : Times) (c : D.base.σ → ℕ × ℕ) : Prop :=
  ∃ (Node : Type) (_ : Fintype Node) (round : Node → ℕ), ∃ prods lin opens gives, ∃ node : Node → D.base.σ,
  let D' : Design N := { D with
    times := T, Node := Node, nodes := inferInstance, round := round, keeps := fun _ _ => True, prods := prods, lin := lin, opens := opens
    gives := gives }
  T.Ok ∧ T.tied + 4 ≤ T.depth ∧ (∀ x, 1 ≤ round x ∧ round x ≤ T.depth) ∧ D'.Computes ∧
  Pattern.Keeps (D := D') ⟨Λ.part, Λ.test, Λ.group, Λ.digit, Λ.top, Λ.spread⟩ (fun _ => node) ∧
  ∀ s, #{x | node x = s} ≤ (c s).1 ∧ ∀ r, ∑ x with node x = s, (prods r x).length ≤ (c s).2

/-! ## The claims -/

/-- **Table 1 meets (L1) and the tests on slots.** Each kept or open place has its form in the slot of its mask, and each wire reads carried
parts in the slot of their address. The part on masks holds for each order, by the definition of `laid`. -/
def InSlots : Prop := ∀ (N : ℕ) (D : Design N) (y : D.Order) (Λ : D.Pattern) (node : D.Node → D.base.σ), y.Table Λ node →
  (∀ p ∈ y.r.attempts, p.1.2 < D.n ∧ p.2.2 < D.n) →
  let P := program y
  (∀ p, match P.role p with
    | .kept _ φ | .opened _ φ _ => φ.All fun w => w.slot = P.maskSlot p ∧ P.Placed False w
    | .sum _ _ ws _ _ => ∀ w ∈ ws, P.Placed False w
    | _ => True) ∧
  (∀ j l i, P.Placed False (P.bit j l i)) ∧ (∀ ι, P.Placed False (P.side ι)) ∧ ∀ s o, ∀ u ∈ P.out s o, P.Placed False u.wire
/-- **One sharing serves.** A node or an opening reads entered bits and nodes of its own slot only, and an output in bits reads those of the
slot of its part. A part takes lines of its own slot, and
a test slot takes a digit whose bits lie in the slot of its part, and its powers stand in the slot that the rule gives the residue of this line. -/
def OneSharing : Prop := ∀ (N : ℕ) (D : Design N) (y : D.Order) (Λ : D.Pattern) (node : BatchReq N → D.Node → D.base.σ),
  Λ.Drops → Λ.Keeps node → y.Table Λ (node y.r) →
  let Reads (p : Place D.n D.ι D.Node) (x : Lin (In D.n D.ι ⊕ D.Node)) :=
    ∀ o a, x.coef o a ≠ 0 → y.slots.place (a.elim .enter .node) = y.slots.place p
  (∀ x, (∀ t ∈ D.prods y.r x, Reads (.node x) t.1 ∧ Reads (.node x) t.2) ∧ Reads (.node x) (D.lin y.r x)) ∧
  (∀ x, Reads (.opens x) (D.opens y.r x)) ∧
  (∀ x o a, (D.gives y.r x).coef o a ≠ 0 → y.slots.place (a.elim .enter .node) = Λ.output y.r x) ∧
  (∀ top P i t l, lineAt D.batch y.r top P i t = some l → Λ.line y.r .nonce l = Λ.part y.r P i) ∧
  ∀ shown u (p : Fin D.n) l, digitAt D.batch y.r shown u (p / (D.lay u.1).slots) (p % (D.lay u.1).slots) = some l →
    Λ.line y.r (.digit l.1) l.2 = Λ.part y.r u.1 (p / (D.lay u.1).slots) ∧ ∀ e, y.slots.place (.power u p e) = Λ.digit y.r l.1 l.2
/-- **Circuits of the stated size keep to the rule,** for each setting, code within the bounds on `Q`, sorting, count of lines and rule that is
the same for all requests, in the rounds of `Prep.Statement.Sized`. -/
def Sized : Prop := ∀ (N : ℕ) (D : Design N) (Λ : D.Pattern) (b : Stock → ℕ) (r : BatchReq N), D.Narrow → D.Within b → Λ.Drops →
  Λ.Steady → Λ.Built (schedule D.k D.sortRounds) (Λ.size b r)
/-- **Stocks with a margin give output.** Let each new part that an attempt names be made. Let each stock of nonce lines and each stock of
digit lines cover its places as the stocks of `Statement.RoundsViewsRuns` do. Then all parts and attempts give output, but for `2⁻⁷⁰` for each
stock. -/
def Stocked : Prop := ∀ (N : ℕ) (D : Design N) (Λ : D.Pattern) (r : BatchReq N), D.batch.Sound → Λ.Drops →
  (∀ p ∈ r.attempts, (p.1.1 = 0 → p.1.2 < r.kept) ∧ (p.2.1 = 0 → p.2.2 < r.fresh)) →
  (∀ s, ExactSeeds.Batch.Covers [(1196, 92), (1162, 214), (1151, 456)] #{l ∈ range (D.lines r) | Λ.line r .nonce l = s}
    ((coefficients r).filter fun x => Λ.part r x.1 x.2.1 = s).length) →
  (∀ s s', ExactSeeds.Batch.Covers [(1315, 21), (1168, 31), (1112, 50)]
    (∑ u, #{l ∈ range (D.digits r u) | Λ.line r (.digit u) l = s ∧ Λ.digit r u l = s'})
    ((seats r fun P => (D.lay P).slots).filter fun x => Λ.part r x.1.1 x.2.1 = s ∧ Λ.test r x.1.1 x.2.1 x.2.2 = s').length) →
  let κ : ℕ := Fintype.card D.base.σ
  mean (openings D.batch r) (fun o => ind (¬ ∀ P, ∀ i < made r P, o.Gives D.batch 0 r P i)) ≤ (κ + κ ^ 2 : ℕ) / 2 ^ 70
end ExactSeeds.SlotBatch.Prep.Design
