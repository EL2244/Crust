import ExactSeeds.Prep.Statement.KeyHonest
import ExactSeeds.Prep.Witness.KeyFrame
import ExactSeeds.Prep.Witness.KeyTests
import ExactSeeds.Prep.Proof.KeyExists
import ExactSeeds.Witness.LinesChains
import ExactSeeds.Witness.LinesHidden
import ExactSeeds.Proof.LinesRankCodes
import SeedEngine.Witness.ProgramPaired
import SeedEngine.Proof.HonestFigures
/-! # Key generation among nine holders with four corrupt

The setting has the moduli `q` and 1021 at the sizes of the engine's figures, and the code is the circulant one among nine holders,
with 350 groups of lines. Each list of salts names the same program. The straight-line program is any one that computes the folds,
with levels of eight that hold its rows and products. For the truth table 193,201 levels suffice. -/
noncomputable section
namespace ExactSeeds.Prep.Key.Nine
open Classical Finset Function KeyBatch Lines Key.Design Framed
open Common (Mat Rho q)
open SeedEngine.Witness (Sizes Digest)
open scoped BigOperators

/-- The premises of the claims on the engine at the sizes with two moduli, and a request that parses. -/
structure Premises (D : Design) (π : D.Picker) (X : D.setting.Profile) : Prop where
  ok : D.Ok
  serves : π.Serves X
  parses : ∃ x, X.parse x ≠ none
  paired : D.setting.Paired 256
  rings : D.setting.Rings 256 X.used
/-- All requests name the program of the order `y`, in which each holder deals a column and is a target. The plan `p` fits. -/
structure Among (D : Design) (π : D.Picker) (X : D.setting.Profile) (y : D.Order) (p : D.setting.Plan) : Prop
    extends Premises D π X where
  width : X.width = 9
  used : X.used = univ
  three : Fintype.card D.setting.Rg = 3
  onto : Surjective y.dealer
  get : π.get (program y) = some y
  only : ∀ x z, X.parse x = some z → z.prog = program y
  last : (program y).last ≤ D.times.depth + D.base.top + 1
  levels : ∀ c, ((program y).blocks c).length = D.base.top
  plan : p.prog = program y
  fits : p.Fits X
  honest : ∀ j, p.Honest j ↔ j ∉ D.base.corrupt
/-- The picker that knows one order. -/
def only {D : Design} (y : D.Order)
    (h : (⟨D.E, y.dealer⟩ : Code _ _ _).Hides q D.base.f ∧ (⟨D.E, y.dealer⟩ : Code _ _ _).Hides 1021 D.base.f) : D.Picker where
  get P := if P = program y then some y else none
  ok P y' e := by
    split_ifs at e with a
    cases e
    exact ⟨a.symm, h⟩

/-- The columns of the code. -/
abbrev Cols := Option (Fin 1) × ZMod 9
/-- Holders 0 to 3 are corrupt. -/
@[reducible] def sizes : Sizes := ⟨9, 4, by decide, by decide, by decide, {0, 1, 2, 3}, ⟨{0, 1, 2, 3}, by decide⟩, Subset.rfl⟩
instance : (SeedEngine.Witness.Paired.G sizes).Chosen := ⟨sizes.plus⟩
/-- The design before its rounds and its straight-line program, with trees of 19 layers. -/
@[reducible] def bare (expandA : Rho → Mat) (c g : ℕ) : Design where
  base := { SeedEngine.Witness.Paired.G sizes with deep := 19, B := Unit, right := inferInstance }
  chosen := ⟨sizes.plus⟩
  large := true
  small := false
  toQ := ZMod.ringEquivCongr rfl
  toP := ZMod.ringEquivCongr rfl
  expandA := expandA
  c := c
  g := g
  M := 9
  n := 350
  ι := Cols
  Node := Empty
  E := code9.E
  chain := ExactSeeds.Witness.chain9
  takes := ExactSeeds.Witness.firstPart 9 1
  times := ⟨0, 0, 0, 0, 0, 0⟩
  round := Empty.elim
  prods := Empty.elim
  lin := Empty.elim
  opens _ := ⟨0, 0⟩
theorem card_in : Fintype.card (In 350 Cols) = 289800 := by
  have : Fintype.card Family = 2 := rfl
  simp only [Fintype.card_prod, Fintype.card_fin, this, Fintype.card_option, ZMod.card]
theorem card_rings : Fintype.card (SeedEngine.Ring3 Bool Empty) = 3 := by
  rw [Fintype.card_congr (proxy_equiv% SeedEngine.Ring3 Bool Empty).symm]
  simp
/-- Numbers write the elements of a finite type. -/
theorem exists_code (α : Type) [Finite α] : ∃ (read : ℕ → Option α) (write : α → ℕ), ∀ m, read (write m) = some m :=
  let ⟨e⟩ := nonempty_encodable α
  ⟨e.decode, e.encode, e.encodek⟩

section Program
variable (expandA : Rho → Mat) (c g : ℕ) (T : Times) (Node : Type) [Fintype Node] (round : Node → ℕ)
  (prods : Node → List (Lin c g (In 350 Cols ⊕ Node) × Lin c g (In 350 Cols ⊕ Node))) (lin : Node → Lin c g (In 350 Cols ⊕ Node))
  (opens : Opening g → Lin c g (In 350 Cols ⊕ Node))
/-- The design with rounds and a straight-line program. -/
@[reducible] def filled : Design := { bare expandA c g with
  times := T, Node := Node, nodes := inferInstance, round := round, prods := prods, lin := lin, opens := opens }
theorem rowBound_filled : rowBound (filled expandA c g T Node round prods lin opens) =
    289800 + Fintype.card Node + (51 * g + 2 * c + 1794) + 1719 :=
  congrArg₂ (· + Fintype.card Node + (51 * g + 2 * c + 1794) + ·) card_in
    (by decide : Fintype.card (Fin 9) * (SeedEngine.parts 19 + 1) = 1719)
variable {expandA c g T Node round prods lin opens}
/-- **A design among nine holders meets the premises,** for each function in place of ExpandA, each number of cubes, up to 630 groups of
coefficients, each straight-line program that computes the folds, and levels that hold its rows and products. -/
theorem nine (hg : g ≤ 630) (times : T.Ok) (late : T.tied + 4 ≤ T.depth) (rounds : ∀ x, 1 ≤ round x ∧ round x ≤ T.depth)
    (computes : (filled expandA c g T Node round prods lin opens).Computes) {top : ℕ}
    (room : Fintype.card Node + ∑ x, (prods x).length + (51 * g + 2 * c + 293313) < 8 ^ top) :
    ∃ a π X y p, Among (widen (filled expandA c g T Node round prods lin opens) top a) π X y p := by
  let D₀ : Design := filled expandA c g T Node round prods lin opens
  have ok : D₀.Ok := let s := SeedEngine.Witness.Paired.ok sizes
    { setting := @SeedEngine.Setting.Ok.mk _ (_) s.one s.within s.field s.char s.order s.pointE s.slotE s.pointQ s.slotQ s.free s.sizes
      rows i := (ExactSeeds.Witness.chain9_forms i).1
      unit F := by cases F <;> exact @ExactSeeds.Witness.circulant_part 9 1 _ _ _ _ _ (_)
      most i := ⟨(ExactSeeds.Witness.chain9_forms i).2.1.trans_le (by decide : 4 ≤ 126),
        (Nat.div_le_div_right (Nat.add_le_add_left (by decide : 15 ≤ 1024) _)).trans (ExactSeeds.Witness.chain9_forms i).2.2⟩
      fits := show g * 5 ≤ 9 * 350 by omega, times := times, computes := computes }
  have nums : Fintype.card D₀.setting.Num = 12600 := (card_num _).trans (by decide : 2 * (350 * Fintype.card Cols) = 12600)
  have R := roomy ok (by decide : 2 * 4 + 1 ≤ Fintype.card (Fin 9)) late rounds (nums.trans_le (by decide)) (by
    rw [card_leaf, nums]
    let a := SeedEngine.Witness.both.modulus
    exact (by decide : 12600 * 23 + (∑ b : Bool, (a b).sums * (a b).nbits + ∑ b : Bool, (a b).sums * (a b).kbits) ≤ 2 ^ 19))
    (top := top) (by
      rw [rowBound_filled]
      exact lt_of_eq_of_lt (show _ + ∑ x, (prods x).length = _ by omega) room)
  let D := widen D₀ top (rowBound D₀)
  let y := framed R fun d => d.2
  obtain ⟨read, write, back⟩ := exists_code D.setting.Msg
  let X : D.setting.Profile :=
    { parse x := some ⟨program y, x, fun _ c => c.elim⟩, read _ _ := read, used := univ, rowed := univ, width := 9 }
  let p : D.setting.Plan :=
    { prog := program y, known := Classical.arbitrary _, lasting := fun _ l => l.elim, priv := fun _ => (), salt := Classical.arbitrary _
      name := id, source := fun _ c => c.elim, first := fun _ _ => (), entry := fun _ _ _ => (), rule := fun _ _ _ => 0
      write := fun _ => write, lead := (0 : Fin 9) }
  have get : (only y ExactSeeds.Proof.rank9).get (program y) = some y := if_pos rfl
  refine ⟨_, only y ExactSeeds.Proof.rank9, X, y, p, ⟨widen_ok ok _ _, ⟨(by decide : 2 ≤ 9), ⟨.two, mem_univ _⟩, Subset.rfl,
    fun x z e => ?_⟩, ⟨0, Option.some_ne_none _⟩, let p := SeedEngine.Witness.Paired.paired sizes; ⟨p.two, p.odd, p.star, p.digest, p.mac⟩,
    .inl rfl, fun r => r.elim⟩, rfl, rfl, card_rings, fun j => ⟨(none, j), rfl⟩, get, fun x z e => by cases e; rfl, framed_last R _,
    fun _ => List.length_replicate, rfl, ⟨fun _ _ => rfl, fun _ c => c.elim, fun _ _ => trivial, fun _ l => l.elim, fun _ l => l.elim,
    fun r m _ _ _ => back m, nofun⟩, fun j => and_iff_right (mem_univ _)⟩
  cases e
  exact ⟨(SeedEngine.Witness.Exact.fields_le (G := D.setting) _ fun _ c => c.elim).trans_eq (Fintype.card_fin 9),
    get.trans_ne (Option.some_ne_none _), framed_shape R _ rfl rfl, framed_separates R _⟩
end Program

/-! ## The truth table -/

theorem card_cell {n : ℕ} {ι : Type} [Fintype ι] :
    Fintype.card (Table.Cell n ι) = 2 ^ Fintype.card (In n ι) * 2 ^ Fintype.card (In n ι) := by
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, ZMod.card]
theorem table_room {n : ℕ} {ι : Type} [Fintype ι] {c g a e : ℕ} (h : 20 ≤ Fintype.card (In n ι)) (ha : a ≤ 2 ^ 20)
    (he : 2 * Fintype.card (In n ι) + 2 ≤ 3 * e) :
    Fintype.card (Table.Cell n ι) + ∑ x : Table.Cell n ι, (x.prods (c := c) (g := g)).length + a < 8 ^ e := by
  have one : ∑ x : Table.Cell n ι, (x.prods (c := c) (g := g)).length ≤ Fintype.card (Table.Cell n ι) :=
    (sum_le_card_nsmul _ _ 1 fun x _ => by unfold Table.Cell.prods; split_ifs <;> simp).trans (by simp)
  rw [card_cell] at one ⊢
  generalize Fintype.card (In n ι) = m at *
  have b : 2 ^ 20 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h
  have c : 2 ^ (2 * m + 2) ≤ 8 ^ e := by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) he
  have d : 2 ^ (2 * m + 2) = 4 * (2 ^ m * 2 ^ m) := by ring
  generalize 2 ^ m = X at *
  nlinarith
/-- **The truth table among nine holders meets the premises with under `2^19` rounds,** for up to 6,308 cubes and 630 groups. -/
theorem tabled (expandA : Rho → Mat) {c g : ℕ} (hc : c ≤ 6308) (hg : g ≤ 630) : ∃ (D : Design) (π : _) (X : _) (y : _) (p : _),
    Among D π X y p ∧ D.expandA = expandA ∧ D.c = c ∧ D.g = g ∧ Fintype.card D.base.H = 9 ∧ D.base.f = 4 ∧ #D.base.corrupt = 4 ∧
    0 < D.n ∧ D.base.deep = 19 ∧ D.times.depth + D.base.top + 1 < 2 ^ 19 := by
  obtain ⟨top, e⟩ : ∃ top, top = 193201 := ⟨_, rfl⟩
  let D := Table.tabled (bare expandA c g)
  have room (D : Design) {a e} := table_room (n := D.n) (ι := D.ι) (c := D.c) (g := D.g) (a := a) (e := e)
  obtain ⟨a, π, X, y, p, h⟩ := @nine expandA c g D.times D.Node D.nodes D.round D.prods D.lin D.opens hg (Table.schedule_ok _).1
    (Table.schedule_ok _).2 (Table.tabled_round _) (Table.tabled_computes (bare expandA c g)) top
    (room (bare expandA c g) (card_in.ge.trans' (by decide)) (by omega) ((congrArg (2 * · + 2) card_in).trans_le (by omega)))
  refine ⟨_, π, X, y, p, h, rfl, rfl, rfl, Fintype.card_fin 9, rfl, (by decide : #({0, 1, 2, 3} : Finset (Fin 9)) = 4),
    (by decide : 0 < 350), rfl, ?_⟩
  change Fintype.card (In 350 Cols) + 9 + top + 1 < _
  rw [card_in]
  omega
end ExactSeeds.Prep.Key.Nine
