import ExactSeeds.Joined.Witness.Setup
import ExactSeeds.Prep.Witness.KeySized
/-! # Key generation among nine holders, for each corrupt set, on circuits of small size

The circuit is chosen among all programs of the stated size, and its wiring is not written. Ties modulo 1021 take quotients of 43 bits. -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Keygen
open Classical Finset Function
open Common (Mat Rho q)
open Prep.Key Prep.Key.Design Prep.Key.Framed
open Prep.Key.Nine (Cols only card_in)
open SeedEngine (Setting)
open scoped BigOperators

variable (κ : Prep.Witness.Key) (expandA : Rho → Mat)
/-- The design before its rounds and its straight-line program, with trees of 19 layers. -/
@[reducible] def bare : Design :=
  { Nine.bare expandA 6308 630 with
    base := { SeedEngine.Witness.Paired.G κ.sizes with deep := 19, B := Unit, right := inferInstance }
    chosen := ⟨κ.plus⟩, large := true, small := false, toQ := ZMod.ringEquivCongr rfl, toP := ZMod.ringEquivCongr rfl
    round := Empty.elim, prods := Empty.elim, lin := Empty.elim, opens := fun _ => ⟨0, 0⟩ }
theorem most (i : ZMod 9) : ((ExactSeeds.Witness.chain9 i).most 10 + 15) / 2 ^ 10 ≤ 19 :=
  (Nat.div_le_div_right (Nat.add_le_add_left (by decide : 15 ≤ 1024) _)).trans (ExactSeeds.Witness.chain9_forms i).2.2
/-- A straight-line program with its claims. -/
structure Circuit where
  Node : Type
  nodes : Fintype Node
  round : Node → ℕ
  prods : Node → List (Lin 6308 630 (In 350 Cols ⊕ Node) × Lin 6308 630 (In 350 Cols ⊕ Node))
  lin : Node → Lin 6308 630 (In 350 Cols ⊕ Node)
  opens : Opening 630 → Lin 6308 630 (In 350 Cols ⊕ Node)
  times : schedule.Ok ∧ schedule.tied + 4 ≤ schedule.depth
  rounds : ∀ x, 1 ≤ round x ∧ round x ≤ schedule.depth
  computes : Computes { bare κ expandA with
    times := schedule, Node := Node, nodes := nodes, round := round, prods := prods, lin := lin, opens := opens }
  small : Fintype.card Node ≤ 253260 ∧ ∑ x, (prods x).length ≤ 253260
attribute [instance] Circuit.nodes
@[irreducible] def circuit : Circuit κ expandA := Classical.choice <| by
  obtain ⟨Node, i, round, prods, lin, opens, times, late, rounds, computes, small⟩ := Gated.sized (bare κ expandA) most
  rw [show (bare κ expandA).size = 253260 from Nine.size_bare expandA] at small
  exact ⟨⟨Node, i, round, prods, lin, opens, ⟨times, late⟩, rounds, computes, small⟩⟩
/-- The design with its rounds and its straight-line program. -/
@[reducible] def filled : Design :=
  { bare κ expandA with
    times := schedule, Node := (circuit κ expandA).Node, nodes := (circuit κ expandA).nodes, round := (circuit κ expandA).round
    prods := (circuit κ expandA).prods, lin := (circuit κ expandA).lin, opens := (circuit κ expandA).opens }
theorem filled_ok : (filled κ expandA).Ok :=
  let s := SeedEngine.Witness.Paired.ok κ.sizes
  { setting := @SeedEngine.Setting.Ok.mk _ (_) s.one s.within s.field s.char s.order s.pointE s.slotE s.pointQ s.slotQ s.free s.sizes
    rows i := (ExactSeeds.Witness.chain9_forms i).1
    unit F := by cases F <;> exact @ExactSeeds.Witness.circulant_part 9 1 _ _ _ _ _ (_)
    most i := ⟨(ExactSeeds.Witness.chain9_forms i).2.1.trans_le (by decide : 4 ≤ 126), most i⟩
    fits := (by decide : 630 * 5 ≤ 9 * 350), times := (circuit κ expandA).times.1, computes := (circuit κ expandA).computes }
/-- The design, with seven levels of eight and a weight for each row. -/
@[reducible] def design : Design := widen (filled κ expandA) 7 (rowBound (filled κ expandA))
theorem design_ok : (design κ expandA).Ok := widen_ok (filled_ok κ expandA) _ _
theorem roomy : Roomy (design κ expandA) := by
  have nums : Fintype.card (filled κ expandA).setting.Num = 12600 :=
    (card_num _).trans (by decide : 2 * (350 * Fintype.card Cols) = 12600)
  have rows : rowBound (filled κ expandA) = 289800 + Fintype.card (circuit κ expandA).Node + (51 * 630 + 2 * 6308 + 1794) + 1719 :=
    congrArg₂ (· + Fintype.card (circuit κ expandA).Node + (51 * 630 + 2 * 6308 + 1794) + ·) card_in
      (by decide : Fintype.card (Fin 9) * (SeedEngine.parts 19 + 1) = 1719)
  obtain ⟨nodes, products⟩ := (circuit κ expandA).small
  refine Framed.roomy (filled_ok κ expandA) (by decide : 2 * 4 + 1 ≤ Fintype.card (Fin 9)) (circuit κ expandA).times.2
    (circuit κ expandA).rounds (nums.trans_le (by decide)) ?_ ?_
  · rw [card_leaf, nums]
    let a := SeedEngine.Witness.both.modulus
    exact (by decide : 12600 * 23 + (∑ b : Bool, (a b).sums * (a b).nbits + ∑ b : Bool, (a b).sums * (a b).kbits) ≤ 2 ^ 19)
  · rw [rows]
    exact (Nat.add_le_add_left products _).trans_lt (by omega)
theorem places_le : @Fintype.card _ (design κ expandA).setting.places ≤ 2 ^ 20 := by
  have a := card_place (c := 6308) (g := 630) (n := 350) (ι := Cols) (Node := (circuit κ expandA).Node)
  have b := (circuit κ expandA).small.1
  rw [card_in] at a
  exact a.trans (by omega)
/-- The order in which each holder deals a column. -/
def order : (design κ expandA).Order := framed (roomy κ expandA) fun d => d.2
/-- Each list of salts names the program of this order. -/
def profile : (design κ expandA).setting.Profile :=
  { parse x := some ⟨program (order κ expandA), x, fun _ c => c.elim⟩
    read _ _ i := if h : i < Fintype.card (design κ expandA).setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
    used := univ, rowed := univ, width := 9 }
def picker : (design κ expandA).Picker := only (order κ expandA) ExactSeeds.Proof.rank9
theorem picker_get : (picker κ expandA).get (program (order κ expandA)) = some (order κ expandA) := if_pos rfl
theorem shape : (program (order κ expandA)).Shape (profile κ expandA) := framed_shape _ _ rfl rfl
theorem flat : (program (order κ expandA)).span = (program (order κ expandA)).depth := by
  unfold Setting.Program.span
  rw [show (program (order κ expandA)).tail = 0 from rfl]
  exact Nat.add_zero _
theorem separates : (program (order κ expandA)).Separates := framed_separates _ _
theorem paired : (design κ expandA).setting.Paired 256 :=
  let p := SeedEngine.Witness.Paired.paired κ.sizes
  ⟨p.two, p.odd, p.star, p.digest, p.mac⟩
/-- A run has at most 78 rounds before Verdict. -/
theorem last_le : (program (order κ expandA)).last ≤ 78 := framed_last (roomy κ expandA) _
end ExactSeeds.Joined.Witness.Keygen
