import ExactSeeds.Joined.Witness.SuiteFrame
import ExactSeeds.Specified.Witness.Streams
/-! # Key generation among nine holders, with coins from streams

This is the design of `Joined.Witness.SuiteFrame`. Answers of the hash now hold pages, and the program reads its coins there. -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness
open Classical Finset Function
open Common (Mat Rho q)
open Prep.Key Prep.Key.Design Prep.Key.Framed
open Prep.Key.Nine (Cols only card_in)
open SeedEngine (Setting)
open Joined.Witness.Keygen (most)
open Joined.Witness.Blocks (card_rings card_sums)
open scoped BigOperators

/-- The program of an order with another way to read coins. -/
theorem key_reread {D : Design} (K : Codes D.setting) (y : D.Order) : program ⟨y.dealer, K.reread y.frame⟩ = K.reread (program y) := rfl

namespace Keygen
variable (κ : Prep.Witness.Key) (expandA : Rho → Mat)
/-- The design before its rounds and its straight-line program, with trees of 19 layers. -/
@[reducible] def bare : Design :=
  { Nine.bare expandA 6308 630 with
    base := { SeedEngine.Witness.Paired.G κ.sizes with
      deep := 19, B := Unit, right := inferInstance, Tail := Tail, tail := inferInstance, tail' := inferInstance }
    chosen := ⟨κ.plus⟩, large := true, small := false, toQ := ZMod.ringEquivCongr rfl, toP := ZMod.ringEquivCongr rfl
    round := Empty.elim, prods := Empty.elim, lin := Empty.elim, opens := fun _ => ⟨0, 0⟩ }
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
instance : (design κ expandA).setting.Chosen := ⟨κ.plus⟩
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
theorem rows_le : rowBound (filled κ expandA) ≤ 2 ^ 32 := by
  have rows : rowBound (filled κ expandA) = 289800 + Fintype.card (circuit κ expandA).Node + (51 * 630 + 2 * 6308 + 1794) + 1719 :=
    congrArg₂ (· + Fintype.card (circuit κ expandA).Node + (51 * 630 + 2 * 6308 + 1794) + ·) card_in
      (by decide : Fintype.card (Fin 9) * (SeedEngine.parts 19 + 1) = 1719)
  have := (circuit κ expandA).small.1
  omega
theorem ties_le (m) : Fintype.card ((design κ expandA).setting.Tie m) ≤ 2 ^ 32 :=
  (Fintype.card_subtype_le _).trans ((roomy κ expandA).nums.trans (by norm_num))
/-- The entries of coins. -/
def codes : Codes (design κ expandA).setting where
  ring | .two => twoCode | .odd m => oddCode m | .more r => r.elim
  res := residueCode
  star := .one .exponent (.refl _)
  home m := cond m 0 1
  join := .refl _
  entries := ⟨fun | .two => (by decide : Fintype.card Unit ≤ 26) | .odd m => odd_le m | .more r => r.elim, fun _ => Fintype.card_unit.le,
    Fintype.card_unit.le⟩
  sizes := ⟨card_rings, (Fintype.card_fin _).trans_le (rows_le κ expandA), Fintype.card_unit.le, card_sums, ties_le κ expandA⟩
/-- The order in which each holder deals a column. -/
def plain : (design κ expandA).Order := framed (roomy κ expandA) fun d => d.2
/-- Its frame names the rings of Verdict and reads its coins from the stream. -/
def order : (design κ expandA).Order := ⟨(plain κ expandA).dealer, (codes κ expandA).reread (plain κ expandA).frame⟩
theorem program_order : program (order κ expandA) = (codes κ expandA).reread (program (plain κ expandA)) := key_reread _ _
/-- Each list of salts names the program of this order. -/
def profile : (design κ expandA).setting.Profile :=
  { parse x := some ⟨program (order κ expandA), x, fun _ c => c.elim⟩
    read _ _ i := if h : i < Fintype.card (design κ expandA).setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
    used := univ, rowed := univ, width := 9 }
def picker : (design κ expandA).Picker := only (order κ expandA) ExactSeeds.Proof.rank9
theorem picker_get : (picker κ expandA).get (program (order κ expandA)) = some (order κ expandA) := if_pos rfl
theorem shape : (program (order κ expandA)).Shape (profile κ expandA) :=
  program_order κ expandA ▸ (codes κ expandA).shape (framed_shape _ _ rfl rfl) rfl
theorem flat : (program (order κ expandA)).span = (program (order κ expandA)).depth := by
  unfold Setting.Program.span
  rw [show (program (order κ expandA)).tail = 0 from rfl]
  exact Nat.add_zero _
theorem separates : (program (order κ expandA)).Separates :=
  program_order κ expandA ▸ (codes κ expandA).separates (framed_separates _ _)
theorem paired : (design κ expandA).setting.Paired 256 :=
  let p := SeedEngine.Witness.Paired.paired κ.sizes
  ⟨p.two, p.odd, p.star, p.digest, p.mac⟩
/-- A run has at most 78 rounds before Verdict. -/
theorem last_le : (program (order κ expandA)).last ≤ 78 := by
  rw [program_order, Codes.last_reread]
  exact framed_last (roomy κ expandA) fun d => d.2
theorem parses (x) : (profile κ expandA).parse x ≠ none := by
  dsimp only [profile]
  exact Option.some_ne_none _
theorem wide : (codes κ expandA).Wide :=
  ⟨fun _ => nofun, fun m _ => by cases m <;> exact nofun, by rintro (_ | (_ | _) | ⟨⟨⟩⟩) _ <;> exact nofun⟩
theorem follows : SeedEngine.Specified.Follows (codes κ expandA).courses (program (order κ expandA)) ∧
    (program (order κ expandA)).rings ≠ none := by
  rw [program_order]
  exact (codes κ expandA).follows_reread _
theorem read_write (P r) (m : (design κ expandA).setting.Msg) :
    (profile κ expandA).read P r (Fintype.equivFin (design κ expandA).setting.Msg m : ℕ) = some m := by
  dsimp only [profile]
  exact number_read m
end Keygen
end ExactSeeds.Joined.Specified.Witness
