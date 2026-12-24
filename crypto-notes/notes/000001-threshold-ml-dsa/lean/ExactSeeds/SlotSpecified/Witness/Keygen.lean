import ExactSeeds.SlotBatch.Witness.KeyMet
import ExactSeeds.Specified.Witness.Streams
/-! # Key generation among 25 holders on nine slots, with coins from streams

This is the design of `SlotBatch.Witness.KeyMet`. Answers of the hash now hold pages, and the program reads its coins there. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness
open Classical Finset Function KeyBatch Lines Prep Prep.Key Prep.Key.Design Prep.Key.Framed
open Common (Mat Rho q)
open SeedEngine (Setting)
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key (schedule)
open ExactSeeds.Witness (chain25 chain25_forms)
open SlotBatch.Witness
open Prep.Key.Wide (Cols most carried coding)
open ExactSeeds.Joined.Specified.Witness (Tail Codes twoCode oddCode residueCode odd_le)
open ExactSeeds.Joined.Witness.Blocks (card_rings card_sums)
open scoped BigOperators

/-- The program of an order with another way to read coins. -/
theorem key_reread {D : Prep.Key.Design} (K : Codes D.setting) (y : D.Order) :
    Prep.Key.Design.program { y with frame := K.reread y.frame } = K.reread (Prep.Key.Design.program y) := rfl

namespace Keygen
variable (κ : Eight) (expandA : Rho → Mat) (again : Bool)
/-- The setting, with trees of 19 layers, no level, and bundles for 71 rounds. An input is a list of salts. -/
abbrev ground : Setting :=
  { base κ.wide 19 0 71 (2 ^ 20) (Fin 25 → SeedEngine.Witness.Digest) with Tail := Tail, tail := inferInstance, tail' := inferInstance }
/-- The design before its rounds and its straight-line program. -/
@[reducible] def bare : ExactSeeds.Prep.Key.Design where
  base := ground κ
  chosen := ⟨κ.plus⟩
  large := true
  small := false
  toQ := ZMod.ringEquivCongr rfl
  toP := ZMod.ringEquivCongr rfl
  expandA := expandA
  c := 6308
  g := 630
  M := 25
  n := 126
  ι := Cols
  Node := Empty
  E := code25.E
  chain := chain25
  takes := ExactSeeds.Witness.firstPart 25 1
  times := ⟨0, 0, 0, 0, 0, 0⟩
  round := Empty.elim
  prods := Empty.elim
  lin := Empty.elim
  opens _ := ⟨0, 0⟩
theorem size_bare : (bare κ expandA).size = 312550 := Wide.size_bare κ expandA
/-- A straight-line program with its claims. -/
structure Circuit where
  Node : Type
  nodes : Fintype Node
  round : Node → ℕ
  prods : Node → List (Lin 6308 630 (In 126 Cols ⊕ Node) × Lin 6308 630 (In 126 Cols ⊕ Node))
  lin : Node → Lin 6308 630 (In 126 Cols ⊕ Node)
  opens : Opening 630 → Lin 6308 630 (In 126 Cols ⊕ Node)
  times : schedule.Ok ∧ schedule.tied + 4 ≤ schedule.depth
  rounds : ∀ x, 1 ≤ round x ∧ round x ≤ schedule.depth
  computes : ExactSeeds.Prep.Key.Design.Computes { bare κ expandA with
    times := schedule, Node := Node, nodes := nodes, round := round, prods := prods, lin := lin, opens := opens }
  small : Fintype.card Node ≤ 312550 ∧ ∑ x, (prods x).length ≤ 312550
attribute [instance] Circuit.nodes
@[irreducible] def circuit : Circuit κ expandA := Classical.choice <| by
  obtain ⟨Node, i, round, prods, lin, opens, times, late, rounds, computes, small⟩ :=
    ExactSeeds.Prep.Key.Gated.sized (bare κ expandA) most
  rw [size_bare] at small
  exact ⟨⟨Node, i, round, prods, lin, opens, ⟨times, late⟩, rounds, computes, small⟩⟩
/-- The design with its rounds and its straight-line program. -/
@[reducible] def design : Design :=
  { bare κ expandA with
    times := schedule, Node := (circuit κ expandA).Node, nodes := (circuit κ expandA).nodes, round := (circuit κ expandA).round
    prods := (circuit κ expandA).prods, lin := (circuit κ expandA).lin, opens := (circuit κ expandA).opens, again := again }
instance : (design κ expandA again).setting.Chosen := ⟨κ.plus⟩
theorem design_ok : (design κ expandA again).Ok :=
  letI : (base κ.wide 19 0 71 (2 ^ 20) (Fin 25 → SeedEngine.Witness.Digest)).Chosen := ⟨κ.plus⟩
  let s := base_ok κ.wide 19 0 71 (2 ^ 20) (Fin 25 → SeedEngine.Witness.Digest)
  { setting := @Setting.Ok.mk _ (_) s.one s.within s.field s.char s.order s.pointE s.slotE s.pointQ s.slotQ s.free s.sizes
    rows i := (chain25_forms i).1
    unit F := by cases F <;> exact @ExactSeeds.Witness.circulant_part 25 1 _ _ _ _ _ (_)
    most i := ⟨(chain25_forms i).2.1.trans_le (by decide : 8 ≤ 126), most i⟩
    fits := (by decide : 630 * 5 ≤ 25 * 126), times := (circuit κ expandA).times.1, computes := (circuit κ expandA).computes }
theorem paired : (design κ expandA again).setting.Paired 256 :=
  let p := base_paired κ.wide 19 0 71 (2 ^ 20) (Fin 25 → SeedEngine.Witness.Digest)
  ⟨p.two, p.odd, p.star, p.digest, p.mac⟩

/-! ## Bundles and room -/

/-- Eight bits share a slot of a bundle, and a residue has a slot of its own. -/
def lanes : Lanes (design κ expandA again).setting where
  lanes | .bit => 8 | _ => 1
  pos s := by cases s <;> exact Nat.succ_pos _
  name s := bundleName 71 (2 ^ 20) (carried s)
  apart {s _ _ s' _ _ _} h h' := by
    obtain ⟨a, b, c⟩ := bundleName_some h
    obtain ⟨a', b', c'⟩ := bundleName_some h'
    refine ⟨?_, b.symm.trans b', c.symm.trans c'⟩
    have := a.symm.trans a'
    cases s <;> cases s' <;> first | rfl | cases this
  way
    | .bit, b, c => wayBits κ.wide 19 0 71 (2 ^ 20) Unit b.1 c
    | .large, b, _ => wayResidue κ.wide 19 0 71 (2 ^ 20) Unit true b.1
    | .small, b, _ => wayResidue κ.wide 19 0 71 (2 ^ 20) Unit false b.1
  back
    | .bit, b, c => backBits κ.wide b.1 c
    | .large, b, _ => backResidue κ.wide true b.1
    | .small, b, _ => backResidue κ.wide false b.1
  reads s r i b h c hc c' hc' v := by
    obtain ⟨t, b⟩ := b
    obtain rfl : t = carried s := (bundleName_some h).1
    cases s
    · exact back_wayBits κ.wide 19 0 71 (2 ^ 20) Unit hc hc' v
    all_goals
      rw [if_pos ((Nat.lt_one_iff.1 hc).trans (Nat.lt_one_iff.1 hc').symm)]
      rfl
theorem places_le : @Fintype.card _ (design κ expandA again).setting.places ≤ 654520 := by
  have a := card_place (c := 6308) (g := 630) (n := 126) (ι := Cols) (Node := (circuit κ expandA).Node)
  have b := (circuit κ expandA).small.1
  have c : Fintype.card (In 126 Cols) = 289800 := by
    have : Fintype.card Family = 2 := rfl
    simp only [Fintype.card_prod, Fintype.card_fin, this, Fintype.card_option, ZMod.card]
  rw [c] at a
  exact a.trans (by omega)
theorem roomy : Roomy (design κ expandA again) (lanes κ expandA again) := by
  have nums : Fintype.card (design κ expandA again).setting.Num = 12600 :=
    (card_num _).trans (by decide : 2 * (126 * Fintype.card Cols) = 12600)
  have places := places_le κ expandA again
  have rows : Fintype.card (design κ expandA again).setting.Line ≤ 659297 := by
    refine (SeedEngine.Witness.card_line _).trans ?_
    have b : Fintype.card (design κ expandA again).setting.Claim = 0 := Fintype.card_empty
    have c : Fintype.card (Fin 25) * (SeedEngine.parts 19 + 1) = 4775 := by decide
    change @Fintype.card _ (design κ expandA again).setting.places + (Fintype.card (design κ expandA again).setting.Claim +
      (2 + Fintype.card (Fin 25) * (SeedEngine.parts 19 + 1))) ≤ _
    omega
  refine ⟨(design_ok ..).setting, (by decide : 2 * 8 + 1 ≤ Fintype.card (Fin 25)), (circuit κ expandA).times,
    (circuit κ expandA).rounds, nums.trans_le (by decide), ?_,
    (if_pos rfl).mpr (by decide : 3 * 8 + 1 ≤ Fintype.card (Fin 25)),
    rows.trans (le_of_le_of_eq (by norm_num) (Fintype.card_fin (2 ^ 32)).symm), fun P all => SeedEngine.Witness.spare_25 _ P rfl
      (Fintype.card_fin 9) (Fintype.card_fin 25) all (Iio (12 : Fin 25)) mem_covers,
    fun s r hr i hi => bundleName_ne (Nat.lt_succ_of_le hr) (hi.trans_le (places.trans (by decide)))⟩
  rw [card_leaf, nums]
  let a := SeedEngine.Witness.both.modulus
  exact (by decide : 12600 * 23 + (∑ b : Bool, (a b).sums * (a b).nbits + ∑ b : Bool, (a b).sums * (a b).kbits) ≤ 2 ^ 19)

theorem ties_le (m) : Fintype.card ((design κ expandA again).setting.Tie m) ≤ 2 ^ 32 :=
  (Fintype.card_subtype_le _).trans ((roomy κ expandA again).nums.trans (by norm_num))
/-- The entries of coins. -/
def codes : Codes (design κ expandA again).setting where
  ring | .two => twoCode | .odd m => oddCode m | .more r => r.elim
  res := residueCode
  star := .one .exponent (.refl _)
  home m := cond m 0 1
  join := .refl _
  entries := ⟨fun | .two => (by decide : Fintype.card Unit ≤ 26) | .odd m => odd_le m | .more r => r.elim, fun _ => Fintype.card_unit.le,
    Fintype.card_unit.le⟩
  sizes := ⟨card_rings, (Fintype.card_fin _).le, Fintype.card_unit.le, card_sums, ties_le κ expandA again⟩

/-! ## The order and the profile -/

variable (holds : Ring → Fin 2816 → Fin 9 → Prop)
/-- Places go to the slots in turn, and so do the groups of lines with their numbers and ties. -/
def slots : (design κ expandA again).Slots where
  place p := Fin.ofNat 9 (@Fintype.equivFin _ (design κ expandA again).setting.places p)
  number x := Fin.ofNat 9 x.2.1
  tie x := Fin.ofNat 9 x.2.1
  holds := holds
/-- The order in which each holder deals two columns of each group. -/
def plain : (design κ expandA again).Order := framed (roomy κ expandA again) (fun d => d.2) (slots κ expandA again holds)
/-- Its frame names the rings of Verdict and reads its coins from the stream. -/
def order : (design κ expandA again).Order :=
  { plain κ expandA again holds with frame := (codes κ expandA again).reread (plain κ expandA again holds).frame }
theorem program_order : program (order κ expandA again holds) = (codes κ expandA again).reread (program (plain κ expandA again holds)) :=
  key_reread _ _
/-- Each list of salts names the program of this order. -/
def profile : (design κ expandA again).setting.Profile :=
  { parse x := some ⟨program (order κ expandA again holds), x, fun _ c => c.elim⟩
    read _ _ := (coding (design κ expandA again).setting.Msg).1.1
    used := univ, rowed := univ, width := 25 }
/-- The picker that knows this order. -/
def picker : (design κ expandA again).Picker where
  get P := if P = program (order κ expandA again holds) then some (order κ expandA again holds) else none
  ok P y e := by
    split_ifs at e with a
    cases e
    exact ⟨a.symm, ExactSeeds.Proof.rank25.1⟩
theorem picker_get : (picker κ expandA again holds).get (program (order κ expandA again holds)) = some (order κ expandA again holds) :=
  if_pos rfl
theorem shape : (program (order κ expandA again holds)).Shape (profile κ expandA again holds) :=
  program_order κ expandA again holds ▸
    (codes κ expandA again).shape (framed_shape _ _ _ rfl rfl fun m => by cases m <;> exact Nat.lt_irrefl 23) rfl
theorem separates : (program (order κ expandA again holds)).Separates :=
  program_order κ expandA again holds ▸ (codes κ expandA again).separates (framed_separates _ _ _)
theorem fields_le (x) : #(Setting.Request.fields ⟨program (order κ expandA again holds), x, fun _ c => c.elim⟩) ≤ 25 :=
  (SeedEngine.Witness.Exact.fields_le (G := (design κ expandA again).setting) _ fun _ c => c.elim).trans_eq (Fintype.card_fin 25)
theorem serves : (picker κ expandA again holds).Serves (profile κ expandA again holds) :=
  ⟨(by decide : 2 ≤ 25), ⟨.two, mem_univ _⟩, Subset.rfl, fun x z e => by
    cases e
    exact ⟨fields_le .., (picker_get ..).trans_ne nofun, shape .., separates κ expandA again holds⟩⟩
theorem rings : (design κ expandA again).setting.Rings 256 (profile κ expandA again holds).used := ⟨.inl rfl, fun r => r.elim⟩
/-- A run has at most 70 rounds before Verdict. -/
theorem last_le : (program (order κ expandA again holds)).last ≤ 70 := by
  rw [program_order, Codes.last_reread]
  exact framed_last (roomy κ expandA again) (fun d => d.2) (slots κ expandA again holds)
theorem span_eq : (program (order κ expandA again holds)).span = (program (order κ expandA again holds)).depth := by
  unfold Setting.Program.span
  rw [show (program (order κ expandA again holds)).tail = 0 from rfl]
  exact Nat.add_zero _
/-- The key goes out in the given slots. -/
theorem out_ne {s} (hs : s ≠ .bit) {x t} (h : holds s x t) : (program (order κ expandA again holds)).out s (x, t) ≠ none := by
  have e : (program (order κ expandA again holds)).out s (x, t) = Option.map _ (if holds s x t then Option.map _
    (out (order κ expandA again holds) s x) else none) := rfl
  rw [e, if_pos h]
  cases s
  exacts [absurd rfl hs, nofun, nofun]
theorem parses (x) : (profile κ expandA again holds).parse x ≠ none := by
  dsimp only [profile]
  exact Option.some_ne_none _
theorem wide : (codes κ expandA again).Wide :=
  ⟨fun _ => nofun, fun m _ => by cases m <;> exact nofun, by rintro (_ | (_ | _) | ⟨⟨⟩⟩) _ <;> exact nofun⟩
theorem follows : SeedEngine.Specified.Follows (codes κ expandA again).courses (program (order κ expandA again holds)) ∧
    (program (order κ expandA again holds)).rings ≠ none := by
  rw [program_order]
  exact (codes κ expandA again).follows_reread _
end Keygen
end ExactSeeds.SlotBatch.Joined.Specified.Witness
