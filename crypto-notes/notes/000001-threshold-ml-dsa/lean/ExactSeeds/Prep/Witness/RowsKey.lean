import ExactSeeds.Prep.Witness.KeyWritten
import ExactSeeds.Prep.Witness.Rows
/-! # Key generation on each circulant code, on the written program

This is `Witness.KeyWritten` for each code of `Witness.Rows`, with 350 groups of lines, trees of 21 layers and eight levels. -/
noncomputable section
namespace ExactSeeds.Prep.Key.Rows
open Classical Finset Function Common Lines Key.Design Framed
open KeyBatch (Family)
open Nine (only)
open Written (Fit own framed)
open Prep.Witness (Row)
open SeedEngine (parts)
open scoped BigOperators

theorem own_le {D : Design} (dealer : D.ι → D.base.H) (j) : Nat.card {l // own dealer j l} ≤ Fintype.card D.setting.Num * 23 +
    (∑ m, (D.base.modulus m).sums * (D.base.modulus m).nbits + ∑ m, (D.base.modulus m).sums * (D.base.modulus m).kbits) :=
  (Finite.card_subtype_le _).trans_eq (Nat.card_eq_fintype_card.trans (card_leaf D))

variable {R : Row} (κ : R.Key) (expandA : Rho → Mat)
variable (R) in
/-- What the program reads: 6,308 cubes, 630 groups of coefficients, and the code. -/
def plan : Plan := ⟨6308, 630, R.N, 350, R.Cols, fun l => R.chain l⟩
/-- The design before its rounds and its program. -/
@[reducible] def bare : Design where
  base := { SeedEngine.Witness.Short.G κ.sizes with
    deep := 21, top := 8, A := Fin 2048, B := Fin 1024, left := inferInstance, right := inferInstance }
  chosen := ⟨κ.plus⟩
  large := true
  small := false
  toQ := ZMod.ringEquivCongr rfl
  toP := ZMod.ringEquivCongr rfl
  expandA := expandA
  c := 6308
  g := 630
  M := R.N
  n := 350
  ι := R.Cols
  Node := Empty
  E := (circulant R.s R.l R.r).E
  chain := R.chain
  takes := ExactSeeds.Witness.firstPart R.N R.t
  times := ⟨0, 0, 0, 0, 0, 0⟩
  round := Empty.elim
  prods := Empty.elim
  lin := Empty.elim
  opens _ := ⟨0, 0⟩
theorem size_le : (bare κ expandA).size ≤ 374200 := by
  have : ∑ F, ((bare κ expandA).count F + R.N - 1) / R.N * Sizes.carries R.chain (width F) =
      (630 + R.m) / R.N * Sizes.carries R.chain 23 + (3150 + R.m) / R.N * Sizes.carries R.chain 10 :=
    sum_pair (a := Family.wide) (b := .small) (by decide)
  exact (congrArg (· + 20 * 630 + 29 * (630 * 5)) this).trans_le
    ((Nat.add_le_add_right (Nat.add_le_add_right R.keyAdders _) _).trans (by decide))
@[reducible] def design : Design := (bare κ expandA).written
instance : (design κ expandA).setting.Chosen := ⟨κ.plus⟩
theorem most (i) : ((R.chain i).most 10 + 15) / 2 ^ 10 ≤ 19 :=
  (Nat.div_le_div_right (Nat.add_le_add_left (by decide : 15 ≤ 1024) _)).trans (R.forms i).2.2.1
theorem plan_eq : (bare κ expandA).plan = plan R :=
  congrArg (fun i => @Plan.mk 6308 630 R.N 350 R.Cols i fun l => R.chain l) (Subsingleton.elim ..)
theorem facts : let D := design κ expandA
    (D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth ∧ ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth) ∧ D.Computes ∧
      (Fintype.card D.Node ≤ 374200 ∧ ∑ x, (D.prods x).length ≤ 374200) ∧ (plan R).run.2.length ≤ 374200 :=
  let ⟨a, b, c, _, e, _⟩ := Wired.written (bare κ expandA) 33 most fun i => (R.forms i).2.2.2
  ⟨a, b, ⟨c.1.trans (size_le ..), c.2.trans (size_le ..)⟩, plan_eq κ expandA ▸ e.trans (size_le ..)⟩
theorem design_ok : (design κ expandA).Ok :=
  let s := SeedEngine.Witness.Short.ok κ.sizes
  { setting := @SeedEngine.Setting.Ok.mk _ (_) s.one s.within s.field s.char s.order s.pointE s.slotE s.pointQ s.slotQ s.free s.sizes
    rows i := (R.forms i).1
    unit F := by cases F <;> exact @ExactSeeds.Witness.circulant_part R.N R.t _ _ _ _ _ (_)
    most i := ⟨(R.forms i).2.1.le.trans ((Nat.pow_le_pow_right two_pos R.sizes.2.2.2.2.2.2).trans (by decide)), most i⟩
    fits := show 630 * 5 ≤ (R.m + 1) * 350 by have := R.sizes; omega
    times := (facts κ expandA).1.1, computes := (facts κ expandA).2.1 }
theorem places_le : @Fintype.card _ (design κ expandA).setting.places ≤ 1628238 := by
  have a := card_place (c := 6308) (g := 630) (n := 350) (ι := R.Cols) (Node := (design κ expandA).Node)
  have b : Fintype.card (In 350 R.Cols) ≤ 1207500 := by
    have := R.card_cols
    simp only [Fintype.card_prod, Fintype.card_fin, show Fintype.card Family = 2 from rfl] at this ⊢
    omega
  exact a.trans ((Nat.add_le_add_right (Nat.add_le_add b (facts κ expandA).2.2.1.1) _).trans (by decide))
/-- Holder `j` deals entry `j` of each vector. -/
def dealer (d : R.Cols) : Fin R.N := d.2
theorem fit : Fit (D := design κ expandA) dealer := by
  obtain ⟨⟨times, late, rounds⟩, -, ⟨-, products⟩, -⟩ := facts κ expandA
  have rows : Fintype.card (design κ expandA).setting.Line ≤ 1634040 :=
    (SeedEngine.Witness.card_line _).trans ((Nat.add_le_add (places_le κ expandA) (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ Row.holders) _) _)).trans (by decide : 1628238 + (Fintype.card Empty + (2 + 25 * (parts 21 + 1))) ≤ 1634040))
  have nums : Fintype.card (design κ expandA).setting.Num ≤ 52500 :=
    (card_num _).trans_le ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 350 R.card_cols)).trans (by decide))
  refine ⟨(design_ok κ expandA).setting, R.many.trans_eq (Fintype.card_fin _).symm, ⟨times, late⟩, rounds, nums.trans (by decide), fun j => ?_,
    (Nat.add_le_add rows products).trans_lt (by decide : 1634040 + 374200 < 8 ^ 8),
    rows.trans (by simp only [Fintype.card_prod, Fintype.card_fin]; decide),
    fun m h => by cases m; exacts [⟨rfl, rfl⟩, absurd h (Nat.lt_irrefl 23)]⟩
  let a := SeedEngine.Witness.Short.pair.modulus
  exact ((own_le ..).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ nums) _)).trans
    (by decide : 52500 * 23 + (∑ b : Bool, (a b).sums * (a b).nbits + ∑ b : Bool, (a b).sums * (a b).kbits) ≤ 2 ^ 21)
def order : (design κ expandA).Order := framed (fit κ expandA)
/-- Each list of salts names the program of this order. -/
def profile : (design κ expandA).setting.Profile :=
  { parse x := some ⟨program (order κ expandA), x, fun _ c => c.elim⟩
    read _ _ i := if h : i < Fintype.card (design κ expandA).setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
    used := univ, rowed := univ, width := 25 }
def picker : (design κ expandA).Picker := only (order κ expandA) R.hides
theorem get : (picker κ expandA).get (program (order κ expandA)) = some (order κ expandA) := if_pos rfl
theorem paired : (design κ expandA).setting.Paired 256 :=
  let p := SeedEngine.Witness.Short.paired κ.sizes
  ⟨p.two, p.odd, p.star, p.digest, p.mac⟩
end ExactSeeds.Prep.Key.Rows
