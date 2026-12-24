import ExactSeeds.Prep.Witness.Room
/-! # The frame for programs with one product in each node

Here it is enough that the levels of eight hold all rows. -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Form)
open SeedEngine.Proof.Plain
open scoped BigOperators

variable {N : ℕ} (D : Design N)
/-- The setting has enough holders and room for all numbers, leaves and rows, and each node has one product at most. -/
structure Roomy : Prop where
  ok : D.setting.Ok
  many : 2 * D.base.f + 1 ≤ Fintype.card D.base.H
  times : D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth
  rounds : ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth
  prods : ∀ r x, (D.prods r x).length ≤ 1
  nums : Fintype.card D.setting.Num ≤ 2 ^ 20
  leaves : Fintype.card D.setting.Leaf ≤ 2 ^ D.base.deep
  rows : Fintype.card D.setting.Line < 8 ^ D.base.top
  pairs : Fintype.card D.setting.Line ≤ Fintype.card D.base.A
variable {D} (R : Roomy D)
include R in
theorem Roomy.room : Room D := ⟨R.ok, R.many, R.times, R.rounds, R.leaves, R.pairs⟩
abbrev frame := R.room.frame
abbrev framed := R.room.framed
variable (y : D.Order)
theorem framed_separates (R : Room D) (y : D.Order) : (program (R.framed y)).Separates := R.framed_separates y
include R in
theorem prods_le (p S φ) (h : role y p = .kept S φ ∨ ∃ how, role y p = .opened S φ how) : φ.prods.length ≤ 1 := by
  have key : match role y p with | .kept _ φ | .opened _ φ _ => φ.prods.length ≤ 1 | _ => True := by
    cases p <;> simp only [role] <;> (try split_ifs) <;> simp [R.prods]
  rcases h with h | ⟨_, h⟩ <;> rw [h] at key <;> exact key
variable {y} in
/-- **An order with this frame has the sizes and layouts that the engine asks for,** in each profile with rows in all rings, if
both moduli have the long form. -/
theorem framed_shape (near : Near y) (apart : ∀ l d, y.leader l d ≠ y.further l) {X : D.setting.Profile} (used : X.used = univ)
    (rowed : X.rowed = univ)
    (long : ∀ m, ¬ (D.base.modulus m).bits < 23 := by intro m; cases m <;> exact Nat.lt_irrefl 23) :
    (program (framed R y)).Shape X := by
  refine R.room.framed_shape near apart used rowed (fun _ => (card_le_univ _).trans R.nums) (Nat.pos_of_ne_zero fun e =>
    (Fintype.card_pos_iff.2 ⟨.coin true⟩).ne' (Nat.lt_one_iff.1 (R.rows.trans_eq (by rw [e, pow_zero])))) (lt_of_le_of_lt ?_ R.rows)
    long
  let e : D.Node ⊕ (Use × Fin D.n × Fin 64) ⊕ D.base.H × Fin (SeedEngine.parts D.base.deep) → D.setting.Line
    | .inl x => .place (.node x)
    | .inr (.inl x) => .place (.power x.1 x.2.1 x.2.2)
    | .inr (.inr x) => .layer x.1 x.2
  have a := Fintype.card_le_of_injective e fun a b h => by
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [e, Prod.ext_iff]
  have b : ∑ x, (D.prods y.r x).length ≤ Fintype.card D.Node := (sum_le_card_nsmul _ _ 1 fun x _ => R.prods _ x).trans (by simp)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, show Fintype.card Use = 6 by decide] at a
  omega
end ExactSeeds.Prep.Witness
