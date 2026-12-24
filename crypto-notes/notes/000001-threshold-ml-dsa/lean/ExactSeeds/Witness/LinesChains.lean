import ExactSeeds.Statement.Lines
/-! # Witnesses for lines: the chains of adders of the codes -/
noncomputable section
namespace ExactSeeds.Witness
open ExactSeeds.Lines

/-- The row of a chain, with a test of equality that can be run. -/
def rowOf {ι : Type} [DecidableEq ι] : Chain ι → ι → ℤ
  | .col d => fun e => if e = d then 1 else 0
  | .add a b => fun e => rowOf a e + rowOf b e
  | .neg a => fun e => -rowOf a e
  | .two a => fun e => 2 * rowOf a e

theorem row_eq {ι : Type} [DecidableEq ι] (c : Chain ι) (e : ι) : c.row e = rowOf c e := by
  induction c with
  | col d => by_cases h : e = d <;> simp [Chain.row, rowOf, h]
  | add a b ha hb => simp [Chain.row, rowOf, ha, hb]
  | neg a ha => simp [Chain.row, rowOf, ha]
  | two a ha => simp [Chain.row, rowOf, ha]

/-- The chain for row `i` among nine parties. Each factor costs one addition, and `x₁` enters last. -/
def chain9 (i : ZMod 9) : Chain (Option (Fin 1) × ZMod 9) :=
  let u (j : ZMod 9) : Chain (Option (Fin 1) × ZMod 9) := .add (.col (some 0, j)) (.col (some 0, j - 6))
  .add (.col (none, i)) (.add (u (i - 8)) (u (i - 8 - 2)))

/-- The chain for row `i` among seventeen parties. A minus sign complements its operand. -/
def chain17 (i : ZMod 17) : Chain (Option (Fin 2) × ZMod 17) :=
  let x (j : ZMod 17) : Chain (Option (Fin 2) × ZMod 17) := .add (.col (some 0, j)) (.col (some 1, j - 16))
  let u (j : ZMod 17) : Chain (Option (Fin 2) × ZMod 17) := .add (x j) (.neg (x (j - 4)))
  .add (.col (none, i)) (.add (u (i - 15)) (.neg (u (i - 15 - 6))))

/-- The chain among nine parties forms the rows of the code. A line of 23 bits has `Q ≤ 4`, and a line of ten bits has
`Q ≤ 19`, also with the payload of a slot or four bits of the key as further summands. -/
theorem chain9_forms (i : ZMod 9) : (chain9 i).row = code9.E i ∧ (chain9 i).most 23 / 2 ^ 23 = 4 ∧
    ((chain9 i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19 := by
  have : ∀ (i : Fin 9) (u : Option (Fin 1)) (j : Fin 9), rowOf (chain9 i) (u, j) = code9.E i (u, j) := by decide +kernel
  refine ⟨funext fun d => (row_eq _ d).trans (this i d.1 d.2), ?_, ?_⟩ <;> simp only [chain9, Chain.most] <;> norm_num

/-- The chain among seventeen parties forms the rows of the code. A line of 23 bits has `Q ≤ 8`, and a line of ten bits has
`Q ≤ 19`, also with the further summands. -/
theorem chain17_forms (i : ZMod 17) : (chain17 i).row = code17.E i ∧ (chain17 i).most 23 / 2 ^ 23 = 8 ∧
    ((chain17 i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19 := by
  have : ∀ (i : Fin 17) (u : Option (Fin 2)) (j : Fin 17), rowOf (chain17 i) (u, j) = code17.E i (u, j) := by
    decide +kernel
  refine ⟨funext fun d => (row_eq _ d).trans (this i d.1 d.2), ?_, ?_⟩ <;> simp only [chain17, Chain.most] <;>
    decide +kernel

/-- The chain for row `i` among twenty-five parties with eight corrupt. -/
def chain25 (i : ZMod 25) : Chain (Option (Fin 1) × ZMod 25) :=
  let u (j : ZMod 25) : Chain (Option (Fin 1) × ZMod 25) := .add (.col (some 0, j)) (.col (some 0, j - 5))
  let v (j : ZMod 25) : Chain (Option (Fin 1) × ZMod 25) := .add (u j) (.neg (u (j - 18)))
  .add (.col (none, i)) (.add (v (i - 23)) (.neg (v (i - 23 - 6))))
/-- The chain for row `i` among twenty-five parties with twelve corrupt. -/
def chain25wide (i : ZMod 25) : Chain (Option (Fin 2) × ZMod 25) :=
  let x (j : ZMod 25) : Chain (Option (Fin 2) × ZMod 25) := .add (.col (some 0, j)) (.col (some 1, j - 10))
  let u (j : ZMod 25) : Chain (Option (Fin 2) × ZMod 25) := .add (x j) (x (j - 23))
  let v (j : ZMod 25) : Chain (Option (Fin 2) × ZMod 25) := .add (u j) (u (j - 16))
  .add (.col (none, i)) (.add (v (i - 15)) (v (i - 15 - 22)))

/-- The chain forms the rows of its code, with `Q ≤ 8` on 23 bits and `Q ≤ 19` on ten bits with further summands. -/
theorem chain25_forms (i : ZMod 25) : (chain25 i).row = code25.E i ∧ (chain25 i).most 23 / 2 ^ 23 = 8 ∧
    ((chain25 i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19 := by
  have : ∀ (i : Fin 25) (u : Option (Fin 1)) (j : Fin 25), rowOf (chain25 i) (u, j) = code25.E i (u, j) := by decide +kernel
  refine ⟨funext fun d => (row_eq _ d).trans (this i d.1 d.2), ?_, ?_⟩ <;> simp only [chain25, Chain.most] <;> decide +kernel
/-- The chain forms the rows of its code, with `Q ≤ 16` on 23 bits and `Q ≤ 19` on ten bits with further summands. -/
theorem chain25wide_forms (i : ZMod 25) : (chain25wide i).row = code25'.E i ∧ (chain25wide i).most 23 / 2 ^ 23 = 16 ∧
    ((chain25wide i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19 := by
  have : ∀ (i : Fin 25) (u : Option (Fin 2)) (j : Fin 25), rowOf (chain25wide i) (u, j) = code25'.E i (u, j) := by decide +kernel
  refine ⟨funext fun d => (row_eq _ d).trans (this i d.1 d.2), ?_, ?_⟩ <;> simp only [chain25wide, Chain.most] <;> decide +kernel

/-- A plain chain for each row of the code for thirteen parties: one operand for each entry, complemented at -1. -/
def chain13 : Fin 4 → Chain (Fin 13) :=
  let s (l : List (Chain (Fin 13))) (a : Chain (Fin 13)) := l.foldl .add a
  ![s [.col 7, .col 8, .col 9, .col 10, .col 11, .col 12] (.col 6), s [.col 3, .col 4, .col 5, .col 10, .col 11, .col 12] (.col 2),
    s [.col 4, .col 5, .col 8, .col 9, .neg (.col 10), .neg (.col 11)] (.col 1),
    s [.col 3, .col 4, .col 5, .col 6, .col 7, .neg (.col 10)] (.col 0)]
/-- The chains form the rows of the code, with `Q ≤ 6` on 23 bits and `Q ≤ 19` on ten bits with further summands. -/
theorem chain13_forms (i : Fin 4) : (chain13 i).row = code13.E i ∧ (chain13 i).most 23 / 2 ^ 23 = 6 ∧
    ((chain13 i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19 := by
  have : ∀ (i : Fin 4) (j : Fin 13), rowOf (chain13 i) j = code13.E i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨funext fun d => (row_eq _ d).trans (this i d), ?_, ?_⟩ <;> fin_cases i <;> decide +kernel
end ExactSeeds.Witness
