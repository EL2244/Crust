import ExactSeeds.Proof.LinesSlot
/-! # Witnesses and controls for the wires of a slot and for the gate -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Common ExactSeeds.Lines ExactSeeds.Proof
open Finset hiding fold

theorem mark_nat (lam : Bit) (A B : ℕ → Bit) (v : Fp) : mark lam A B v = lam + ∑ h ∈ range 34, ∑ l ∈ range 32,
    A h * B l * if (32 * h + l + (v + 196).val) % 1021 < 393 then 1 else 0 := by
  refine congrArg (lam + ·) (sum_congr rfl fun h _ => sum_congr rfl fun l _ => congrArg (A h * B l * ·) ?_)
  have e := table_nat_iff (32 * h + l) v
  push_cast at e
  exact if_congr e rfl rfl
/-- The payload of a live value of the low part at distance `-100`: side 1, no borrow and the low bits of 412. -/
def livePay (i : ℕ) : Bit := if i < 9 then bit 412 i else if i = 10 then 1 else 0

/-- A live value at distance `-100` exists. Two lines for the mask 898 fold with its payload to 23 and to 1044, which are
the two names of one residue. Under both names the mark is 1 at the shift 0 and 0 at the shift `-150`, as the test asks. -/
theorem slotUnderBothNames :
    kindW (-261788) = .live ∧ distW (-261788) = -100 ∧ spot livePay = -100 + 512 ∧
    ((628 : ℕ) : Fp) = -898 - 516 ∧ ((6754 : ℕ) : Fp) = -898 - 516 ∧
    fold 10 3 (628 + payNumber livePay + (1 + livePay 9).val) = 23 ∧
    fold 10 3 (6754 + payNumber livePay + (1 + livePay 9).val) = 1044 ∧
    ∀ n, n = 23 ∨ n = 1044 → mark 0 (tableA 1 (bit n)) (tableB (bit n)) (898 + 0) = 1 ∧
      mark 0 (tableA 1 (bit n)) (tableB (bit n)) (898 - 150) = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  rintro n (rfl | rfl) <;> simp only [mark_nat] <;> decide +kernel

/-- Control: a line with `Q = 21` can fold to 1088. There the table of the high part has a one at entry 0, where it should
have none, and the mark is 0 on a value that the test refuses. -/
theorem wideLineBreaksTables :
    22526 / 2 ^ 10 = 21 ∧ fold 10 3 22526 = 1088 ∧ tableA 1 (bit 1088) 0 = 1 ∧ Table ((1088 : ℕ) + -262) ∧
    mark 0 (tableA 1 (bit 1088)) (tableB (bit 1088)) (-262) = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [table_nat_iff]; decide +kernel
  · rw [mark_nat]; decide +kernel

/-- Control: two lines with one residue and `Q ≤ 19` have different folds, on eleven digits and on ten. So the name shows if a
fold opens whole. The rule for digits opens the same of both, namely that the top four digits are zero. -/
theorem foldShowsName :
    1041 % 1021 = 7167 % 1021 ∧ 1041 / 2 ^ 10 ≤ 19 ∧ 7167 / 2 ^ 10 ≤ 19 ∧ fold 10 3 1041 ≠ fold 10 3 7167 ∧
    fold 10 3 1041 % 2 ^ 10 ≠ fold 10 3 7167 % 2 ^ 10 ∧
    ∀ b, Lines.shown b (fold 10 3 1041 % 2 ^ 10) = none ∧ Lines.shown b (fold 10 3 7167 % 2 ^ 10) = none := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun b => ⟨?_, ?_⟩⟩ <;> simp [Lines.shown, fold]

/-- The bound on a gate is reached: one leader and the set both hold 1023. -/
theorem gateReachesBound : 1023 + ∑ _d : Fin 1, num 10 (fun _ => 1) = (1 + 1) * (2 ^ 10 - 1) := by decide +kernel
end ExactSeeds.Witness
