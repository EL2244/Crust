import AggregateRetentionBound
/-! An aggregate of three valid statements under a one-byte hash, opened in part. -/
namespace AggregateRetention

/-- A hash into one byte. -/
def byte : Call ℕ ℕ → ℕ
  | .stm x => (7 * x + 1) % 256
  | .node a b => (11 * a + 29 * b + 2) % 256
  | .emp => 3
/-- statements 2, 4 and 6, and an empty part -/
def whole : PT ℕ ℕ := .node (.node (.leaf 2) (.leaf 4)) (.node (.leaf 6) (.pruned (byte .emp)))
/-- the block drops statement 4 -/
def opened : PT ℕ ℕ := whole.keep byte (· != 4)
def calls : List (Call ℕ ℕ) := [.emp, .stm 2, .stm 4, .stm 6, .node 15 29, .node 43 3, .node 240 50]

/-- The hypotheses of cover hold together, with the even numbers as the valid statements. -/
theorem cover_instance : (∀ x y, x ∈ calls → y ∈ calls → byte x = byte y → x = y) ∧
    Proved byte (· ∈ calls) Even (opened.root byte) ∧ opened.In byte (· ∈ calls) ∧ opened.cov = [2, 6] := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro x y hx hy; revert y; revert x
    simp only [calls, List.forall_mem_cons]; simp [byte]
  · exact .node (a := byte (.node (byte (.stm 2)) (byte (.stm 4)))) (b := byte (.node (byte (.stm 6)) (byte .emp)))
      (by simp [calls, byte]) (.node (by simp [calls, byte]) (.leaf 2 (by simp [calls]) (by decide)) (.leaf 4 (by simp [calls]) (by decide)))
      (.node (by simp [calls, byte]) (.leaf 6 (by simp [calls]) (by decide)) (.empty (by simp [calls])))
  · simp [opened, whole, PT.keep, PT.In, PT.root, calls, byte]

/-- With a collision, a block opens statement 217, which is not valid, under the root of statements 2 and 4. -/
theorem collision_opens : Proved byte (fun _ => True) Even ((PT.leaf 217).root byte) ∧ ¬ Even 217 :=
  ⟨.node (a := byte (.stm 2)) (b := byte (.stm 4)) trivial (.leaf 2 trivial (by decide)) (.leaf 4 trivial (by decide)), by decide⟩

#print axioms cover_instance
#print axioms collision_opens
end AggregateRetention
