import LowerBounds.Reject.Placed.Main
/-! # The premises can be met, and the filter refuses some challenges -/
noncomputable section
namespace LowerBounds.Reject.Placed
open MeasureTheory Real Finset Common LowerBounds.Reject.Discrete
open scoped ENNReal

/-- A challenge, read from the bits of two numbers: the places of its 49 signs, and those of the signs `-1`. -/
def sample (k : Fin 256) : ℤ :=
  if Nat.testBit 883450980227960959818463719624802269541947046723241312049030768013344768 k then -1
  else if Nat.testBit 57422557053162598239254772304307873144583468757972241087752967343359131908 k then 1 else 0

/-- The challenge `1 + X + .. + X^48`. -/
def block (k : Fin 256) : ℤ := if k.val < 49 then 1 else 0

/-- The sum that the filter bounds. -/
def offCentre (c : Fin 256 → ℤ) : ℤ :=
  ∑ k ∈ univ.erase (0 : Fin 256), (∑ b, (if b ≤ k then c (k - b) else -c (k - b)) * (if b ≤ 0 then c (0 - b) else -c (0 - b))) ^ 2

theorem sample_challenge : IsChallenge sample := by
  refine ⟨fun k => ?_, ?_⟩
  · unfold sample; split_ifs <;> simp
  · have : #{k | sample k ≠ 0} = 49 := by decide +kernel
    convert this

theorem sample_passes : offCentre sample = 1910 := by decide +kernel

/-- A control: the filter is a real condition, since it refuses a challenge whose signs stand in one block. -/
theorem block_fails : 2 * 2048 < offCentre block := by decide +kernel

/-- `T` signers at a row, with the challenge `sample` and the test `acc`. -/
def row (T : ℕ) (V : ℝ) (keys : Fin 11 → PMF ℤ) (acc : Unit → (Fin T → State 11 256) → ℝ) : Model T 11 256 Unit where
  data := PMF.pure ()
  chal _ a b := if b ≤ a then sample (a - b) else -sample (a - b)
  width r := if r.val < 5 then √(32 * V * T) else √(V * T)
  piece _ r := if r.val < 5 then √(32 * V) else √V
  key _ := keys
  acc := acc

/-- At every row some model meets all premises of `InClass`. -/
theorem premises_met (T : ℕ) (V m : ℝ) (keys : Fin 11 → PMF ℤ) :
    ∃ M : Model T 11 256 Unit, Row V keys M ∧ Filtered M ∧ RimeTest V m M := by
  refine ⟨row T V keys fun d x => ∏ j, min 1 (1 / m * (row T V keys fun _ _ => 0).ratio j d (x j)),
    ⟨rfl, fun _ => rfl, fun _ => ⟨sample, sample_challenge, fun a b => ?_⟩⟩, fun _ => ?_, fun _ => rfl, fun _ _ => rfl⟩
  · simp only [row, Gauss.negacyclic]; split_ifs <;> simp
  · exact sample_passes.le.trans (by norm_num)

/-- So at 5 of 5 there is a test with a key-free proof whose pass rate lies between 1/34.1 and 1/5.2. -/
theorem five_between : ∃ M : Model 5 11 256 Unit, M.KeyFree (1 / 2 ^ 64) ∧ ENNReal.ofReal (1 / 34.1) ≤ M.passHonest ∧
    M.passHonest ≤ ENNReal.ofReal (1 / 5.2) := by
  obtain ⟨M, h1, h2, h3⟩ := premises_met 5 107200000 2.0245 stock
  obtain ⟨t1, t2, t3, t4⟩ := testInClass.1.2.2.1 Unit M h1 h2 h3
  exact ⟨M, t3, t4, noTestBelow.1.2.2.1 Unit M h1 t1 t2 t3⟩

end LowerBounds.Reject.Placed
