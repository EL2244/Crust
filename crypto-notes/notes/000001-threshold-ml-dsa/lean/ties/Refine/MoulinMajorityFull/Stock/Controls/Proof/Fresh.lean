import Refine.MoulinMajorityFull.Proof.ClaimStopsBall
import Refine.MoulinMajorityFull.Proof.ClaimEvents
import Refine.MoulinMajorityFull.Stock.Proof.Ball
/-! # The commitment hash of the zero vector serves SampleInBall

The forger's three calls of H have inputs of 1,952, 66 and 832 bytes. So the point of 48 bytes that they name is fresh, and its
256 bytes fail SampleInBall with chance at most 2^-310. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Controls
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority MeasureTheory
open scoped ENNReal

/-- No point of H with 48 bytes is drawn yet. -/
def Clear (T : (z : Point) → Option z.Ans) : Prop := ∀ y : Bytes, y.length = 48 → T (.inl (.h y)) = none
theorem lazy_other {y : Bytes} (hy : y.length ≠ 48) {f : Common.Out → Prog Point Point.Ans Bool} {b : ℝ≥0∞}
    (h : ∀ v T, Clear T → lazy Point.dist (f v) T true ≤ b) (T) (hT : Clear T) :
    lazy Point.dist (.ask (.inl (.h y)) f) T true ≤ b := by
  unfold lazy
  split
  · exact h _ T hT
  · rw [PMF.bind_apply]
    refine tsum_le_of _ _ _ fun v => h v _ fun y' hy' => ?_
    exact (@update_of_ne _ _ (_) _ _ (by rintro ⟨⟩; exact hy hy') _ _).trans (hT y' hy')
theorem lazy_last {y : Bytes} (hy : y.length = 48) (T) (hT : Clear T) :
    lazy Point.dist (.ask (.inl (.h y)) fun o => .ret (decide (Short o))) T true ≤ .ofReal (1 / 2 ^ 310) := by
  have m : (PMF.uniformOfFintype Common.Out).toOuterMeasure {o | Short o} ≤ .ofReal (1 / 2 ^ 310) :=
    (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _)) (by positivity)).2 ballChance_le310
  refine le_trans (le_of_eq ?_) m
  unfold lazy
  rw [hT y hy, PMF.toOuterMeasure_apply]
  show ((PMF.uniformOfFintype Common.Out).bind fun v => PMF.pure (decide (Short v))) true = _
  rw [PMF.bind_apply]
  refine tsum_congr fun v => ?_
  by_cases h : Short v <;> simp [h, Set.indicator]

/-- The commitment hash of the zero vector, for the empty message under the zero key. -/
def ctOf (H : Bytes → Common.Out) : Bytes :=
  take 48 (H (take 64 (H (take 64 (H (PK.encode ⟨0, 0, 0⟩)) ++ formatted [] [])) ++ w1Encode fun _ => useHint false 0))
/-- The three calls, and the test whether the hash that they give fails SampleInBall. -/
def chain : Prog Point Point.Ans Bool :=
  .ask (.inl (.h (PK.encode ⟨0, 0, 0⟩))) fun tr => .ask (.inl (.h (take 64 tr ++ formatted [] []))) fun mu =>
  .ask (.inl (.h (take 64 mu ++ w1Encode fun _ => useHint false 0))) fun c =>
  .ask (.inl (.h (take 48 c))) fun o => .ret (decide (Short o))
theorem take_length (n : ℕ) (hn : n ≤ 256) (o : Common.Out) : (take n o).length = n := by
  rw [take, List.length_take, List.length_ofFn, min_eq_left hn]
theorem fixed_chain (d : Drawn) : fixed d chain = PMF.pure (decide (Short (d (.inl (.h (ctOf fun y => d (.inl (.h y)))))))) := rfl
theorem chain_mean : ∫⁻ d, fixed d chain true ∂Drawn.dist ≤ .ofReal (1 / 2 ^ 310) := by
  have e := Common.drawn Point Bool Point.Ans Point.dist chain fun b => if b then 1 else 0
  simp only [tsum_bool, Bool.false_eq_true, if_false, mul_zero, zero_add, if_true, mul_one] at e
  refine le_trans (le_of_eq e.symm) ?_
  refine lazy_other ?_ (fun tr => lazy_other ?_ fun mu => lazy_other ?_ fun c => lazy_last (take_length 48 (by norm_num) c)) _ fun _ _ => rfl
  · simp only [PK.encode_form, bitPack, List.length_append, List.length_ofFn]; omega
  · rw [List.length_append, take_length 64 (by norm_num)]; omega
  · rw [List.length_append, take_length 64 (by norm_num)]; omega
end Refine.MoulinMajorityFull.Stock.Controls
