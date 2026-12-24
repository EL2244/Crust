import LowerBounds.Copies.Pooled.Main
import LowerBounds.Copies.Witness.Counter
/-! # The premise on the pooled count can be met, and the bound is tight -/
namespace LowerBounds.Copies.Pooled.Witness
open Common LowerBounds.Leak

/-- **Witness.** Nine processes that each stop at the count `X` never show `9 X + 1` responses in the run of all worlds, and each
gives `X` responses alone. So `Mean` holds at `Q = 9 X + 1` with lone counts that sum to `9 X` or more. -/
theorem counters (X : ℕ) (s : Vec 6 ℤ) (d : PMF (Vec 6 ℤ)) (ν : PMF Poly) :
    (∀ A n, ∀ z ∈ ((Counter.key X s d ν).together Counter.apart A n).support, (samples z.2).length < 9 * X + 1) ∧
    ∀ i, ((Counter.key X s d ν).lone Counter.apart (fun _ _ _ => true) false (9 * X) i).toOuterMeasure {x | x < X} = 0 := by
  refine ⟨fun A n z hz => ?_, Counter.lone_sure X s d ν⟩
  simp only [Capped.together, Capped.play, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hz
  obtain ⟨ω, -, x, hx, rfl⟩ := hz
  rw [← (Counter.key X s d ν).sum_answers]
  exact Nat.lt_succ_of_le ((Finset.sum_le_card_nsmul _ _ X fun i _ =>
    Counter.capped X s d ν i _ n _ ⟨rfl, Nat.zero_le _⟩ x hx).trans (by simp))

end LowerBounds.Copies.Pooled.Witness
