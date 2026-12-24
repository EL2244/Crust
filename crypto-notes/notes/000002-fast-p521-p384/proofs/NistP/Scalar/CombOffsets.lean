import NistP.Scalar.ExactSpec
import NistP.Scalar.CombInstances

/-!
# Other offsets for the comb in eight lanes on P-384, and schedules that are refused
-/
set_option exponentiation.threshold 600

namespace NistP.Sched

/-- The schedule `p384_ifma512_base` with the offset `o`. -/
def withOffset (o : ℕ) : Schedule :=
  { p384_ifma512_base with tables := p384_ifma512_base.tables.modify 0 fun T => { T with top := o } }

/-- The recoding that takes the offset `o` off the scalar. -/
def offsetRecoding (o : ℕ) : Recoding := .offset ((2 ^ 384 - 1 - params384.n - o) / 2)

theorem withOffset_128 :
    withOffset 128 = p384_ifma512_base ∧ offsetRecoding 128 = p384_ifma512_base.recoding := by
  decide +kernel

private theorem refuses_0 :
    ((withOffset 0).exceptions params384.n (offsetRecoding 0) 2 1 2).refuses = true := by decide +kernel
private theorem refuses_64 :
    ((withOffset 64).exceptions params384.n (offsetRecoding 64) 2 1 2).refuses = true := by decide +kernel
private theorem refuses_192 :
    ((withOffset 192).exceptions params384.n (offsetRecoding 192) 2 1 2).refuses = true := by decide +kernel

/-- STATUS: P-384, eight lanes: with the offset 0, 64 or 192 in place of 128, some scalar `1 ≤ k < n` meets an
exceptional step. -/
theorem other_offsets_fail : ∀ o ∈ [0, 64, 192], ∃ k, FailsFor P384 (withOffset o) (offsetRecoding o) k := by
  have key : ∀ o, ((withOffset o).exceptions params384.n (offsetRecoding o) 2 1 2).refuses = true →
      ∃ k, FailsFor P384 (withOffset o) (offsetRecoding o) k := fun o h => by
    obtain ⟨k, a, b, c⟩ := Schedule.exists_of_refuses h (by decide +kernel)
    exact ⟨k, a, b, fun H T hH hT => c H T (P384.addOrderOf_eq hH) hT⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨key 0 refuses_0, key 64 refuses_64, key 192 refuses_192⟩

/-- The empty schedule meets no specification. -/
example (r D k K) : ¬ FixedSpec P384 ⟨[], [], 0⟩ r D k K := fun h => absurd h.wf (by decide)

/-- A schedule is refused for another multiple, and without its list of exceptional scalars. -/
example : p521_adx_base.accepts params521.n p521_adx_base.range0 { α := 2, β := 3 - 2 ^ 526 } [] = false := by
  decide +kernel
example : p384_ifma128_base.accepts params384.n p384_ifma128_base.range0
    (p384_ifma128_base.recoding.goal 2) [] = false := by decide +kernel

end NistP.Sched
