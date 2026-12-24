import Selection.Proof.Search
import Selection.Spec.Parameters
/-! The parameter sets and the random keys. -/
namespace Selection
open Faest Eval
open Faest.Prog hiding pure bind

theorem parameters : Parameters := by unfold Parameters; decide

theorem Mqom.randomKeysUniform : Mqom.RandomKeysUniform := by
  intro P H
  rw [Mqom.randomKeys]
  have hM : ∀ x : BitVec 272, x.toNat < 2 ^ 272 := fun x => x.isLt
  generalize 2 ^ 272 = M at hM ⊢
  have hv {l} (m) (g : Vector (BitVec l) m → Rat) : (vec (bits _) m).expect g = avg g := (isUnif_bits _).vec m g
  refine ⟨fun n xs hx g => ?_, Seeds.always_iff.2 (all_bind.2 (all_of_forall (fun T t x h => ?_) _))⟩
  · simp only [bind_eq, pure_eq, expect_bind, expect_pure, hv, toBits_length, ofBits_toBits]
    exact Scheme.reg_entries hM hx g
  · cases t <;> first | rfl | exact ite_eq_right (h.resolve_left fun e => e rfl)

end Selection
