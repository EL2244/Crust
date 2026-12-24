import Graupel.Proof.NoiseHeadWitRun
import Graupel.Proof.NoiseSlotWitSpec
noncomputable section
namespace Graupel.Proof.Noise.Slots.Wit
open Graupel.Proof.Rows Graupel.Proof.Noise.Slots.Outs

theorem counted : let O := [outputs.x 0, outputs.x 1, outputs.holder] ++ List.ofFn outputs.u ++ List.ofFn outputs.heads
    (sample 0).2.length = 5654 ∧ ordered 0 (sample 0).2 = true ∧ O.Nodup ∧ ∀ i ∈ O, i < 5654 := by decide +kernel
theorem earlier : ∀ (P : List Line) n, ordered n P → ∀ i : Fin P.length, ∀ j ∈ P[i].reads, j < n + i
  | [], _, _, i => i.elim0
  | l :: P, n, h, i => by
    simp only [ordered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    induction i using Fin.cases with
    | zero => exact h.1
    | succ i => simpa [add_assoc, add_comm 1] using earlier P (n + 1) h.2 i
theorem of_ordered {P : List Line} {E : Env} {Q : Program} (e : Q = P.map (·.step E)) (ord : ordered 0 P) :
    Q.length = P.length ∧ (∀ i : Fin Q.length, ∀ j ∈ Q[i].inputs, j < i) ∧ ∀ w s, ∃ vs, Clear Q w s vs := by
  subst e
  refine ⟨by simp, fun i j hj => ?_, fun w s => ?_⟩
  · simpa using earlier P 0 ord ⟨i, by simpa using i.isLt⟩ j (by simpa [Line.same] using hj)
  · obtain ⟨vs, -, h⟩ := exists_holds E w s P 0 0 ord
    exact ⟨vs, fun i => by simpa using h ⟨i, by simpa using i.isLt⟩⟩
theorem solved : Solved := fun C α => by
  obtain ⟨len, ord, nodup, inside⟩ := counted
  obtain ⟨a, b, c⟩ := of_ordered (Q := program C α) (by rw [program]) ord
  exact ⟨a.trans len, b, nodup, (a.trans len).symm ▸ inside, c⟩
end Graupel.Proof.Noise.Slots.Wit
