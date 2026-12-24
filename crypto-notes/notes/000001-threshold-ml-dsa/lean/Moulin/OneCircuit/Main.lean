import Moulin.OneCircuit.Statement
import Moulin.IdealSigner.Proof.Ties
/-! # One circuit under two sets of names: the theorem -/
namespace Moulin
open IdealSigner in
theorem one_circuit : OneCircuit.Claim := by
  have e : OneCircuit.row = fun k => (cls k).row := funext fun k => by cases k <;> rfl
  refine ⟨key_eq, fun k s => ?_, fun k s => ?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, nonce_eq, rfl, e ▸ dither_eq, e ▸ lift_eq, rfl, rfl,
    fun _ _ h k => e ▸ pick_eq h (cls k), e ▸ tilt_eq, fun k => by cases k <;> rfl, fun k => funext (e ▸ rate_eq k)⟩
  · simp only [e, Proof.Passes, Proof.Rows.gram'_eq]; cases k <;> exact Iff.rfl
  · simp only [e, Proof.bits, Proof.Rows.gram'_eq]; cases k <;> rfl
end Moulin
