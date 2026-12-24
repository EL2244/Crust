import Sylvanite.Witness.Quantum.SanityOracle
/-! A superposition outlasts a classical call. -/
open Sylvanite Sylvanite.Quantum Sylvanite.Final
namespace Sylvanite.Witness.QCall

/-- Query, one classical call, measure. -/
noncomputable def kickCall : Prog (fun _ : Bool => Bool) (kickReg Bool) Bool (fun _ => Bool) (Fin 2) :=
  .query (.inl (.query kick)) fun _ => .query (.inr false) fun _ => .query (.inl (.act deutschI)) .pure
/-- Deutsch's program still tells the balanced function. -/
theorem survives_call : (den Comp.ask kickCall).eval id = PMF.pure 1 := by
  obtain ⟨H', e, h'⟩ := eval_readAll_mem (R := fun _ : Bool => Bool) id (kickReg Bool).D.toList
  obtain rfl : H' = id := funext fun x => h' x (Finset.mem_toList.2 (Finset.mem_univ x))
  have k : ∀ H : Bool → Bool, (deutschI.K (parity H)).mulVec (signed H).1 = (signed H).1 := fun H => by
    funext ⟨a, b⟩
    cases h0 : H false <;> cases h1 : H true <;> cases a <;> cases b <;>
      simp [deutschI, Instr.projective, parity, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, signed, sgn, h0, h1] <;> ring
  simp only [den, kickCall, Comp.sim_query, step, Comp.eval_map, Comp.eval_bind, e, PMF.pure_map, PMF.pure_bind,
      Comp.eval_coin, Comp.eval_ask, perm_kick]
  erw [Comp.sim_query, Comp.eval_bind, Comp.eval_coin, deutschI.born_of_unit _ _ _ (k id), PMF.pure_bind]; exact PMF.pure_map _ _

end Sylvanite.Witness.QCall
