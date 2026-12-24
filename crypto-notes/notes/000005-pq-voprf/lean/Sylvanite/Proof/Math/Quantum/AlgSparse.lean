import Sylvanite.Spec.Math.Quantum.AlgSparse
import Sylvanite.Proof.Math.Quantum.AlgAdv
import Sylvanite.Proof.Math.Quantum.G9Glue
import Sylvanite.Proof.Math.Quantum.PlayHard
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Quantum.Sparse
/-!
The reduction on a sorted list of at most `T` database entries has the law of the lazily run program when its queries
are few enough.
-/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q Y K α : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Reg Q} [LinearOrder K] (κ : M.D ↪ K) (T : ℕ)

theorem eval_freeS {c : Prog R M (Q ⊕ Y) (SumR R RY) α} {n} (hc : c.Cost (weight 1 fun _ => 0) n)
    (hn : 2 * n < T) (L) (d : α) (G : ∀ y, RY y) :
    (freeS κ T c L d).den.eval G = (lazily c L).eval G := by
  have h := den_runS (κ := κ) (fun e : Empty => e.elim) (fun y (u : Unit) => PMF.pure (G y, u))
    (cost_swaps (cost_ops _ _ ((hc.smul 2).mono_weight fun x => by
      rcases x with (_ | _) | _ | _ <;> exact le_rfl) L)) hn ()
  rw [eval_eq_run, eval_eq_run] at h
  have h' := congrArg (PMF.map Prod.fst) h
  simp only [PMF.map_comp, Function.comp_def] at h'
  erw [PMF.map_id, PMF.map_id] at h'
  rw [← eval_free c L d, freeS, free, Algo.den, Algo.den, den_map', den_map', eval_map, eval_map, h']

end Quantum

end Sylvanite
