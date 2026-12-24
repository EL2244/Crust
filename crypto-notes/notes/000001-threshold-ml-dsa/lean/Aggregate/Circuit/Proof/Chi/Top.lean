import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row

open Finset Polynomial

namespace Aggregate.Circuit.Chi

theorem root_powers {K : Type*} [Field K] (f : K[X]) [hf : Fact (Irreducible f)] (hm : f.Monic) {n : ℕ}
    (hn : f.natDegree = n) : LinearIndependent K (fun i : Fin n => AdjoinRoot.root f ^ (i : ℕ)) := by
  have h := linearIndependent_pow (K := K) (AdjoinRoot.root f)
  rw [AdjoinRoot.minpoly_root hf.out.ne_zero, hm.leadingCoeff, inv_one, C_1, mul_one, hn] at h
  exact h

theorem pair_of_powers {K E : Type*} [Field K] [Field E] [Algebra K E] {Y : E} {n : ℕ} (hn : 2 ≤ n)
    (h : LinearIndependent K (fun i : Fin n => Y ^ (i : ℕ))) : LinearIndependent K ![(1 : E), Y] := by
  have h2 := h.comp (Fin.castLE hn) (Fin.castLE_injective _)
  have e : ((fun i : Fin n => Y ^ (i : ℕ)) ∘ Fin.castLE hn) = ![(1 : E), Y] := by
    funext i; fin_cases i <;> simp
  rwa [e] at h2

end Aggregate.Circuit.Chi
