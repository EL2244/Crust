import Common.Laws
import Graupel.Proof.Signer.CGateRing
noncomputable section
namespace Graupel.Proof.Signer.Gate
open Classical Finset
open Shared.Mldsa.MoulinTracked

theorem auto_zero (c : Challenge) : polyMul c (polyConj c) 0 = ∑ k, c k ^ 2 := by
  have h := sq_times c (fun k => if k = 0 then 1 else 0)
  have e : polyMul c (fun k => if k = 0 then 1 else 0) = c := by
    funext k
    simp [polyMul]
  have e' : polyMul (fun k : Fin 256 => if k = 0 then (1 : ℤ) else 0) (polyConj fun k => if k = 0 then 1 else 0) =
      fun k => if k = 0 then 1 else 0 := by
    have : (polyConj fun k : Fin 256 => if k = 0 then (1 : ℤ) else 0) = fun k => if k = 0 then 1 else 0 := by
      funext k
      by_cases hk : k = 0 <;> simp [polyConj, hk]
    rw [this]
    funext k
    simp [polyMul]
  rw [e, e'] at h
  simpa using h.symm

end Graupel.Proof.Signer.Gate
