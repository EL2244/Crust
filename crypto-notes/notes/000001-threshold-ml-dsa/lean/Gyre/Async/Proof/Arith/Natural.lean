import Gyre.Async.Proof.Arith.NaturalBase
open Common

noncomputable section
namespace Gyre.Async.Arith
namespace Natural
open Finset
variable {S S' : Type} [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']
  {φ : S →ₗ[Fq] S'} (h : φ 1 = 1) (A : Mat)
include h
attribute [local irreducible] passing

theorem image_keygen : Image φ (Option.map fun key => (φ ∘ key.1, key.2)) (keygen A) (keygen A) := by
  unfold keygen
  refine bind (image_fresh _) fun a => bind (image_product h rfl rfl) fun a2 =>
    bind_open (image_multiply rfl rfl (comp_zero φ)) fun cube => ?_
  rcases passing 5632 fun x => cube x ≠ 0 with _ | place
  · exact .ret none
  dsimp -zeta only
  extract_lets trit coef s1 trit' coef' s1'
  have htrit i : φ (trit i) = trit' i := by simp only [trit, trit', map_smul, map_sub, map_nth]
  have hcoef c : φ (coef c) = coef' c := by simp only [coef, coef', map_add, map_nsmul, htrit]
  have hs1 : φ ∘ s1 = s1' := funext fun c => hcoef c
  refine bind_open (image_reveal ?_) fun t => ret (by rw [← hs1]; rfl)
  rw [comp_add, comp_app, hs1]
  exact congrArg _ (funext fun c => hcoef _)

end Natural

end Gyre.Async.Arith
