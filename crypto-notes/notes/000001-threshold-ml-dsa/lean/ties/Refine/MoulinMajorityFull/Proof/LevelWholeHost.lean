import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.PlanBits
import Refine.MoulinMajorityFull.Proof.StreamHash
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Model.Bytes.Approvals
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority
open Moulin.Proof.Box
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Moulin.Proof.Box (X)
variable {G : Setup} {β β' : Type} (k : Kit G) (l : LayerOutput G β → State G → X Bool) (l' : LayerOutput G β' → State G → X Bool)

theorem core_inner_eq {Z₀ : Type} (V₀ : Z₀ → Type) : (core (G := G) l).inner V₀ = (core (G := G) l').inner V₀ := by
  funext y t; rcases y with y | z
  · rfl
  · rfl
theorem vaultCore_host_eq : ((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core l)).host =
    ((vault (G := G) false (Party G → Bytes) (LayerOutput G β')).comp (core l')).host := by
  show Law.nest _ _ = Law.nest _ _
  rw [core_inner_eq l l']
  rfl
theorem vaultCore_inner_eq {Z₀ : Type} (V₀ : Z₀ → Type) :
    ((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core l)).inner V₀ =
      ((vault (G := G) false (Party G → Bytes) (LayerOutput G β')).comp (core l')).inner V₀ := by
  funext y t; rcases y with y | z
  · show right (((vault (G := G) false (Party G → Bytes) (LayerOutput G β)).comp (core l)).host y t) =
      right (((vault (G := G) false (Party G → Bytes) (LayerOutput G β')).comp (core l')).host y t)
    rw [vaultCore_host_eq l l']
    rfl
  · rfl
theorem above_host_eq : (above k l).host = (above k l').host := by
  show Law.nest _ _ = Law.nest _ _
  rw [vaultCore_inner_eq l l']
  rfl
theorem onBytes_host_eq : (onBytes k l).host = (onBytes k l').host := by
  show Law.nest _ _ = Law.nest _ _
  rw [above_host_eq k l l']
  rfl
end Refine.MoulinMajorityFull.Level
