import Refine.LargeEngine.Proof.Calls.Laws
import Refine.LargeEngine.Proof.Laws
/-! Each ring has an instance of the laws. -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof
theorem some_base [Fact Words64] (ρ : Ring) : ∃ (Self : Type) (ty : UScalarTy) (B : base.Base Self (UScalar ty)), Laws B ρ := by
  cases ρ
  exacts [⟨_, _, _, lawsBit⟩, ⟨_, _, _, lawsSmall⟩, ⟨_, _, _, lawsWide⟩, ⟨_, _, _, lawsQ⟩, ⟨_, _, _, lawsHuge⟩]

end Refine.LargeEngine.Calls
