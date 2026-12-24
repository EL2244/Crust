import Refine.GraupelFhe.Proof.Claims
import Refine.GraupelFhe.Proof.Engine
/-! # The crate graupel-fhe refines the model: top theorems -/
namespace Refine.GraupelFhe

theorem refines : Claim := ⟨tables, arithmetic, difference, sharing, readings, locks, nonces⟩

theorem engine_is_evaluator : Assembles := assembles

end Refine.GraupelFhe
