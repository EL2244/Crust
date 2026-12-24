import Refine.Ogive.Proof.Chain.Call
import Refine.Ogive.Proof.Chain.Flags
/-! # chain.rs -/
namespace Refine.Ogive
theorem chain_claims [ogive.Ext] {φ : Fns} (hX : Computes φ) : ChainClaims φ IsKeeper :=
  ⟨fun _ _ b h => Chain.flags_spec hX h b, fun _ _ b h => Chain.call_spec h b⟩
end Refine.Ogive
