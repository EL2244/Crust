import Refine.MoulinMajorityFull.Solvers.Claims
import Refine.MoulinMajorityFull.Solvers.Main
import Refine.MoulinMajorityFull.KeyOnly.Main
import Refine.MoulinMajorityFull.KeyOnly.Stock.Main
import Refine.MoulinMajorityFull.Main.Held
/-! # The claims at circuits, on the translated Signer: the theorem -/
namespace Refine.MoulinMajorityFull
open moulin_majority_full.ring (heldExt_tables heldExt_laws)
theorem circuit_claims : OnSigner := fun hw =>
  have h (E hE laws N) : CircuitClaims E N := ⟨bound_signer_at_circuits hw E hE laws N, bound_signer_over_light hw E hE laws N,
    bound_signer_key_only hw E hE laws N, bound_signer_key_only_at_circuits hw E hE laws N, stock_from_stock hw E hE laws N⟩
  ⟨h, fun C N => h _ (heldExt_tables C) (heldExt_laws C) N⟩
end Refine.MoulinMajorityFull
