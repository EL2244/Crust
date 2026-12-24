import Refine.SeedEngineFirm.Proof.Desk.Round
import Refine.SeedEngineFirm.Proof.Desk.Serve
/-! # The claims on the coordinator of a firm batch or run -/
namespace Refine.SeedEngineFirm.Proof

theorem desksStart (_ : Below) : DesksStart := Desk.starts
theorem relaysFirm (B : Below) : RelaysFirm := Desk.relays B
theorem desksServe (B : Below) : DesksServe := Desk.serves B
theorem oneChainFirm : OneChainFirm := Desk.oneChain

end Refine.SeedEngineFirm.Proof
