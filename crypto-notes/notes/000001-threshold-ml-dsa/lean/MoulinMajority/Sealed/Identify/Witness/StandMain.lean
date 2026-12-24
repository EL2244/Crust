import MoulinMajority.Sealed.Identify.Witness.StandRun
/-! # The witnesses for a batch that stands beside a corrupt party -/
namespace MoulinMajority.Sealed.Identify.Witness
theorem stands_beside_dealer : StandsBesideDealer := Standing.besideDealer
theorem stands_beside_signer : StandsBesideSigner := Standing.besideSigner
end MoulinMajority.Sealed.Identify.Witness
