import ExactSeeds.Proof.FurtherClose
import ExactSeeds.Proof.FurtherOften
/-! # Releases lie within `2^-70` of stock signatures, under either premise on the key and the hash -/
namespace ExactSeeds.Proof
/-- **Within `2^-70`.** -/
theorem close : Further.Close := close_of often
end ExactSeeds.Proof
