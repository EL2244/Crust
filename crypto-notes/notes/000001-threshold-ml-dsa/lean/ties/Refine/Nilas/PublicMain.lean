import Refine.Nilas.Main
import Refine.Nilas.Proof.Public
/-! # The bound on the code, for a host that signs other strings by the public call -/
namespace Refine.Nilas
theorem publicSame : Public.Same := Public.same
theorem publicAtRows : Public.AtRows := Public.atRows_of secureAtRows secureRules
end Refine.Nilas
