import Refine.Glaze.Carried
import Refine.Glaze.Proof.Chunks.Main
/-! # The stream of the coefficients, charged by what is read -/
namespace Refine.Glaze.Carried
open Play

theorem chunked : Play.Chunked := Play.chunked fun _ => Play.apart

end Refine.Glaze.Carried
