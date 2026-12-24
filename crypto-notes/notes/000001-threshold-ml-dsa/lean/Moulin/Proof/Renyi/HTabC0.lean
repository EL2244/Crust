import Moulin.Proof.Renyi.HTabMDefs
import Moulin.Proof.Renyi.HTabN

namespace Moulin.Proof.Renyi.H.Htab

set_option maxRecDepth 400000 in
theorem nlit_eq : unpackD 18 15 (pmfP 18) = Nlit := by decide +kernel

end Moulin.Proof.Renyi.H.Htab
