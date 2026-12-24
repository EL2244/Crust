import NistP.GoSmall.Trace.Link.All
import NistP.GoSmall.Trace.Main
import NistP.GoSmall.Words.BitsShapes
import NistP.GoSmall.Words.PlanesCode
/-! # The sizes for which texts are proved -/
namespace NistP.GoSmall.Trace.Link

def sizes : Sizes := ⟨Words.Bits.shapes.map (·.2), Words.Planes.touches⟩

end NistP.GoSmall.Trace.Link
