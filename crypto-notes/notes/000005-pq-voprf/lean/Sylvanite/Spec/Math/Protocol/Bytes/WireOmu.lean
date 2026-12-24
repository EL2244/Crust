import Sylvanite.Spec.WireGames
import Sylvanite.Spec.Math.Protocol.Bytes.Strings
import Sylvanite.Spec.Math.Protocol.Bytes.KidOmu
/-! The typed forgery that a forgery on byte strings parses to. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite

namespace Seeding
open Suite Bridge _root_.Sylvanite.Comp
variable {S : Suite} (W : S.Codec)
open Classical in
/-- The typed forgery, or an empty one if some string is not an encoding. -/
noncomputable def parseFg (t₀ : S.H.Tag) (fg : WForgery S) : S.Forgery :=
  if h : ∃ g : S.Forgery, fg = (W.tag g.1, g.2.map fun io => (W.input io.1, io.2)) then h.choose
  else (t₀, [])

end Seeding
end Sylvanite
