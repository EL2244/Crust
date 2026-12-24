import Gyre.Party.Statement.Wide
/-! # The width of masks that a proof is about -/
namespace Gyre.Party.Bridge
class Width where wide : Bool
abbrev wd [W : Width] : Bool := W.wide
/-- The circuit of that width. -/
noncomputable abbrev su [Width] : Engine.Suite := suiteOf wd
end Gyre.Party.Bridge
