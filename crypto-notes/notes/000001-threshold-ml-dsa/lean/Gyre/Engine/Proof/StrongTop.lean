import Gyre.Engine.Proof.StrongJoin
import Gyre.Engine.Proof.Top
import Gyre.Engine.Proof.Release
import Gyre.Engine.Proof.Other
/-! # The strong form: the theorems -/
namespace Gyre.Engine.Strong

theorem realizes : Realizes := realizes_of thetaExists step_parts_twin stepRelease stepOther
theorem unforgeable : Unforgeable := unforgeable_of realizes
end Gyre.Engine.Strong
