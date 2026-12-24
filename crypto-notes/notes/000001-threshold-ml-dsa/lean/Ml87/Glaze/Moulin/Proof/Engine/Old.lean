import Ml87.Glaze.Moulin.Engine.Ring
-- A copy of `Moulin.Proof.Engine.Old`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
abbrev q : ℕ := P
abbrev Fq := Fp
abbrev dot (x y : O) : O := x * y
end Moulin.Engine
