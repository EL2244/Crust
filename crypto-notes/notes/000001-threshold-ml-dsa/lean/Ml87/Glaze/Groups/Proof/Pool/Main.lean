import Ml87.Glaze.Groups.Proof.Pool.Top
import Ml87.Glaze.Groups.Proof.Pool.Simulated
import Ml87.Glaze.Groups.Proof.Pool.Layered
import Ml87.Glaze.Groups.Proof.Pool.CountsCaller
import Ml87.Glaze.Groups.Proof.Pool.Counts
import Ml87.Glaze.Groups.Proof.Pool.Private
import Ml87.Glaze.Groups.Proof.Pool.Split
import Ml87.Glaze.Groups.Proof.Pool.Tied
import Ml87.Glaze.Groups.Proof.Pool.Early
import Ml87.Glaze.Groups.Proof.Pool.Dup
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.Main` for keys on small groups.
/-! # The pool realizes the check -/
namespace Glaze.Game.Joined
open Hybrid

theorem realizes : Realizes := realizes_of layered costs privatePads Hybrid.tosses Hybrid.split Hybrid.clash Hybrid.reused Hybrid.tied Hybrid.early Hybrid.dup Hybrid.simulated Hybrid.counts

end Glaze.Game.Joined
