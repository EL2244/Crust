import Ml87.Glaze.Joined.Proof.Pool.Top
import Ml87.Glaze.Joined.Proof.Pool.Simulated
import Ml87.Glaze.Joined.Proof.Pool.Layered
import Ml87.Glaze.Joined.Proof.Pool.CountsCaller
import Ml87.Glaze.Joined.Proof.Pool.Counts
import Ml87.Glaze.Joined.Proof.Pool.Private
import Ml87.Glaze.Joined.Proof.Pool.Split
import Ml87.Glaze.Joined.Proof.Pool.Tied
import Ml87.Glaze.Joined.Proof.Pool.Early
import Ml87.Glaze.Joined.Proof.Pool.Dup
-- A copy of `Glaze.Joined.Proof.Pool.Main` at the constants of ML-DSA-87.
/-! # The pool realizes the check -/
namespace Glaze.Game.Joined
open Hybrid

theorem realizes : Realizes := realizes_of layered costs privatePads Hybrid.tosses Hybrid.split Hybrid.clash Hybrid.reused Hybrid.tied Hybrid.early Hybrid.dup Hybrid.simulated Hybrid.counts

end Glaze.Game.Joined
