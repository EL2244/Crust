import Ml87.Glaze.Centred.Game.Proof.Pool.Top
import Ml87.Glaze.Centred.Game.Proof.Pool.Simulated
import Ml87.Glaze.Centred.Game.Proof.Pool.Layered
import Ml87.Glaze.Centred.Game.Proof.Pool.CountsCaller
import Ml87.Glaze.Centred.Game.Proof.Pool.Counts
import Ml87.Glaze.Centred.Game.Proof.Pool.Private
import Ml87.Glaze.Centred.Game.Proof.Pool.Tossed
import Ml87.Glaze.Centred.Game.Proof.Pool.Split
import Ml87.Glaze.Centred.Game.Proof.Pool.Flags
import Ml87.Glaze.Centred.Game.Proof.Pool.Total
import Ml87.Glaze.Centred.Game.Proof.Pool.Early
-- A copy of `Glaze.Centred.Game.Proof.Pool.Most` at the constants of ML-DSA-87.
/-! # All hops but the one on ready pools -/
namespace Glaze.Game.Hybrid

theorem realizes_of_unready (h : Unready) : Realizes :=
  realizes_of layered costs privatePads tossed split clash reused total early h simulated counts

end Glaze.Game.Hybrid
