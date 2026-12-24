import Glaze.Game.Proof.Pool.Top
import Glaze.Game.Proof.Pool.Simulated
import Glaze.Game.Proof.Pool.Layered
import Glaze.Game.Proof.Pool.CountsCaller
import Glaze.Game.Proof.Pool.Counts
import Glaze.Game.Proof.Pool.Private
import Glaze.Game.Proof.Pool.Tossed
import Glaze.Game.Proof.Pool.Split
import Glaze.Game.Proof.Pool.Flags
import Glaze.Game.Proof.Pool.Total
import Glaze.Game.Proof.Pool.Early
/-! # All hops but the one on ready pools -/
namespace Glaze.Game.Hybrid

theorem realizes_of_unready (h : Unready) : Realizes :=
  realizes_of layered costs privatePads tossed split clash reused total early h simulated counts

end Glaze.Game.Hybrid
