import Glaze.Finer.Game.Proof.Pool.Top
import Glaze.Finer.Game.Proof.Pool.Simulated
import Glaze.Finer.Game.Proof.Pool.Layered
import Glaze.Finer.Game.Proof.Pool.CountsCaller
import Glaze.Finer.Game.Proof.Pool.Counts
import Glaze.Finer.Game.Proof.Pool.Private
import Glaze.Finer.Game.Proof.Pool.Tossed
import Glaze.Finer.Game.Proof.Pool.Split
import Glaze.Finer.Game.Proof.Pool.Flags
import Glaze.Finer.Game.Proof.Pool.Total
import Glaze.Finer.Game.Proof.Pool.Early
-- A copy of `Glaze.Game.Proof.Pool.Most` for cells of 11 bits and more signers.
/-! # All hops but the one on ready pools -/
namespace Glaze.Game.Hybrid

theorem realizes_of_unready (h : Unready) : Realizes :=
  realizes_of layered costs privatePads tossed split clash reused total early h simulated counts

end Glaze.Game.Hybrid
