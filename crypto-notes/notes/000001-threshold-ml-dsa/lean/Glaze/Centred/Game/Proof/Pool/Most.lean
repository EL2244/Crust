import Glaze.Centred.Game.Proof.Pool.Top
import Glaze.Centred.Game.Proof.Pool.Simulated
import Glaze.Centred.Game.Proof.Pool.Layered
import Glaze.Centred.Game.Proof.Pool.CountsCaller
import Glaze.Centred.Game.Proof.Pool.Counts
import Glaze.Centred.Game.Proof.Pool.Private
import Glaze.Centred.Game.Proof.Pool.Tossed
import Glaze.Centred.Game.Proof.Pool.Split
import Glaze.Centred.Game.Proof.Pool.Flags
import Glaze.Centred.Game.Proof.Pool.Total
import Glaze.Centred.Game.Proof.Pool.Early
-- A copy of `Glaze.Game.Proof.Pool.Most` for lists of rows, files and three widths.
/-! # All hops but the one on ready pools -/
namespace Glaze.Game.Hybrid

theorem realizes_of_unready (h : Unready) : Realizes :=
  realizes_of layered costs privatePads tossed split clash reused total early h simulated counts

end Glaze.Game.Hybrid
