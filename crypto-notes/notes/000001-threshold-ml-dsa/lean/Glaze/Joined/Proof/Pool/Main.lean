import Glaze.Joined.Proof.Pool.Top
import Glaze.Joined.Proof.Pool.Simulated
import Glaze.Joined.Proof.Pool.Layered
import Glaze.Joined.Proof.Pool.CountsCaller
import Glaze.Joined.Proof.Pool.Counts
import Glaze.Joined.Proof.Pool.Private
import Glaze.Joined.Proof.Pool.Split
import Glaze.Joined.Proof.Pool.Tied
import Glaze.Joined.Proof.Pool.Early
import Glaze.Joined.Proof.Pool.Dup
/-! # The pool realizes the check -/
namespace Glaze.Game.Joined
open Hybrid

theorem realizes : Realizes := realizes_of layered costs privatePads Hybrid.tosses Hybrid.split Hybrid.clash Hybrid.reused Hybrid.tied Hybrid.early Hybrid.dup Hybrid.simulated Hybrid.counts

end Glaze.Game.Joined
