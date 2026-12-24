import Freshet.Dealing.Proof.Vouch
import Freshet.Dealing.Proof.RealToLazy
import Freshet.Dealing.Proof.LazyViews.Moves
import Freshet.Dealing.Proof.Naming
import Freshet.Dealing.Proof.Counts
/-! # The simulation, from its steps: vouches, the real game to the lazy game, the lazy game to the views, and the names -/
namespace Freshet.Dealing

theorem simulates_of_bad (h : BadStep) : Simulates :=
  simulates_of vouchStep (agree_of realToLazy lazyToViews) h namingStep playingDraws

end Freshet.Dealing
