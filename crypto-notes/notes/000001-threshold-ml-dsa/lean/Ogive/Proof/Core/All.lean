import Ogive.Proof.Core.Starts
import Ogive.Proof.Core.FewBad
import Ogive.Proof.Core.Exact
import Ogive.Proof.Core.Fresh
import Ogive.Proof.Core.Early
import Ogive.Proof.Core.Reject
import Ogive.Proof.Core.LoopOne
import Ogive.Proof.Core.Loops
import Ogive.Proof.Core.Keys
import Ogive.Proof.Core.Solves
import Ogive.Proof.Core.Calls
/-! # The core theorem, and what it gives to both forms -/
namespace Ogive
theorem Core.tuples : Core.Tuples := Core.tuples_of Core.freshens Core.early
theorem Core.loops : Core.Loops := Core.loops_of Core.loopOne
theorem Core.bound (fresh : FreshInputs) (grid : GridDraws) : Core.Bound :=
  Core.bound_of fresh grid Core.starts Core.exacts Core.tuples Core.rejects Core.loops Core.keys Core.solves
theorem Three.coreStep_from (fresh : FreshInputs) (grid : GridDraws) (snd : Three.Sounds) (near : Three.Nears) : Three.CoreStep :=
  Three.coreStep_of (Core.bound fresh grid) fewBad snd near
theorem Pairs.coreStep_from (fresh : FreshInputs) (grid : GridDraws) (snd : Pairs.Sounds) : Pairs.CoreStep :=
  Pairs.coreStep_of (Core.bound fresh grid) fewBad snd
end Ogive
