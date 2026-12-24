-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegGame
import Refine.Flat.Proof.Game.Mean
import Refine.Flat.Proof.Game.OnCode
import Refine.FlatRegistered.Statement.RegisteredQuantum
/-! # The mean over the streams, and quantum adversaries, in the registered form -/
namespace Refine.FlatRegistered.Listed
open _root_.Aggregate Refine.Flat

theorem averaged_of (bound : Bound) : Averaged := fun b U n _ _ A hA =>
  averaged_le A id (extracted b) _ fun T => (bound b U n).2 T _ fun pk => moved_calls A id _ (hA pk)
theorem readers : Registered.Readers suite := by first | exact Registered.readers.1 | exact Registered.readers.2
theorem shadows_of (carried : Carried) : Shadows := fun b r a e ha he =>
  ⟨@fun i j => digestOnCode_of (fun U A => @(carried b U r).1 i A) (@readers b i j a e ha he).1,
    fun T i j => plainOnCode_of (fun U A => @(carried b U r).2 T i A) ((@readers b i j a e ha he).2 _)⟩

end Refine.FlatRegistered.Listed
