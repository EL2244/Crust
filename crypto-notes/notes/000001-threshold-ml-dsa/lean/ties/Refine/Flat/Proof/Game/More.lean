import Refine.Flat.Proof.Game.One
import Refine.Flat.Proof.Game.Mean
import Refine.Flat.Proof.Game.OnCode
import Refine.Flat.Statement.Quantum
/-! # The mean over the streams, and quantum adversaries, at 142 bits -/
namespace Refine.Flat
open _root_.Aggregate Aggregate.Flat

theorem averaged_of (bound : Bound) : Averaged := fun b U n _ _ A hA =>
  averaged_le A id (extracted b) _ fun T => (bound b U n).2.2 T _ fun pk => moved_calls A id _ (hA pk)
theorem shadows_of (carried : Carried) : Shadows := fun b r a e ha he =>
  have h := Aggregate.Flat.readers b a e ha he
  ⟨fun T i j => plainOnCode_of (fun U A => (carried b U r).1 T A) (@h.1 i j),
    @fun i j => digestOnCode_of (fun U A => @(carried b U r).2.1 i A) (@h.2 i j).1,
    fun T i j => plainOnCode_of (fun U A => @(carried b U r).2.2 T i A) ((@h.2 i j).2 _)⟩

end Refine.Flat
