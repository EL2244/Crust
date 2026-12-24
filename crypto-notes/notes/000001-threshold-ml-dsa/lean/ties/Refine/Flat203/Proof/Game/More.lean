import Refine.Flat203.Proof.Game.Held
import Refine.Flat.Proof.Game.Mean
import Refine.Flat.Proof.Game.OnCode
import Refine.Flat203.Statement.HeldQuantum
/-! # The mean over the streams, and quantum adversaries, on held keys at 203 bits -/
namespace Refine.Flat203
open _root_.Aggregate Refine.Flat

theorem averaged_of (whole : WholeBound) (half : HalfBound) : Averaged := fun b U n _ _ =>
  ⟨fun A hA => averaged_le A id (wholeE b) _ fun T => (whole b U n).2 T _ fun pk => moved_calls A id _ (hA pk),
    fun A hA => averaged_le A id (halfE b) _ fun T => (half b U n).2 T _ fun pk => moved_calls A id _ (hA pk)⟩
theorem shadows_of (carried : Carried) : Shadows := fun b r a e ha he =>
  ⟨@fun i j => digestOnCode_of (fun U A => @(carried b U r).1 i A) (@Flat3.readers b i j a e ha he).1,
    fun T i j => plainOnCode_of (fun U A => @(carried b U r).2.1 T i A) ((@Flat3.readers b i j a e ha he).2 _),
    @fun i j => digestOnCode_of (fun U A => @(carried b U r).2.2.1 i A) (@Half.readers _ b i j a e ha he).1,
    fun T i j => plainOnCode_of (fun U A => @(carried b U r).2.2.2 T i A) ((@Half.readers _ b i j a e ha he).2 _)⟩

end Refine.Flat203
