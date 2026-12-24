import MoulinUnaided.Proof.Whole.Flat.OneHost
import MoulinUnaided.Proof.Whole.Flat.OneNumU
import MoulinUnaided.Proof.Whole.Flat.OneTop
import MoulinUnaided.Proof.Whole.Flat.Share
open MoulinUnaided.Whole.Lines
namespace MoulinUnaided.Whole.Real
theorem fitting : Fits := fun G _ l k last =>
  ⟨fun _ => lawful l k.base last (Parts.low.fits G k.nb), shares l k.base last, world_counts l k.base last⟩
theorem claims_of (S : Splits) (P : Passing) : Claims :=
  ⟨bound_of fitting S P, hidden_of fitting S P, silent, host, figure_of (bound_of fitting S P) (hidden_of fitting S P) silent⟩
end MoulinUnaided.Whole.Real
