import Sylvanite.Spec.Concrete
import Sylvanite.Spec.Lemmas.Math.Privacy.Close
/-!
Resampling of the streams behind a matrix: for each entry, a uniform stream that the sampler reads as that entry's
values.
-/
open ENNReal PMF
namespace Sylvanite
open Privacy

open Classical in
/-- A uniform `x` with `f x = some y`; any `x` if there is none. -/
noncomputable def fibre {X Y : Type} [Fintype X] [Nonempty X] (f : X → Option Y) (y : Y) : PMF X :=
  if h : (Finset.univ.filter fun x => f x = some y).Nonempty then uniformOfFinset _ h
  else uniformOfFintype X

namespace Consts
variable {P : Params} (C : Consts P)
/-- For each entry, a stream that the sampler reads as that entry's values. -/
noncomputable def resample (A : P.MatA) : PMF (Fin P.n × Fin P.n → Strm C.B) :=
  piPMF fun ij => fibre C.unifN (C.intt.symm (A ij.1 ij.2))

end Consts
end Sylvanite
