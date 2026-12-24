import Refine.RimeOpen.Abs
import Refine.RimeOpen.Proof.Base
/-! # One reading of an open row for all proofs -/
namespace Rime.Tie.OpenTie
open rime
theorem HoldsPlace.isPlace {x : params.Place} {P : Place} (h : HoldsPlace x P) : IsPlace x P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem IsLine.isRowOpen {r : params.Row} {ℓ : Line} (h : IsLine r ℓ) : IsRowOpen r ℓ :=
  ⟨h.mem, h.suite, h.bound, h.wanted, h.level, h.t, h.n, h.piece, h.attempts, h.hidden, h.tilt, h.off,
    h.places.imp fun _ _ x => x.isPlace, h.bases, h.filter, h.d⟩
end Rime.Tie.OpenTie
