import Rime.BoundSessions.Proof.Sessions.ByteClean
import Rime.BoundSessions.Proof.Sessions.Spec
import Rime.Proof.HashBytes.Join
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Shared.Games Common Rime.Keygen
open Rime.Bound (Choice pos_under pos_counted pos_quantum row_sizes)
variable {ρ : Rime.Row} (hl : ρ ∈ allowed) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld : Fin ρ.n}
  (f : Bound.Fit C' ld) {x : Choice} (ok : x.Ok)
include hl f ok
omit hl f ok
theorem rows_few : ∀ ρ ∈ allowed, ρ.n ≤ 5 ∧ ρ.t ≤ 5 ∧ ρ.K ≤ 900 := by decide +kernel
theorem Whole.few (ρ : Rime.Row) (W : World ρ.n) : Rime.Whole.Few (Sg ρ W) (Share.work ρ) :=
  Rime.Whole.few_mono (fewMasked ρ W) (by unfold Share.work; nlinarith)
end Rime.BoundSessions
