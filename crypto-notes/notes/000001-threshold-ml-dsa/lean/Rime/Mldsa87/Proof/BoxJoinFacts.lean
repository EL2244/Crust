import Rime.Mldsa87.Proof.BoxPlan
import Rime.Proof.Box.OneJoinBase
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
structure Facts : Prop where
  (V : 0 < ρ.V) (D : ρ.L ≠ 0) (Dq : (ρ.L : Fq) ≠ 0) (t : 1 ≤ ρ.t) (C : W.C ⊆ C'.1)
  (w : ∀ k, 1 ≤ k → k ≤ min ρ.t (ρ.n - ρ.t + 1) → k ∣ ρ.L) (M : 1 ≤ ρ.M) (φ : 0 ≤ O.φ ∧ O.φ ≤ 1)
  (good : ∀ A, Both ρ A → Lemmas.OneRound.Lat.Good ρ.V A)
end Rime.Mldsa87.Box.Join
