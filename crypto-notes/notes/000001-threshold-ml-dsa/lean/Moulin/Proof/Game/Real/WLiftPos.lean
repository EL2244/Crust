import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Proof.Packed.Base
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
open Moulin.Proof.Box (Ora X)

theorem lift_fixed_sub_lazy {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (g : (z : Z) → V z)
    (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) (T : Tab V) (hT : Agrees T g) :
    (fixed g p).support ⊆ (lazy ν p T).support := by
  induction p generalizing T with
  | ret a => exact subset_rfl
  | draw q f ih =>
    rw [lazy_draw]
    show ((q.bind fun b => fixed g (f b)).support) ⊆ _
    rw [PMF.support_bind, PMF.support_bind]
    exact Set.iUnion₂_mono fun b _ => ih b T hT
  | ask z f ih =>
    show (fixed g (f (g z))).support ⊆ _
    cases e : T z with
    | some v =>
      rw [lazy_ask_some f e, ← hT z v e]
      exact ih (g z) T hT
    | none =>
      rw [lazy_ask_none f e, PMF.support_bind]
      refine (ih (g z) (update T z (some (g z))) ?_).trans (Set.subset_biUnion_of_mem (u := fun v => (lazy ν (f v) (update T z (some v))).support) (hg z))
      intro z' v' h'
      by_cases hz : z' = z
      · subst hz; simp at h'; exact h'
      · rw [update_of_ne hz] at h'; exact hT z' v' h'

end MoulinMajority.ByteMove.Wit
