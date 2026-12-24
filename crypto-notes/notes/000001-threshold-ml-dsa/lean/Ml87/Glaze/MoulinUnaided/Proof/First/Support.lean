import Ml87.Glaze.Moulin.Statement.Field
import Ml87.Common.Dist
import Ml87.Glaze.Moulin.Statement.Sampler
import Ml87.Glaze.Common.Hardness
import Ml87.Common.MLDSA
import Common.Hops.Game
import Common.Threshold
import Ml87.Glaze.Common.Tools.Norm
import Ml87.Glaze.Common.Tools.Ring
import Ml87.Glaze.Common.Tools.RingConj
import Common.Channels.Statement.Board
import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.MoulinUnaided.Proof.First.Hosts
import Ml87.Glaze.Common.Tools.Calls
import MoulinUnaided.Proof.First.Logs
import Common.Channels.Statement.Wire
import Common.Threshold.Abort
-- A copy of `MoulinUnaided.Witness.Main`, cut to what is used here, with no constant changed.
/-! # A result under one table is a result under lazy draws -/
noncomputable section
namespace MoulinUnaided.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
theorem mem_lazy {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z} (h : ∀ z, g z ∈ (ν z).support)
    {p : Prog Z V α} {a : α} (m : a ∈ (fixed g p).support) (T) (hT : ∀ z v, T z = some v → v = g z) : a ∈ (lazy ν p T).support := by
  induction p generalizing T with
  | ret => exact m
  | draw q k ih => obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b m T hT⟩
  | ask z k ih =>
    unfold lazy
    split
    · rename_i v e; obtain rfl := hT z v e; exact ih _ m T hT
    · refine (PMF.mem_support_bind_iff ..).2 ⟨g z, h z, ih _ m _ fun z' v e => ?_⟩
      by_cases e' : z' = z
      · subst e'; rw [update_self] at e; exact (Option.some.inj e).symm
      · exact hT z' v ((update_of_ne e' ..).symm.trans e)
end MoulinUnaided.Witness
