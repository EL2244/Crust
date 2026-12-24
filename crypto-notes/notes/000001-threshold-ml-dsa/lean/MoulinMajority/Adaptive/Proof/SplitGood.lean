import MoulinMajority.Adaptive.Proof.SplitFront
import MoulinMajority.Adaptive.Proof.SplitBook
/-! # Both invariants together -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {z z' : Stand G}

def Good (g : Oracles) (z : Stand G) : Prop := ∃ l, Front z l ∧ Book g l z.fallen z.s
theorem good_init : Good g (Stand.init : Stand G) := ⟨_, front_init, book_init⟩
theorem Good.step (hG : G.Fit) (h : Good g z) (w : Went g z z') : Good g z' :=
  let ⟨_, F, B⟩ := h; let ⟨l', F', T⟩ := F.step hG w; ⟨l', F', B.turn hG F.tidy.bears T⟩
theorem realHost_eq (x : Act G) (z : Stand G × Unit) : realHost g x z = (plays g z.1 x).map fun r => (r.1, r.2, ()) := by
  rw [realHost, plays_eq]
end MoulinMajority.Adaptive.Apart
