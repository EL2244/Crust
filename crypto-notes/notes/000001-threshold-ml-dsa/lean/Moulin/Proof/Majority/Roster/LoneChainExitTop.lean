import Moulin.Proof.Majority.Link.ComCoinWrap
import Moulin.Proof.Majority.Roster.LoneChainExit
import Moulin.Proof.Majority.Roster.LoneChainSteps
open _root_.Common Moulin.Engine MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Chain
open Classical
open Finset hiding val
open Function (update)
open scoped ENNReal
open _root_.Common (avg)
open Shared.Gauss.Tool.Hyb (avg_map avg_bind' avg_mono avg_comm avg_const avg_add avg_le_one)
variable {G : Setup} {D : Finset (Fin 256)}
attribute [local irreducible] rows Maj.Com.late Store.block Store.total

variable {k : Store D G} {n i : ℕ}
variable {j : Fin G.R}
theorem avg_again (g : Store D G → ℝ≥0∞) : avg (distM 0 (upTo D j (comKeys 0))) (fun k => avg flatRows fun c => g (again k j c)) =
    avg (distM 0 (upTo D j (comKeys 0))) g := by
  rw [← Toss.mean_avg, ← Toss.mean_avg _ g, upTo, mean_store, mean_store]
  refine congrArg _ (funext fun x => ?_)
  rw [Base.mean_each_update _ j fun y => mean _ fun z => g ⟨x, y, z⟩, if_neg (lt_irrefl _), if_pos rfl]
  simp only [again, Toss.mean_avg]
  rw [avg_comm flatRows]
  exact congrArg _ (funext fun y => avg_comm ..)
theorem keying : Keying := fun G D n k h => by
  refine ⟨keys_cells (mem_store h).1, ring_cells (fun i => ?_) h, fun s hs => ?_⟩
  · split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  · rcases s with b | ⟨s, i⟩
    · exact (upTo_bound h).1 b
    · simp only [Source.slot]
      split
      exacts [(upTo_bound h).2 _ hs, (upTo_bound h).1 _]
end MoulinUnaided.Whole.KeyStore.Chain
