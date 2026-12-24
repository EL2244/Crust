import MoulinMajority.Witness.OnBytes.Low
import MoulinMajority.Witness.PackedOnBytes.ReachZPlan
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit

theorem machs_stop_len (lo : (Lows kit).σ) (l : Link Tri) (hs : ∀ x ∈ l.seeds, (lo.1.names.getD x []).length = 64)
    (hr : ∀ i ∈ l.task.partners l.party, (lo.1.names.getD (l.runs i) []).length = 64) :
    ((List.range l.seeds.length).flatMap (fun c => lo.1.names.getD (l.seeds.getD c 0) []) ++
      (l.task.partners l.party).flatMap fun j => lo.1.names.getD (l.runs j) []).length =
      64 * (l.seeds.length + (l.task.partners l.party).length) := by
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  rw [List.map_congr_left (l := List.range l.seeds.length) (g := fun _ => 64) (fun c hc => by
    rw [List.mem_range] at hc
    rw [List.getD_eq_getElem _ _ hc]
    exact hs _ (List.getElem_mem hc))]
  rw [List.map_congr_left (l := l.task.partners l.party) (g := fun _ => 64) (fun i hi => hr i hi)]
  simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring
end MoulinMajority.ByteMove.PkWit.R5
