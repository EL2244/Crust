import Refine.SeedEngine.Proof.Program.CutCode
import Refine.SeedEngine.Proof.Program.CutOuts
/-! # The plan that settle gives can be cut -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Spread (Filed)

/-- The plan that settle gives is filed. -/
theorem filed_settle {d : Program} {n : ℕ} (h : Sound d n) (hw : d.plan.weighed.val ≤ n) (o : Outs d)
    (many : 2 * d.plan.terms.f.val < card d.plan.parties.preparers) : Filed (settle d).plan := by
  have hn := h.small
  have hs := h.steps_le
  have rn : roundsOf d ≤ n := max_le hw (most_le fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy; exact (h.steps s hs).1)
  have e : (settle d).plan.rounds.val = (List.range' 1 (roundsOf d)).map fun r =>
      vec (((List.range d.plan.steps.val.length).filter fun p => (step d.plan p).round.val = r).map word) := vec_val (by simp; omega)
  have lr : rounds (settle d).plan = roundsOf d := by rw [rounds, e]; simp
  refine ⟨h.terms, many, ⟨by show d.plan.steps.val.length + 1 < _; omega, fun s (m : s ∈ d.plan.steps.val) => ⟨?_, o s m⟩⟩,
    ⟨lr ▸ le_max_left .., by show d.plan.weighed.val < _; omega⟩, fun r a b => ?_⟩
  · have := List.single_le_sum (l := d.plan.steps.val.map fun s => s.count.val + 1) (by simp) _ (List.mem_map_of_mem m)
    have := h.sums.1
    omega
  · rw [lr] at b
    have fl : ((List.range d.plan.steps.val.length).filter fun p => (step d.plan p).round.val = r).length ≤ d.plan.steps.val.length :=
      (List.length_filter_le ..).trans (by simp)
    rw [places, e, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range', show 1 + 1 * (r - 1) = r by omega,
      vec_val (by simp only [List.length_map]; omega), nats, List.map_map]
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
    have := List.mem_range.1 (List.mem_filter.1 hp).1
    exact word_val (by omega)

end Refine.SeedEngine.Batch.Build.Code
