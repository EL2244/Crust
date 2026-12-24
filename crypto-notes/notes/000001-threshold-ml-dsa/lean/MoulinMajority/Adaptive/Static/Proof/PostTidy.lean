-- Counterpart under static corruption: `MoulinMajority.Proof.PostTidy`.
import MoulinMajority.Adaptive.Static.Proof.PostPlan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w : World G} (k : ℕ) (ω : Draw G)

@[simp] theorem apart_putRun (a : PrepRun G) (j : Party G) : w.KeysDiffer (w.putRun k ω a) j ↔ w.KeysDiffer a j := by
  simp [World.KeysDiffer]
@[simp] theorem steps_putRun (a : PrepRun G) : steps ρ (w.putRun k ω a) = steps ρ a := by simp [steps]
theorem fine_put (hG : G.Ok) {c : ℕ} {a : PrepRun G} (hf : w.Fine ρ c a) : (w.put k ω).Fine ρ c (w.putRun k ω a) := by
  obtain ⟨task, nonce, mate, sent, wait, kept, length, tested, early⟩ := hf
  refine ⟨by simpa using task, by simpa using nonce, fun h => ?_, by simpa using sent, by simpa using wait,
    by simpa using kept, by simpa using length, fun n r y hr hy => ?_, ?_⟩
  · obtain ⟨m, i⟩ := mate (by simpa using h)
    exact ⟨by simp [put_mate, m], by simpa using i⟩
  · obtain ⟨t1, t2⟩ := tested n r y (by simpa using hr) (by simpa using hy)
    exact ⟨by simpa using t1, fun j hj => by simpa using t2 j (by simpa using hj)⟩
  · obtain ⟨e1, e2, e3, e4⟩ := early
    refine ⟨by simpa using e1, by simpa using e2, fun h => ?_, by simpa using e4⟩
    simp only [putRun_dg, putRun_seat] at h
    rw [putRun_own2]
    split_ifs with d
    · exact absurd ⟨d.2.2.1, d.1, d.2.2.2⟩ h
    · exact e3 h
theorem tidy_put (hG : G.Ok) (hw : w.Tidy ρ) : (w.put k ω).Tidy ρ := by
  obtain ⟨runs, count, tables, tags, passed⟩ := hw
  refine ⟨fun c a' h => ?_, ?_, by simpa using tables, fun τ => ?_, ?_⟩
  · rw [post_put_get, Option.map_eq_some_iff] at h
    obtain ⟨a, h, rfl⟩ := h
    exact fine_put k ω hG (runs c a h)
  · simp only [put_runs, List.countP_map, List.length_map, put_tables_length]
    exact ⟨count.1, by simpa [Function.comp_def] using count.2.1, fun t => by simpa [Function.comp_def] using count.2.2 t⟩
  · simp only [put_tags, put_runs, List.mem_map]
    rw [tags τ]
    exact ⟨fun ⟨a, h, e⟩ => ⟨_, ⟨a, h, rfl⟩, by simpa using e⟩, fun ⟨_, ⟨a, h, rfl⟩, e⟩ => ⟨a, h, by simpa using e⟩⟩
  · refine ⟨by simpa using passed.1, fun I => (passed.2 I).trans ?_⟩
    simp only [put_runs, List.mem_map]
    exact ⟨fun ⟨a, h, e⟩ => ⟨_, ⟨a, h, rfl⟩, by simpa using e⟩, fun ⟨_, ⟨a, h, rfl⟩, e⟩ => ⟨a, h, by simpa using e⟩⟩
end MoulinMajority.Adaptive
