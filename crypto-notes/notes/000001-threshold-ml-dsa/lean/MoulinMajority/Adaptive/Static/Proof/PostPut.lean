-- Counterpart under static corruption: `MoulinMajority.Proof.PostPut`.
import Moulin.Proof.Majority.Post.Put
import MoulinMajority.Adaptive.Static.Model.Steps
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open MoulinMajority.Check (setBack back setBack_cons back_cons back_lt back_none lookup_setBack)
variable {G : Setup} (ρ : Task G → Plan) (w : World G) (k : ℕ) (ω ω' : Draw G)

def World.Drew (a : PrepRun G) : Prop :=
  a.party ∈ a.transcript.task.rounders ∧ w.index a.transcript = some k ∧ 2 ≤ a.transcript.past.length ∧ a.transcript.task.attempts ≠ 0
def World.putRun (a : PrepRun G) : PrepRun G := if w.Drew k a then { a with own := (a.own.1, ω.dith a.party) } else a
theorem put_runs : (w.put k ω).runs = w.runs.map (w.putRun k ω) :=
  List.map_congr_left fun a _ => by unfold World.putRun World.Drew; congr
@[simp] theorem put_tags : (w.put k ω).tags = w.tags := rfl
@[simp] theorem put_passed : (w.put k ω).committed = w.committed := rfl
theorem putRun_eq (a : PrepRun G) : w.putRun k ω a = { a with own := (a.own.1, (w.putRun k ω a).own.2) } := by
  unfold World.putRun; split_ifs <;> rfl
@[simp] theorem putRun_seat (a : PrepRun G) : (w.putRun k ω a).party = a.party := by rw [putRun_eq]
@[simp] theorem putRun_dg (a : PrepRun G) : (w.putRun k ω a).transcript = a.transcript := by rw [putRun_eq]
@[simp] theorem putRun_own1 (a : PrepRun G) : (w.putRun k ω a).own.1 = a.own.1 := by rw [putRun_eq]
@[simp] theorem putRun_log (a : PrepRun G) : (w.putRun k ω a).log = a.log := by rw [putRun_eq]
@[simp] theorem putRun_wait (a : PrepRun G) : (w.putRun k ω a).wait = a.wait := by rw [putRun_eq]
@[simp] theorem putRun_kept (a : PrepRun G) : (w.putRun k ω a).result = a.result := by rw [putRun_eq]
theorem putRun_own2 (a : PrepRun G) : (w.putRun k ω a).own.2 = if w.Drew k a then ω.dith a.party else a.own.2 := by
  unfold World.putRun; split_ifs <;> rfl
@[simp] theorem put_length : (w.put k ω).runs.length = w.runs.length := by simp [put_runs]
theorem post_put_get (c : ℕ) : (w.put k ω).runs[c]? = w.runs[c]?.map (w.putRun k ω) := by simp [put_runs]
theorem put_tables : (w.put k ω).tables = setBack w.tables k ω.1 := rfl
@[simp] theorem put_keys : (w.put k ω).tables.map (·.1) = w.tables.map (·.1) := by
  refine List.ext_getElem (by simp [World.put]) fun i h h' => ?_
  simp only [World.put, List.getElem_map, List.getElem_zipIdx]; split_ifs <;> rfl
@[simp] theorem put_tables_length : (w.put k ω).tables.length = w.tables.length := by simp [World.put]
@[simp] theorem put_index (d : Transcript G) : (w.put k ω).index d = w.index d := by
  simp only [World.index, List.map_reverse, put_keys]
@[simp] theorem put_drew (a : PrepRun G) : (w.put k ω).Drew k a ↔ w.Drew k a := by simp [World.Drew]
theorem put_put : (w.put k ω).put k ω' = w.put k ω' := by
  have e : ((w.put k ω).put k ω').runs = (w.put k ω').runs := by
    rw [put_runs, put_runs, put_runs, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp, World.putRun, put_drew]
    by_cases h : w.Drew k a
    · have h' : w.Drew k { a with own := (a.own.1, ω.dith a.party) } := h
      rw [if_pos h, if_pos h', if_pos h]
    · rw [if_neg h, if_neg h]
  have e' : ((w.put k ω).put k ω').tables = (w.put k ω').tables := by
    refine List.ext_getElem (by simp) fun i h h' => ?_
    simp only [World.put, List.getElem_map, List.getElem_zipIdx, List.length_map, List.length_zipIdx, zero_add]
    split_ifs <;> rfl
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
theorem put_mate (d : Transcript G) (j : Party G) : (w.put k ω).peerRun d j = (w.peerRun d j).map (w.putRun k ω) := by
  simp only [World.peerRun, put_runs, List.find?_map]
  congr 2; funext b; simp
@[simp] theorem put_apart (a : PrepRun G) (j : Party G) : (w.put k ω).KeysDiffer a j ↔ w.KeysDiffer a j := by
  simp only [World.KeysDiffer, put_mate, Option.mem_def, Option.map_eq_some_iff]
  refine or_congr_right ⟨fun ⟨_, ⟨b, e, rfl⟩, t⟩ => ⟨b, e, by simpa using t⟩, fun ⟨b, e, t⟩ => ⟨_, ⟨b, e, rfl⟩, by simpa using t⟩⟩
@[simp] theorem put_dead : (w.put k ω).Dead k ↔ w.Dead k := by
  simp only [World.Dead, put_runs, List.mem_map, put_index]
  exact ⟨fun ⟨_, ⟨a, h, e⟩, t⟩ => ⟨a, h, by subst e; simpa [Run.Locked] using t⟩,
    fun ⟨a, h, t⟩ => ⟨_, ⟨a, h, rfl⟩, by simpa [Run.Locked] using t⟩⟩
theorem put_explains : (w.put k ω).Explains ρ k ω' ↔ w.Explains ρ k ω' := by simp only [World.Explains, put_put]
theorem index_eq (d : Transcript G) : w.index d = d.sid.bind (back w.tables) := rfl
theorem put_lookup (hn : (w.tables.map (·.1)).Nodup) (d : Transcript G) :
    (d.sid.bind ((w.put k ω).tables.lookup ·)) = if w.index d = some k then some ω.1 else d.sid.bind (w.tables.lookup ·) := by
  rw [index_eq, put_tables]
  cases d.sid with
  | none => simp
  | some R => simp only [Option.bind_some, lookup_setBack _ hn]
theorem put_own (hn : (w.tables.map (·.1)).Nodup) (a : PrepRun G) (h : w.index a.transcript ≠ some k) :
    (w.put k ω).own (w.putRun k ω a) = w.own a := by
  have e : ¬ w.Drew k a := fun t => h t.2.1
  rw [World.putRun, if_neg e, World.own, World.own, put_lookup _ _ _ hn, if_neg h]
end MoulinMajority.Adaptive
