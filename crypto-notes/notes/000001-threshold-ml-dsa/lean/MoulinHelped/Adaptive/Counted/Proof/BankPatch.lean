import MoulinHelped.Adaptive.Counted.Proof.Plan
import Common.Threshold.Proof.Simulate
/-! # What the patches of a fall leave as it is -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {z z' z'' : Stand G} {j : Party G}

section
variable {w : World G} (I : SessionId G) (T : Table G) (e : Party G → Fin 64 → Pair)
/-- A run with its new dithers. -/
def redo (a : PrepRun G) : PrepRun G := if a.party ∈ a.transcript.task.rounders ∧ a.transcript.sid = some I ∧ 2 ≤ a.transcript.past.length ∧
  a.transcript.task.attempts ≠ 0 then { a with own := (a.own.1, nth (e a.party)) } else a
theorem replace_runs : (replace w I T e).runs = w.runs.map (redo I e) := rfl
theorem redo_eq (a : PrepRun G) : redo I e a = { a with own := (a.own.1, (redo I e a).own.2) } := by unfold redo; split_ifs <;> rfl
@[simp] theorem redo_party (a : PrepRun G) : (redo I e a).party = a.party := by rw [redo_eq]
@[simp] theorem redo_said (a : PrepRun G) : (redo I e a).transcript = a.transcript := by rw [redo_eq]
@[simp] theorem redo_own (a : PrepRun G) : (redo I e a).own.1 = a.own.1 := by rw [redo_eq]
@[simp] theorem redo_log (a : PrepRun G) : (redo I e a).log = a.log := by rw [redo_eq]
@[simp] theorem redo_wait (a : PrepRun G) : (redo I e a).wait = a.wait := by rw [redo_eq]
@[simp] theorem redo_result (a : PrepRun G) : (redo I e a).result = a.result := by rw [redo_eq]
@[simp] theorem replace_keys : (replace w I T e).tables.map (·.1) = w.tables.map (·.1) := by
  rw [replace, List.map_map]
  exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs with h; exacts [h.symm, rfl]
@[simp] theorem replace_tags : (replace w I T e).tags = w.tags := rfl
@[simp] theorem replace_length : (replace w I T e).runs.length = w.runs.length := List.length_map _
theorem replace_mate (d : Transcript G) (i : Party G) : (replace w I T e).peerRun d i = (w.peerRun d i).map (redo I e) := by
  simp only [World.peerRun, replace_runs, List.find?_map]
  congr 2; funext b; simp
@[simp] theorem replace_apart (a : PrepRun G) (i : Party G) : (replace w I T e).KeysDiffer (redo I e a) i ↔ w.KeysDiffer a i := by
  simp only [World.KeysDiffer, replace_mate, Option.mem_def, Option.map_eq_some_iff, redo_own, redo_said, redo_party]
  exact or_congr_right ⟨fun ⟨_, ⟨b, h, rfl⟩, t⟩ => ⟨b, h, by simpa using t⟩, fun ⟨b, h, t⟩ => ⟨_, ⟨b, h, rfl⟩, by simpa using t⟩⟩
variable [Bad] {ρ : Task G → Plan}
theorem fine_replace {c : ℕ} {a : PrepRun G} (hf : w.FineF ρ c a) : (replace w I T e).FineF ρ c (redo I e a) := by
  obtain ⟨task, gone, nonce, mate, sent, wait, kept, length, tested, e1, e2, e3, e4⟩ := hf
  have st : Adaptive.steps ρ (redo I e a) = Adaptive.steps ρ a := by simp only [Adaptive.steps, redo_said, redo_party]
  refine ⟨by simpa using task, by simpa using gone, by simpa using nonce, fun h => ?_, by simpa [st] using sent, by simpa [st] using wait,
    by simpa [st] using kept, by simpa using length, fun n r y hr hy => ?_, by simpa using e1, by simpa using e2, fun h => ?_, by simpa using e4⟩
  · obtain ⟨m, i⟩ := mate (by simpa using h)
    exact ⟨by simp [replace_mate, m], by simpa only [World.index, List.map_reverse, replace_keys, redo_said] using i⟩
  · obtain ⟨t1, t2⟩ := tested n r y (by simpa using hr) (by simpa using hy)
    exact ⟨by simpa using t1, fun j hj => by simpa using t2 j (by simpa using hj)⟩
  · rw [redo_said, redo_party] at h
    rw [redo, if_neg fun d => h ⟨d.2.2.1, d.1, d.2.2.2⟩]; exact e3 h
theorem tidy_replace (hw : w.TidyF ρ) : (replace w I T e).TidyF ρ := by
  obtain ⟨runs, count, tables, drawn, tags, passed⟩ := hw
  have some (p : PrepRun G → Prop) (h : ∀ a, p (redo I e a) ↔ p a) : (∃ a ∈ w.runs, p a) ↔ ∃ a ∈ (replace w I T e).runs, p a := by
    simp [replace_runs, h]
  refine ⟨fun c a' h => ?_, ⟨by simpa using count.1, ?_⟩, by simpa using tables, fun J hJ => (some _ (by simp)).1 (drawn J (by simpa using hJ)),
    fun τ => (tags τ).trans (some _ (by simp)), passed.1, fun J => (passed.2 J).trans (some _ (by simp))⟩
  · rw [replace_runs, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨a, h, rfl⟩ := h
    exact fine_replace I T e (runs c a h)
  · rw [replace_runs, List.countP_map]; simpa [replace, comp_def] using count.2
end
/-- New streams and dithers in one session keep the invariant. -/
theorem tidy_patched (h : z.Tidy) (I T e) (s : State G) : Stand.Tidy { z with w := replace z.w I T e, s := s } :=
  ⟨h.nodup, h.bears, @tidy_replace G _ I T e (Bad.of z.fallen) _ h.tidy, fun _ hb hc => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (show _ ∈ z.w.runs.map (redo I e) from hb)
    exact (redo_wait I e a).trans (h.idle a ha (redo_party I e a ▸ hc))⟩

/-- z' keeps what the prices of a fall read of z. -/
structure Framed (z z' : Stand G) : Prop where
  (falls : z'.falls = z.falls) (committed : z'.w.committed = z.w.committed)
  (tags : z'.w.tags = z.w.tags) (tags' : z'.s.tags = z.s.tags) (stored : z'.s.stored = z.s.stored)
  keys : z'.w.tables.map (·.1) = z.w.tables.map (·.1)
  early : z'.w.runs.map (fun a => (a.party, a.transcript, a.result)) = z.w.runs.map fun a => (a.party, a.transcript, a.result)
  late : z'.s.runs.map Code.placeOf = z.s.runs.map Code.placeOf
  links : z'.links.map (·.1) = z.links.map (·.1)
  marks : z'.s.fast.marks = z.s.fast.marks
theorem Framed.refl (z : Stand G) : Framed z z := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Framed.trans (h : Framed z z') (h' : Framed z' z'') : Framed z z'' :=
  ⟨h'.falls.trans h.falls, h'.committed.trans h.committed, h'.tags.trans h.tags, h'.tags'.trans h.tags',
    h'.stored.trans h.stored, h'.keys.trans h.keys, h'.early.trans h.early, h'.late.trans h.late, h'.links.trans h.links, h'.marks.trans h.marks⟩
theorem Framed.fallen (h : Framed z z') : z'.fallen = z.fallen := congrArg List.toFinset h.falls
theorem Framed.may (h : Framed z z') : z'.May j ↔ z.May j := by rw [Stand.May, h.fallen, Stand.May]
theorem Framed.visits (h : Framed z z') (x : ℕ × SessionId G) : Code.visits z' j x = Code.visits z j x := by
  have := congrArg (List.countP fun y : Party G × ℕ => y.2 = x.1 ∧ G.committee y.1 = G.committee j) h.late
  rwa [List.countP_map, List.countP_map] at this
theorem Framed.linked (h : Framed z z') : linked z'.links j = linked z.links j := by
  have := congrArg (List.filter fun d : Transcript G => j ∈ d.task.signers) h.links
  rwa [List.filter_map, List.filter_map] at this
theorem Framed.few (h : Framed z z') {n : ℕ} (f : Code.Few n z) : Code.Few n z' :=
  ⟨h.tags ▸ f.1, h.tags' ▸ f.2.1, by simpa using (congrArg List.length h.links).trans_le (by simpa using f.2.2.1), h.marks ▸ f.2.2.2.1, h.links ▸ f.2.2.2.2⟩
/-- A patch keeps the invariant and the frame. -/
theorem patch_kept (e : ℕ → OutputShares) (h : z.Tidy) (x : ℕ × SessionId G) : Leaves (fun y => y.Tidy ∧ Framed z y) (patch j e z x) := by
  have same : Leaves (fun y => y.Tidy ∧ Framed z y) (pure z : Over G (Stand G)) := ⟨h, .refl z⟩
  unfold patch
  dsimp only
  split
  swap; · exact same
  split
  swap; · exact same
  intro y; cases y; · exact same
  intro ω; cases ω; · exact same
  refine fun _ => ⟨tidy_patched h .., rfl, rfl, rfl, rfl, rfl, replace_keys .., by simp [replace_runs, comp_def], ?_, rfl, rfl⟩
  rw [List.map_map]
  exact List.map_congr_left fun b _ => by dsimp only [comp]; split_ifs with e; exacts [Prod.ext rfl e.1.symm, rfl]
theorem patches_kept (e : ℕ → OutputShares) (l : List (ℕ × SessionId G)) (h : z.Tidy) :
    Leaves (fun y => y.Tidy ∧ Framed z y) (l.foldlM (patch j e) z) := by
  induction l generalizing z with
  | nil => exact ⟨h, .refl z⟩
  | cons x l ih => exact (patch_kept e h x).bind fun y g => (ih g.1).mono fun _ g' => ⟨g'.1, g.2.trans g'.2⟩
theorem leaves_any {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Leaves (fun _ => True) p := .of_forall (fun _ => trivial) p
/-- So does the patch of a round. -/
theorem patchRound_kept {z : Stand G × Side G} (h : z.1.Tidy) (d : Transcript G) : Leaves (fun y => y.1.Tidy ∧ Framed z.1 y.1) (patchRound j z d) := by
  unfold patchRound
  dsimp only
  generalize (d.task.signers \ insert j z.1.fallen).min = o
  cases o; · exact ⟨h, .refl _⟩
  have fin (π : Table G) : let y : Stand G := { z.1 with links := z.1.links.map fun y => if y.1 = d then (d, π) else y }; y.Tidy ∧ Framed z.1 y :=
    ⟨⟨h.nodup, h.bears, h.tidy, h.idle⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      List.map_map.trans (List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs with e; exacts [e.symm, rfl]), rfl⟩
  dsimp only [Option.elim]
  split
  all_goals try split_ifs
  all_goals exact (leaves_any _).bind fun _ _ => fin _
theorem patchRounds_kept (l : List (Transcript G)) {z : Stand G × Side G} (h : z.1.Tidy) :
    Leaves (fun y => y.1.Tidy ∧ Framed z.1 y.1) (l.foldlM (patchRound j) z) := by
  induction l generalizing z with
  | nil => exact ⟨h, .refl _⟩
  | cons x l ih => exact (patchRound_kept h x).bind fun y g => (ih g.1).mono fun _ g' => ⟨g'.1, g.2.trans g'.2⟩
end MoulinHelped.Adaptive.Stored
