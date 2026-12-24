import GyreHelped.Engine.Proof.Basic
/-! # The lanes taken under a run, in order

The lanes taken under a run list the live attempts of its labels, label by label in the order of their first takes. So a first
take of a label adds the label's lanes at the end (`lanesFrom_new`), a later take of it adds nothing (`lanesFrom_old`), the list only
grows at its end, and no attempt stands in it twice. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

variable {p : Setup} {L : Layer.LockField}

/-- The live attempts of a label, group by group. -/
def Label.live (lab : Label p) : List (Name p) := lab.req.groups.flatMap fun g =>
  ((List.finRange p.κ).filter fun l => (Name.pub (lab, g, l)).map (·.1) = some false).map fun l => (lab, g, l)
/-- The live attempts of the labels of run `r` in a list of labels, in the order of their first places in it. -/
def lanesFrom (labs : List (Label p)) (r : Run p) : List (Name p) :=
  (labs.reverse.dedup.reverse.filter (·.rid.run = r)).flatMap Label.live

theorem Label.mem_live {lab : Label p} {a : Name p} (h : a ∈ lab.live) : a.1 = lab := by
  simp only [Label.live, List.mem_flatMap, List.mem_map] at h
  obtain ⟨g, -, l, -, rfl⟩ := h
  rfl
theorem Label.live_nodup {lab : Label p} (h : lab.req.groups.Nodup) : lab.live.Nodup := by
  refine List.nodup_flatMap.2 ⟨fun g _ => ((List.nodup_finRange _).filter _).map fun l l' e => ?_, h.imp ?_⟩
  · simpa using e
  · intro g g' hg a ha ha'
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨l', -, e⟩ := List.mem_map.1 ha'
    exact hg (congrArg (·.2.1) e).symm

theorem mem_lanesFrom {labs : List (Label p)} {r : Run p} {a : Name p} :
    a ∈ lanesFrom labs r ↔ a.1 ∈ labs ∧ a.1.rid.run = r ∧ a ∈ a.1.live := by
  simp only [lanesFrom, List.mem_flatMap, List.mem_filter, List.mem_reverse, List.mem_dedup, decide_eq_true_eq]
  constructor
  · rintro ⟨lab, ⟨h1, h2⟩, h3⟩
    obtain rfl := Label.mem_live h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a.1, ⟨h1, h2⟩, h3⟩
/-- A label that the list already has adds nothing. -/
theorem lanesFrom_old {labs : List (Label p)} {lab : Label p} (h : lab ∈ labs) (r : Run p) :
    lanesFrom (labs ++ [lab]) r = lanesFrom labs r := by
  simp only [lanesFrom, List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [List.dedup_cons_of_mem (List.mem_reverse.2 h)]
/-- A new label adds its live attempts at the end, if it is of the run. -/
theorem lanesFrom_new {labs : List (Label p)} {lab : Label p} (h : lab ∉ labs) (r : Run p) :
    lanesFrom (labs ++ [lab]) r = lanesFrom labs r ++ if lab.rid.run = r then lab.live else [] := by
  simp only [lanesFrom, List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [List.dedup_cons_of_notMem fun h' => h (List.mem_reverse.1 h'), List.reverse_cons, List.filter_append,
    List.flatMap_append]
  by_cases hr : lab.rid.run = r <;> simp [hr]
/-- A label of another run adds nothing. -/
theorem lanesFrom_other (labs : List (Label p)) {lab : Label p} {r : Run p} (hr : lab.rid.run ≠ r) :
    lanesFrom (labs ++ [lab]) r = lanesFrom labs r := by
  by_cases h : lab ∈ labs
  · exact lanesFrom_old h r
  · rw [lanesFrom_new h, if_neg hr, List.append_nil]
/-- The list only grows at its end. -/
theorem lanesFrom_prefix (labs more : List (Label p)) (r : Run p) : lanesFrom labs r <+: lanesFrom (labs ++ more) r := by
  induction more using List.reverseRecOn with
  | nil => simp
  | append_singleton more lab ih =>
    rw [← List.append_assoc]
    by_cases h : lab ∈ labs ++ more
    · rwa [lanesFrom_old h]
    · rw [lanesFrom_new h]; exact ih.trans (List.prefix_append _ _)
/-- No attempt stands twice in the list, when no label names a group twice. -/
theorem lanesFrom_nodup {labs : List (Label p)} (h : ∀ lab ∈ labs, lab.req.groups.Nodup) (r : Run p) :
    (lanesFrom labs r).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun lab hl => Label.live_nodup (h lab ?_), ?_⟩
  · simpa using (List.mem_filter.1 hl).1
  · refine ((List.nodup_reverse.2 (List.nodup_dedup _)).filter _).imp fun {lab lab'} hne a ha ha' => hne ?_
    rw [← Label.mem_live ha, ← Label.mem_live ha']
/-- At a first take of a label of the run, the attempts of that label in the new list are its live attempts. -/
theorem lanesFrom_filter {labs : List (Label p)} {lab : Label p} (h : lab ∉ labs) :
    (lanesFrom (labs ++ [lab]) lab.rid.run).filter (·.1 = lab) = lab.live := by
  rw [lanesFrom_new h, if_pos rfl, List.filter_append, List.filter_eq_nil_iff.2, List.nil_append, List.filter_eq_self.2]
  · exact fun a ha => decide_eq_true (Label.mem_live ha)
  · exact fun a ha e => h (of_decide_eq_true e ▸ (mem_lanesFrom.1 ha).1)

/-! ## The lanes of a state -/

theorem lanes_eq (s : State p L) (r : Run p) : s.lanes r = lanesFrom (s.takes.map (·.2.1)) r := rfl
/-- **The lanes taken under a run only grow at their end.** -/
theorem lanes_prefix {s s' : State p L} (h : Extends s s') (r : Run p) : s.lanes r <+: s'.lanes r := by
  obtain ⟨more, e⟩ := h.takes
  rw [lanes_eq, lanes_eq, ← e, List.map_append]
  exact lanesFrom_prefix _ _ r
/-- **No attempt is taken twice** among the lanes of a run. -/
theorem lanes_nodup {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L} (h : Basic expandA sl ω s)
    (r : Run p) : (s.lanes r).Nodup := by
  refine lanesFrom_nodup (fun lab hl => ?_) r
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
  exact (h.takes y.1 y.2.1 y.2.2 hy).2.1.2.1
end GyreHelped.Engine
