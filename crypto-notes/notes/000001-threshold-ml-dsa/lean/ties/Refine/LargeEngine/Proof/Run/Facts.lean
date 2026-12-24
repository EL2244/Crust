import Refine.LargeEngine.Proof.Run.Kit
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.text (Text)
open seed_engine (Abort)

/-! ## Classes of a round -/
/-- The steps of one kind and ring in a round. -/
def group (P : Plan) (round kind : ℕ) (ρ : Ring) : List ℕ :=
  (List.range P.steps.val.length).filter fun i => let s := stepAt P i; s.round.val = round ∧ s.ring = ρ ∧ kindNumber s = kind
def groupClasses (P : Plan) (round kind : ℕ) (ρ : Ring) : List Class := let l := group P round kind ρ
  if kind = 2 then l.map fun i => ⟨kind, ρ, [i], (stepAt P i).count.val⟩
  else if l = [] then [] else [⟨kind, ρ, l, (l.map fun i => (stepAt P i).count.val).sum⟩]
theorem classes_eq (P : Plan) (round : ℕ) : classes P round =
    (List.range 3).flatMap fun kind => [Ring.Bit, .Small, .Wide, .Q].flatMap (groupClasses P round kind) := rfl
theorem mem_group {P : Plan} {round kind i : ℕ} {ρ : Ring} : i ∈ group P round kind ρ ↔
    i < P.steps.val.length ∧ (stepAt P i).round.val = round ∧ (stepAt P i).ring = ρ ∧ kindNumber (stepAt P i) = kind := by
  simp [group]
theorem group_nodup (P : Plan) (round kind : ℕ) (ρ : Ring) : (group P round kind ρ).Nodup := List.nodup_range.filter _
/-- What holds of each class of a round. -/
structure ClassOk (P : Plan) (round : ℕ) (c : Class) : Prop where
  some : c.steps ≠ []
  nodup : c.steps.Nodup
  steps : ∀ i ∈ c.steps, i < P.steps.val.length ∧ (stepAt P i).round.val = round ∧ (stepAt P i).ring = c.ring ∧
    kindNumber (stepAt P i) = c.kind
  lanes : c.lanes = (c.steps.map fun i => (stepAt P i).count.val).sum
  single : c.kind = 2 → ∃ i, c.steps = [i]
theorem groupClass_ok {P : Plan} {round kind : ℕ} {ρ : Ring} {c : Class} (h : c ∈ groupClasses P round kind ρ) : ClassOk P round c := by
  unfold groupClasses at h
  dsimp only at h
  split at h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact ⟨by simp, by simp, by simpa using mem_group.1 hi, by simp, fun _ => ⟨i, rfl⟩⟩
  · split at h
    · cases h
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨‹_›, group_nodup .., fun i => mem_group.1, rfl, fun e => absurd e ‹_›⟩
theorem class_ok {P : Plan} {round : ℕ} {c : Class} (h : c ∈ classes P round) : ClassOk P round c := by
  rw [classes_eq] at h
  obtain ⟨_, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨_, -, h⟩ := List.mem_flatMap.1 h
  exact groupClass_ok h
/-- A bound on each group bounds a sum over all classes. -/
theorem classes_sum {P : Plan} {round n : ℕ} (f : Class → ℕ) (h : ∀ kind ρ, ((groupClasses P round kind ρ).map f).sum ≤ n) :
    ((classes P round).map f).sum ≤ 12 * n := by
  have e : List.range 3 = [0, 1, 2] := rfl
  simp only [classes_eq, e, List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append, List.map_nil, List.sum_nil]
  have := h 0; have := h 1; have := h 2
  have a := fun k => And.intro (h k .Bit) (And.intro (h k .Small) (And.intro (h k .Wide) (h k .Q)))
  have := a 0; have := a 1; have := a 2
  omega
theorem sum_le_range {l : List ℕ} {n : ℕ} (hn : l.Nodup) (h : ∀ i ∈ l, i < n) (f : ℕ → ℕ) :
    (l.map f).sum ≤ ((List.range n).map f).sum := by
  obtain ⟨m, p, s⟩ := List.subperm_of_subset hn fun i hi => List.mem_range.2 (h i hi)
  rw [← (p.map f).sum_eq]
  exact (s.map f).sum_le_sum fun _ _ => Nat.zero_le _
theorem range_steps (P : Plan) : (List.range P.steps.val.length).map (stepAt P) = P.steps.val :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [Build.stepAt_lt h2]
theorem range_nodes (P : Plan) : (List.range P.nodes.val.length).map (nodeAt P) = P.nodes.val :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [Build.nodeAt_lt h2]
theorem group_length (P : Plan) (round kind : ℕ) (ρ : Ring) :
    (group P round kind ρ).length ≤ P.steps.val.countP (·.round.val = round) := by
  conv_rhs => rw [← range_steps P, List.countP_map]
  rw [group, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun i _ h => by simp at h ⊢; exact h.1
theorem classes_length (P : Plan) (round : ℕ) : (classes P round).length ≤ 12 * P.steps.val.countP (·.round.val = round) := by
  have := classes_sum (P := P) (round := round) (fun _ => 1) fun kind ρ => (show _ ≤ (group P round kind ρ).length by
    unfold groupClasses
    dsimp only
    split
    · simp [Function.comp_def]
    · split
      · simp
      · exact List.length_pos_iff.2 ‹_›).trans (group_length ..)
  simpa using this
theorem callsBefore_succ (P : Plan) {round : ℕ} (h : 2 ≤ round) :
    callsBefore P (round + 1) = callsBefore P round + 12 * P.steps.val.countP (·.round.val = round) := by
  have : ∀ l : List Step, l.countP (·.round.val < round + 1) = l.countP (·.round.val < round) + l.countP (·.round.val = round) := fun l => by
    induction l with
    | nil => rfl
    | cons s l ih =>
      simp only [List.countP_cons, ih, decide_eq_true_eq]
      split_ifs <;> omega
  rw [callsBefore, callsBefore, if_neg (by omega), if_neg (by omega), this]; omega
theorem callsBefore_le (P : Plan) (round : ℕ) : callsBefore P round ≤ 14 * mass P := by
  have := Build.pools_le P; have := Build.nodes_le P; have := Build.steps_le P
  have := List.countP_le_length (p := fun s : Step => s.round.val < round) (l := P.steps.val)
  unfold callsBefore; split <;> omega
/-- Twice the lanes of distinct steps, and the lanes of distinct vectors. -/
theorem steps_sum (P : Plan) {l : List ℕ} (hn : l.Nodup) (h : ∀ i ∈ l, i < P.steps.val.length) :
    2 * (l.map fun i => (stepAt P i).count.val).sum ≤ mass P := by
  have a := sum_le_range hn h fun i => (stepAt P i).count.val
  have b : ∀ m : List Step, 2 * (m.map (·.count.val)).sum ≤
      (m.map fun s => (s.form.products.val.length + 2) * (s.count.val + 1) + starred s.form s.count.val).sum := fun m => by
    induction m with
    | nil => simp
    | cons s m ih => simp only [List.map_cons, List.sum_cons]; nlinarith
  have e : ((List.range P.steps.val.length).map fun i => (stepAt P i).count.val) = P.steps.val.map (·.count.val) := by
    conv_rhs => rw [← range_steps P, List.map_map]
    rfl
  have := b P.steps.val
  rw [e] at a
  unfold mass; omega
theorem nodes_sum (P : Plan) {l : List ℕ} (hn : l.Nodup) (h : ∀ i ∈ l, i < P.nodes.val.length) :
    (l.map fun i => (nodeAt P i).count.val).sum ≤ mass P := by
  have a := sum_le_range hn h fun i => (nodeAt P i).count.val
  have b := List.sum_le_sum (l := P.nodes.val) (f := (·.count.val)) (g := fun n => n.count.val + named n.op + 1) fun _ _ => by omega
  have e : ((List.range P.nodes.val.length).map fun i => (nodeAt P i).count.val) = P.nodes.val.map (·.count.val) := by
    conv_rhs => rw [← range_nodes P, List.map_map]
    rfl
  rw [e] at a
  unfold mass; omega
theorem ClassOk.mass {P : Plan} {round : ℕ} {c : Class} (h : ClassOk P round c) : 2 * c.lanes ≤ mass P :=
  h.lanes ▸ steps_sum P h.nodup fun i hi => (h.steps i hi).1
/-- The lanes of the steps before number i and those of step i lie in the class. -/
theorem ClassOk.part {P : Plan} {round : ℕ} {c : Class} (h : ClassOk P round c) {i : ℕ} (hi : i < c.steps.length) :
    ((c.steps.take i).map fun j => (stepAt P j).count.val).sum + (stepAt P c.steps[i]).count.val ≤ c.lanes := by
  have := (((List.take_sublist (i + 1) c.steps).map fun j => (stepAt P j).count.val).sum_le_sum fun _ _ => Nat.zero_le _)
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, ← h.lanes] at this
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using this
theorem ClassOk.head {P : Plan} {round : ℕ} {c : Class} (h : ClassOk P round c) : c.steps.headD 0 ∈ c.steps := by
  have := h.some
  cases e : c.steps with
  | nil => exact absurd e this
  | cons a l => simp
/-- The lanes of the new wires of a class. -/
def newLanes (P : Plan) (c : Class) : ℕ :=
  if c.kind = 0 then c.lanes else if c.kind = 1 then 2 * c.lanes else countAt P (stepAt P (c.steps.headD 0)).out
theorem newLanes_sum {P : Plan} (hP : Formed P) (round : ℕ) : ((classes P round).map (newLanes P)).sum ≤ 12 * mass P := by
  refine classes_sum _ fun kind ρ => ?_
  have nd := group_nodup P round kind ρ
  have lt := fun i (hi : i ∈ group P round kind ρ) => (mem_group.1 hi).1
  have made : kind = 2 → ∀ i ∈ group P round kind ρ, (stepAt P i).out.val < P.nodes.val.length ∧
      ∃ a : Usize, a.val = i ∧ (nodeAt P (stepAt P i).out.val).op = .Kept a := fun e i hi => by
    have k := (mem_group.1 hi).2.2.2
    have := (hP.steps i (lt i hi)).2.2.2.2
    cases s : (stepAt P i).kind <;> simp only [kindNumber, s, e] at k this <;> first | omega | exact ⟨this.2.1.1, this.2.2.1.1⟩
  have := steps_sum P nd lt
  unfold groupClasses
  dsimp only
  split
  · rename_i e
    have := nodes_sum P (l := (group P round kind ρ).map fun i => (stepAt P i).out.val) (nd.map_on fun i hi j hj u => by
      obtain ⟨-, a, rfl, ha⟩ := made e i hi
      obtain ⟨-, b, rfl, hb⟩ := made e j hj
      rw [u, hb] at ha
      cases ha; rfl) fun i hi => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      exact (made e j hj).1
    simpa [newLanes, e, countAt, Function.comp_def] using this
  · split
    · simp
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ ‹_›
      have k := (mem_group.1 hi).2.2.2
      have : kind = 0 ∨ kind = 1 := by cases s : (stepAt P i).kind <;> simp only [kindNumber, s] at k <;> omega
      rcases this with rfl | rfl <;> simp [newLanes] <;> omega

end Refine.LargeEngine
