import Refine.Seed.Proof.Batch.Stages

/-! # Replays on two sets of types -/

noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Classical Finset _root_.Seed.Phase

variable {F : Type} [Field F] {τ τ' : Types} {q : Plan F τ} {q' : Plan F τ'} {H : _root_.Seed.Phase.Tables F τ}
  {H' : _root_.Seed.Phase.Tables F τ'}
  {n : Member F τ} {n' : Member F τ'} {sd : F → Option τ.Bs} {sd' : F → Option τ'.Bs}

theorem compare_congr (ha : active q n = active q' n') {s c c' b b'}
    (h1 : ∀ j ∈ active q' n', n.seen s j = none ↔ n'.seen s j = none) (h2 : ∀ j ∈ active q' n', b j = none ↔ b' j = none)
    (h3 : ∀ j ∈ active q' n', ∀ x ∈ n.seen s j, ∀ x' ∈ n'.seen s j, ∀ y ∈ b j, ∀ y' ∈ b' j, x = (c, y) ↔ x' = (c', y')) :
    _root_.Seed.Phase.compare q n s c b = _root_.Seed.Phase.compare q' n' s c' b' := by
  have e : {j ∈ active q n | n.seen s j = none ∨ b j = none} = {j ∈ active q' n' | n'.seen s j = none ∨ b' j = none} := by
    rw [ha]; exact filter_congr fun j hj => or_congr (h1 j hj) (h2 j hj)
  unfold _root_.Seed.Phase.compare
  dsimp only
  rw [e, ha]
  refine Prod.ext (filter_congr fun j hj => ?_) rfl
  have a := h1 j hj; have d := h2 j hj; have g := h3 j hj
  rcases u : n.seen s j with _ | x <;> rcases u' : n'.seen s j with _ | x' <;> rcases v : b j with _ | y <;>
    rcases v' : b' j with _ | y' <;> simp_all

theorem statements_congr {β : Type} {a : τ.Id → β} {a' : τ'.Id → β} (i1 : a.Injective) (i2 : a'.Injective)
    (ha : active q n = active q' n') (h1 : ∀ i ∈ active q' n', (trueId q H n sd i).map a = (trueId q' H' n' sd' i).map a')
    (h2 : ∀ j i, (entry n j i).map (Prod.map id a) = (entry n' j i).map (Prod.map id a'))
    (h3 : ∀ j i, (trueShare q H n sd j i).isSome = (trueShare q' H' n' sd' j i).isSome)
    (h4 : ∀ j, n.seen .state j = none ↔ n'.seen .state j = none) : statements q H n sd = statements q' H' n' sd' := by
  have k : ∀ j i b y y', a y = a' y' → (entry n j i = some (b, y) ↔ entry n' j i = some (b, y')) := fun j i b y y' e => by
    have := h2 j i
    rcases u : entry n j i with _ | ⟨c, z⟩ <;> rcases u' : entry n' j i with _ | ⟨c', z'⟩ <;> rw [u, u'] at this <;>
      simp only [Option.map_some, Option.map_none, reduceCtorEq, Prod.map_apply, id, Option.some.injEq, Prod.mk.injEq] at this ⊢
    rw [this.1]
    exact and_congr_right' ⟨fun w => i2 (by rw [← this.2, w, e]), fun w => i1 (by rw [this.2, w, e])⟩
  unfold statements
  rw [ha]
  refine Prod.ext (filter_congr fun j _ => ?_) (Prod.ext (filter_congr fun j _ => ?_) (filter_congr fun j _ => h4 j))
  all_goals
    refine exists_congr fun i => and_congr_right fun h => ?_
    have := h1 i h
    rcases u : trueId q H n sd i with _ | y <;> rcases u' : trueId q' H' n' sd' i with _ | y' <;> rw [u, u'] at this <;>
      simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at this
  · simp
  · simp [k j i false y y' this, h3]
  · simp
  · simp [fun b => k j i b y y' this]

theorem results_congr (ha : active q n = active q' n') (h1 : ∀ r, n.seen .gather r = none ↔ n'.seen .gather r = none)
    (h2 : ∀ r, result (active q' n') (trueSlices q H n sd · r) = none ↔
      result (active q' n') (trueSlices q' H' n' sd' · r) = none)
    (h3 : ∀ r, (∃ c y, n.seen .gather r = some (c, .gather (some (trueRead q H n sd, y))) ∧
        y ≠ result (active q' n') (trueSlices q H n sd · r)) ↔
      ∃ c y, n'.seen .gather r = some (c, .gather (some (trueRead q' H' n' sd', y))) ∧
        y ≠ result (active q' n') (trueSlices q' H' n' sd' · r))
    (h4 : ∀ r, (∃ c y, n.seen .gather r = some (c, .gather (some (trueRead q H n sd, y)))) ↔
      ∃ c y, n'.seen .gather r = some (c, .gather (some (trueRead q' H' n' sd', y)))) :
    results q H n sd = results q' H' n' sd' := by
  unfold results
  dsimp only
  rw [ha, filter_congr fun r _ => or_congr (h1 r) (h2 r), filter_congr fun r _ => h3 r]
  refine Prod.ext rfl (Prod.ext (congrArg (_ ∪ ·) (filter_congr fun r _ => ?_)) rfl)
  simpa only [not_exists] using not_congr (h4 r)

theorem replay_congr {two two' : Finset F} (ha : active q n = active q' n') (e0 : n.twice = n'.twice) (e1 : two = two')
    (e2 : ∀ j, (∃ c u, n.seen .join j = some (c, .malformed .join u)) ↔ ∃ c u, n'.seen .join j = some (c, .malformed .join u))
    (e3 : _root_.Seed.Phase.compare q n .join (.name (nameOf q n)) (fun j => (sd j).map fun s => .join (keyPair q H (nameOf q n) j s).1) =
      _root_.Seed.Phase.compare q' n' .join (.name (nameOf q' n')) fun j => (sd' j).map fun s => .join (keyPair q' H' (nameOf q' n') j s).1)
    (e4 : n.joins = none ↔ n'.joins = none)
    (e5 : n'.joins ≠ none →
      _root_.Seed.Phase.compare q n .deal (.run (runOf q n)) (fun i => (trueDeal q H n sd i).map .deal) =
        _root_.Seed.Phase.compare q' n' .deal (.run (runOf q' n')) (fun i => (trueDeal q' H' n' sd' i).map .deal) ∧
      statements q H n sd = statements q' H' n' sd' ∧
      (∀ j i, (trueShare q H n sd j i).isSome = (trueShare q' H' n' sd' j i).isSome) ∧
      _root_.Seed.Phase.compare q n .spread (.counted (recorded q n)) (fun j => some (.spread fun r => q.slice (trueSlices q H n sd j r))) =
        _root_.Seed.Phase.compare q' n' .spread (.counted (recorded q' n'))
          (fun j => some (.spread fun r => q'.slice (trueSlices q' H' n' sd' j r))) ∧
      results q H n sd = results q' H' n' sd') :
    replay q H n sd two = replay q' H' n' sd' two' := by
  unfold replay
  dsimp only
  rw [e0, e1, e3, ha, filter_congr fun j _ => e2 j]
  by_cases c : n'.joins = none
  · rw [if_pos (e4.2 c), if_pos c]
  · obtain ⟨a1, a2, a3, a4, a5⟩ := e5 c
    rw [if_neg (mt e4.1 c), if_neg c, a1, a2, a4, a5]
    simp only [a3]

theorem note_twice {x k s} (h : n.twice ⊆ active q n) : (note q n x k s).twice ⊆ active q (note q n x k s) :=
  fun j hj => by
    simp only [note, mem_union, mem_filter] at hj
    exact hj.elim (h ·) (·.1)
theorem late_twice {x k s} (h : n.twice ⊆ active q n) : (late q n x k s).twice ⊆ active q (late q n x k s) := by
  unfold late; split
  exacts [note_twice h, h]
theorem catchUp_twice {x} (h : n.twice ⊆ active q n) : (catchUp q n x).twice ⊆ active q (catchUp q n x) := by
  unfold catchUp
  dsimp only
  have a := note_twice (x := x) (k := .name (nameOf q n)) (s := .decide) (late_twice (x := x) (k := .name (nameOf q n)) (s := .join) h)
  split
  · exact a
  · exact note_twice (late_twice (late_twice (late_twice a)))

/-- A replay names, and finds silent, active parties alone. -/
theorem replay_sub {two : Finset F} (h : n.twice ⊆ active q n) (h2 : two ⊆ active q n) :
    (replay q H n sd two).1 ⊆ active q n ∧ (replay q H n sd two).2.1 ⊆ active q n := by
  have c : ∀ s k b, (_root_.Seed.Phase.compare q n s k b).1 ⊆ active q n ∧ (_root_.Seed.Phase.compare q n s k b).2.1 ⊆ active q n :=
    fun _ _ _ => ⟨filter_subset _ _, filter_subset _ _⟩
  unfold replay
  dsimp only
  generalize hl : (_ ++ _ : List (Found F)) = l
  have : ∀ y ∈ l, y.1 ⊆ active q n ∧ y.2.1 ⊆ active q n := fun y hy => by
    rw [← hl] at hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain rfl := List.mem_singleton.1 hy
      exact ⟨union_subset (union_subset (union_subset h h2) (filter_subset _ _)) (c ..).1, filter_subset _ _⟩
    split at hy
    · cases hy
    rcases List.mem_append.1 hy with hy | hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      exacts [c .., ⟨filter_subset _ _, filter_subset _ _⟩]
    split at hy
    · cases hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    exacts [c .., ⟨(filter_subset _ _).trans sdiff_subset, union_subset (filter_subset _ _) (filter_subset _ _)⟩]
  rcases e : l.find? _ with _ | y
  · exact ⟨empty_subset _, empty_subset _⟩
  · exact this y (List.mem_of_find?_eq_some e)

end Refine.Seed.BatchTop.Proof.Machine
