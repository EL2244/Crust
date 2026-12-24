import KeyMoves.Proof.Courses

/-! # The test of all working keys that were ever held -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {s s' : State T} {tr : List (State T)} {x : Act T} {t : Pos T → Val T}

/-- One step adds at most one working key. -/
theorem Did.held_finite (d : Did D C k s x s') (h : {y : Place × T.Name | ((s.place y.1).works y.2).isSome}.Finite) :
    {y : Place × T.Name | ((s'.place y.1).works y.2).isSome}.Finite := by
  refine (h.union (Set.Subsingleton.finite
    (s := {y : Place × T.Name | ((s'.place y.1).works y.2).isSome ∧ ¬ ((s.place y.1).works y.2).isSome}) ?_)).subset
    fun y hy => (Classical.em (((s.place y.1).works y.2).isSome = true)).imp id (And.intro hy)
  rintro ⟨p, a⟩ ⟨h₁, n₁⟩ ⟨q, b⟩ ⟨h₂, n₂⟩
  obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 h₁
  obtain ⟨w', e'⟩ := Option.isSome_iff_exists.1 h₂
  obtain ⟨K, j, G, _, Q, m, -, -, c⟩ := (d.works e).resolve_left fun e => n₁ (Option.isSome_iff_exists.2 ⟨_, e⟩)
  obtain ⟨K', j', G', _, Q', m', -, -, c'⟩ := (d.works e').resolve_left fun e => n₂ (Option.isSome_iff_exists.2 ⟨_, e⟩)
  rcases c with ⟨R, rest, rfl, rfl, -⟩ | ⟨o, rfl, rfl, -⟩ <;> rcases c' with ⟨R', rest', c', rfl, -⟩ | ⟨o', c', rfl, -⟩
  · obtain ⟨rfl, rfl, a, b, rfl, -⟩ := Act.holdBare.inj c'
    cases m.seat.symm.trans m'.seat
    cases m.gen.symm.trans m'.gen
    rw [a, b]
  · cases c'
  · cases c'
  · obtain ⟨rfl, rfl, a, -⟩ := Act.holdPadded.inj c'
    rw [a]
theorem Trace.held_finite (h : Trace D C k tr) : {y : State T × Place × T.Name | y.1 ∈ tr ∧ ((y.1.place y.2.1).works y.2.2).isSome}.Finite := by
  have one (s) (hs : s ∈ tr) : {y : Place × T.Name | ((s.place y.1).works y.2).isSome}.Finite := by
    obtain ⟨pre, -, h⟩ := h.upTo hs
    exact h.ind (P := fun s _ => {y : Place × T.Name | ((s.place y.1).works y.2).isSome}.Finite) (by simp) (fun _ _ _ a => a) fun _ _ _ _ _ d a => d.held_finite a
  refine ((List.finite_toSet tr).biUnion fun s hs => (one s hs).image (s, ·)).subset ?_
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  exact Set.mem_biUnion hs ⟨y, hy, rfl⟩

theorem plain_falseShift (st : State T) (p kid) : Plain (falseShift D k st p kid) :=
  (plain_member ..).bind fun _ => .bind (.some? _) fun _ => (plain_admitted ..).bind fun _ =>
    .bind (.sumOver _ fun _ => .map _ (.read _ _ _)) fun _ => .guard _
theorem tab_mapM {X α : Type} (l : List X) {c : X → Code T α} (h : ∀ x, Plain (c x)) :
    NoDraw (l.mapM fun x => (c x).run : Tab T _) ∧ ∀ t, tabVal t (l.mapM fun x => (c x).run) = some (l.map fun x => val t (c x)) := by
  induction l with
  | nil => exact ⟨trivial, fun _ => rfl⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine ⟨noDraw_bind (h a) fun _ => noDraw_bind ih.1 fun _ => trivial, fun t => (tabVal_bind ..).trans ?_⟩
    rw [(h a).tabVal_run]
    exact (tabVal_bind ..).trans (by rw [ih.2]; rfl)
theorem noDraw_falseShifts : NoDraw (falseShifts D k tr) := by
  unfold falseShifts; split
  exacts [noDraw_map _ (tab_mapM _ fun _ => plain_falseShift ..).1, trivial]
/-- The test finds each false shift of a course, and beside finitely many working keys it finds nothing else. -/
theorem falseShifts_val (t : Pos T → Val T) : ∃ r : Prop, tabVal t (falseShifts D k tr) = some r ∧
    ((∃ s ∈ tr, ∃ p kid, val t (falseShift D k s p kid) = some ()) → r) ∧
    ({y : State T × Place × T.Name | y.1 ∈ tr ∧ ((y.1.place y.2.1).works y.2.2).isSome}.Finite → r →
      ∃ s ∈ tr, ∃ p kid, val t (falseShift D k s p kid) = some ()) := by
  unfold falseShifts; split
  · rename_i h
    rw [tabVal_map, (tab_mapM _ fun _ => plain_falseShift ..).2]
    refine ⟨_, rfl, fun ⟨s, hs, p, kid, e⟩ => List.mem_map.2 ⟨(s, p, kid), by_contra fun n => ?_, e⟩, fun _ e => ?_⟩
    · simp only [mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hs, true_and, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at n
      simp [falseShift, n] at e
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 e
      exact ⟨y.1, (h.mem_toFinset.1 (mem_toList.1 hy)).1, _, _, e⟩
  · exact ⟨True, rfl, fun _ => trivial, fun a => absurd a ‹_›⟩
theorem LoadsTrue.passes (h : Trace D C k tr) (H : LoadsTrue D k t tr) {r} (e : tabVal t (falseShifts D k tr) = some r) : ¬ r := fun w => by
  obtain ⟨r', e', -, a⟩ := falseShifts_val (D := D) (k := k) (tr := tr) t
  cases e.symm.trans e'
  obtain ⟨st, hs, p, kid, this⟩ := a h.held_finite w
  simp only [falseShift, val_bind, val_some?, Option.bind_eq_some_iff] at this
  obtain ⟨⟨K, j, G⟩, hm, x, hx, ⟨s, j', y⟩, ad, all, ha, g⟩ := this
  obtain ⟨-, hs', -, rfl⟩ := admitted_of ad
  rw [val_sumOver t _ _ (fun U => (t (some (namedSeeds D st x.su s U), D.H (.seed x.su U x.use))).1.1) fun _ _ => by simp] at ha
  cases ha
  simp [H st hs _ _ x hx s hs' G (member_of hm).2] at g

end KeyMoves
