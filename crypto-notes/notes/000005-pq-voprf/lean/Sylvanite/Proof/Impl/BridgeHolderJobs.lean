import Sylvanite.Proof.Impl.BridgeHolderLoops
/-! The table of jobs. -/
open Aeneas Aeneas.Std sylvanite_bridge Result holder

namespace Sylvanite.Impl.Hold
variable {K St : Type}

abbrev live (l : List (Option (Job St))) : List (Job St) := l.filterMap id
def find (l : List (Option (Job St))) (c : U64) : Option (Job St) := (l.find? (is c)).join
def Once (l : List (Option (Job St))) : Prop := ((live l).map (·.number)).Nodup

theorem count_live (l : List (Option (Job St))) : l.countP (·.isSome) = (live l).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [ih, live]

theorem find_none {l : List (Option (Job St))} {c} : find l c = none ↔ ∀ j ∈ live l, j.number ≠ c := by
  induction l with
  | nil => simp [find]
  | cons x l ih =>
    cases x with
    | none => simpa [find, is] using ih
    | some x =>
      by_cases e : x.number = c
      · simp [find, is, e]
      · have : find (some x :: l) c = find l c := by simp only [find, List.find?_cons, is, Option.any_some, e, decide_false]
        rw [this, ih]; exact ⟨fun h j m => (List.mem_cons.1 m).elim (· ▸ e) (h j), fun h j m => h j (List.mem_cons_of_mem _ m)⟩

theorem find_some {l : List (Option (Job St))} (o : Once l) {c j} : find l c = some j ↔ j ∈ live l ∧ j.number = c := by
  have a : ∀ j, find l c = some j → j ∈ live l ∧ j.number = c := fun j e => by
    obtain ⟨x, e, rfl⟩ : ∃ x, l.find? (is c) = some x ∧ x = some j := by simpa [find, Option.join_eq_some_iff] using e
    exact ⟨by simpa using List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
  refine ⟨a j, fun ⟨m, e⟩ => ?_⟩
  cases q : find l c with
  | none => exact (find_none.1 q j m e).elim
  | some i => exact congrArg some (List.inj_on_of_nodup_map o (a i q).1 m ((a i q).2.trans e.symm))

/-- What `find` returns if `a` has the jobs of `b` and `j`. -/
theorem find_perm {a b : List (Option (Job St))} {j} (p : (live a).Perm (j :: live b)) (o : Once a) :
    Once b ∧ find b j.number = none ∧ find a j.number = some j ∧ ∀ d, d ≠ j.number → find a d = find b d := by
  have n : ((j :: live b).map (·.number)).Nodup := (p.map _).nodup_iff.1 o
  rw [List.map_cons, List.nodup_cons] at n
  refine ⟨n.2, find_none.2 fun i m e => n.1 (List.mem_map.2 ⟨i, m, e⟩), (find_some o).2 ⟨p.mem_iff.2 (by simp), rfl⟩,
    fun d ne => Option.ext fun i => ?_⟩
  rw [find_some o, find_some n.2, p.mem_iff, List.mem_cons]
  exact ⟨fun ⟨m, e⟩ => ⟨m.resolve_left fun q => ne (q ▸ e.symm), e⟩, fun ⟨m, e⟩ => ⟨.inr m, e⟩⟩

theorem once_perm {a b : List (Option (Job St))} {j} (p : (live a).Perm (j :: live b)) (o : Once b)
    (n : find b j.number = none) : Once a :=
  (p.map _).nodup_iff.2 (List.nodup_cons.2 ⟨fun m => by
    obtain ⟨i, m, e⟩ := List.mem_map.1 m; exact find_none.1 n i m e, o⟩)

theorem live_set {l : List (Option (Job St))} {i} (h : i < l.length) (x) :
    (live (l.set i x)).Perm (x.toList ++ live (l.eraseIdx i)) ∧ (live l).Perm (l[i].toList ++ live (l.eraseIdx i)) := by
  have a : ∀ l : List (Option (Job St)), ∀ h : i < l.length, (live l).Perm (l[i].toList ++ live (l.eraseIdx i)) :=
    fun l h => ((List.getElem_cons_eraseIdx_perm h).symm.filterMap id).trans (by cases l[i] <;> exact .refl _)
  exact ⟨by have := a (l.set i x) (by simpa using h); rwa [List.eraseIdx_set_eq, List.getElem_set_self] at this, a l h⟩

theorem take_spec (v : alloc.vec.Vec (Option (Job St))) (c : U64) : take v c ⦃ o v' =>
    o = find v.val c ∧ v'.length = v.length ∧ (o = none → v' = v) ∧ (live v.val).Perm (o.toList ++ live v'.val) ⦄ := by
  unfold take
  dsimp only
  step with job_at_spec as ⟨i, hi⟩
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hi
  split
  · have hl : i.val < v.val.length := by scalar_tac
    step as ⟨x, back, hx, hb⟩
    subst hb
    have f : v.val.find? (is c) = some x := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨?_, i.val, hl, hx.symm, fun j hj => ?_⟩
      · rw [hx]; simpa only [← hi] using List.findIdx_getElem (p := is c) (xs := v.val) (w := hi ▸ hl)
      · simpa using List.not_of_lt_findIdx (hi ▸ hj)
    have s := List.find?_some f
    refine ⟨by rw [find, f]; rfl, by simp, fun e => ?_, ?_⟩
    · have e : x = none := e
      simp [e] at s
    · have := live_set hl none
      simp only [core.mem.replace, alloc.vec.Vec.set_val_eq]
      exact (hx ▸ this.2).trans (List.Perm.append_left _ this.1.symm)
  · simp only [WP.spec_ok]
    have : v.val.findIdx (is c) = v.val.length := by have := List.findIdx_le_length (p := is c) (xs := v.val); scalar_tac
    refine ⟨?_, rfl, fun _ => rfl, by simp⟩
    rw [find, List.find?_eq_none.2 fun x m => by simpa using List.findIdx_eq_length.1 this x m]; rfl

theorem job_lt {l : List (Option (Job St))} {c} : l.findIdx (is c) < l.length ↔ find l c ≠ none := by
  rw [List.findIdx_lt_length, Ne, find_none]
  simp only [not_forall, not_not, List.mem_filterMap, id]
  refine ⟨fun ⟨x, m, e⟩ => ?_, fun ⟨j, ⟨x, m, e⟩, q⟩ => ⟨x, m, by simp [e, q]⟩⟩
  cases x with
  | none => simp at e
  | some j => exact ⟨j, ⟨_, m, rfl⟩, by simpa using e⟩

theorem place_spec (v : alloc.vec.Vec (Option (Job St))) (j : Job St) (n : ℕ) (hn : n ≤ 1024) (l : v.length ≤ n)
    (o : (live v.val).length < n) : place v j ⦃ v' => v'.length ≤ n ∧ (live v'.val).Perm (j :: live v.val) ⦄ := by
  unfold place
  dsimp only
  step with free_at_spec as ⟨i, s1, s2, s3⟩
  simp only [alloc.vec.Vec.deref, Slice.from_val, Slice.length] at s1 s2 s3
  split
  · have e : i.val = v.val.length := by scalar_tac
    rw [e, List.take_length] at s2
    have : (live v.val).length = v.val.length := by rw [← count_live, List.countP_eq_length]; exact s2
    step as ⟨w, hw⟩
    exact ⟨by simp only [alloc.vec.Vec.length, hw]; simp; omega, by simp [hw, live]⟩
  · have e : i.val < v.val.length := by scalar_tac
    step as ⟨_, b, _, hb⟩
    subst hb
    have := live_set e (some j)
    rw [List.getElem?_eq_getElem e] at s3
    have z : v.val[i.val] = none := s3
    rw [z] at this
    exact ⟨by simpa using l, by simpa using this.1.trans (List.Perm.cons _ this.2.symm)⟩

end Sylvanite.Impl.Hold
