import Ogive.Proof.Plan.TermsSteps
/-! # Terms: what each call does to the state -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {𝒯 : Terms} {late : Bool} {a a' : 𝒯.Vals} {s : 𝒯.State}

theorem countable_V (h : 𝒯.H) : Countable (𝒯.V h) := 𝒯.same h 𝒯.blank ▸ 𝒯.countable _
instance (c : 𝒯.Z ⊕ 𝒯.H) : Countable (Two 𝒯.W 𝒯.V c) := by
  cases c
  · exact 𝒯.countable _
  · exact countable_V _
theorem holds_iff {t : 𝒯.T} (h : ∀ d ∈ 𝒯.uses t, a d = a' d) : 𝒯.holds t a ↔ 𝒯.holds t a' :=
  ⟨𝒯.holds_local t a a' h, 𝒯.holds_local t a' a fun d hd => (h d hd).symm⟩
theorem Fact.holds_iff {φ : 𝒯.Fact} (h : ∀ d ∈ φ.reads, a d = a' d) : φ.Holds a ↔ φ.Holds a' := by
  cases φ with
  | seen b y => simp only [Fact.Holds, 𝒯.view_local b a a' h]
  | «at» x z => simp only [Fact.Holds, 𝒯.point_local x a a' h]
  | has x v => simp only [Fact.Holds, h x (List.mem_singleton_self x)]
/-- The law at the point of a handle is the law of the handle. -/
theorem map_law (h : 𝒯.H) (a : 𝒯.Vals) : (𝒯.ν (𝒯.point h a)).map (cast (𝒯.same h a)) = 𝒯.μ h := by
  have key {X X' : Type} (e : X = X') (p : PMF X) (p' : PMF X') (l : HEq p p') : p.map (cast e) = p' := by
    subst e; cases l; exact PMF.map_id _
  exact key _ _ _ (𝒯.law h a)
theorem write_congr {T : Tab 𝒯.W} {l : List 𝒯.H} (h : ∀ x ∈ l, a x = a' x ∧ ∀ d ∈ 𝒯.needs x, a d = a' d) : write a T l = write a' T l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e := 𝒯.point_local x a a' (h x (List.mem_cons_self ..)).2
    have key (z : 𝒯.Z) (p : 𝒯.W z = 𝒯.V x) (z' : 𝒯.Z) (p' : 𝒯.W z' = 𝒯.V x) (e : z = z') (U : Tab 𝒯.W) (v : 𝒯.V x) :
        update U z (some (cast p.symm v)) = update U z' (some (cast p'.symm v)) := by subst e; rfl
    simp only [write, List.foldr_cons] at ih ⊢
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy), ← (h x (List.mem_cons_self ..)).1]
    exact key _ (𝒯.same x a) _ (𝒯.same x a') e _ _
theorem not_mem_needs (h : 𝒯.H) : h ∉ 𝒯.needs h := fun m => lt_irrefl _ (𝒯.rank_lt h h m)
/-- The books read only the values of the handles that the call and the state name. -/
theorem State.next_congr {x : 𝒯.Call} (h : ∀ d ∈ x.names ++ (s.made ++ s.shut).flatMap fun h => h :: 𝒯.needs h, a d = a' d) (r : x.Reply) :
    s.next a x r = s.next a' x r := by
  have n (d) (m : d ∈ x.names) : a d = a' d := h d (List.mem_append_left _ m)
  have o (y) (m : y ∈ s.made ∨ y ∈ s.shut) : a y = a' y ∧ ∀ d ∈ 𝒯.needs y, a d = a' d :=
    ⟨h y (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, List.mem_append.2 m, List.mem_cons_self ..⟩)),
      fun d hd => h d (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, List.mem_append.2 m, List.mem_cons_of_mem _ hd⟩))⟩
  have p (y) (m : y ∈ s.made ∨ y ∈ s.shut) : 𝒯.point y a = 𝒯.point y a' := 𝒯.point_local y a a' (o y m).2
  have e₁ : s.note a x r = s.note a' x r := by
    cases x with
    | ask z => rfl
    | make y => rfl
    | bind y => simp only [State.note, n y (List.mem_cons_self ..), 𝒯.point_local y a a' fun d hd => n d (List.mem_cons_of_mem _ hd)]
    | unlock P =>
      simp only [State.note]
      rw [write_congr fun y hy => o y (.inr (List.mem_filter.1 hy).1),
        List.map_congr_left fun y hy => congrArg (Fact.has y) (o y (.inr (List.mem_filter.1 hy).1)).1,
        List.map_congr_left fun y hy => congrArg (Fact.at y) (p y (.inr (List.mem_filter.1 hy).1))]
    | get y => simp only [State.note, n y (List.mem_singleton_self y)]
    | look b => simp only [State.note, 𝒯.view_local b a a' n]
    | test t => rfl
    | note d => rfl
  have e₂ : s.Meets a x ↔ s.Meets a' x := by
    cases x with
    | ask z => exact exists_congr fun y => and_congr_right fun m => by rw [p y (.inr m)]
    | make y =>
      simp only [State.Meets, 𝒯.point_local y a a' fun d hd => n d (List.mem_cons_of_mem _ hd)]
      exact and_congr_right fun _ => or_congr_right (exists_congr fun y => and_congr_right fun m => by rw [p y (.inl m)])
    | bind y =>
      simp only [State.Meets, 𝒯.point_local y a a' fun d hd => n d (List.mem_cons_of_mem _ hd)]
      exact and_congr_right fun _ => exists_congr fun y => and_congr_right fun m => by rw [p y (.inl (List.mem_filter.1 m).1)]
    | test t => exact holds_iff n
    | _ => rfl
  have f (z) : s.Fresh a z ↔ s.Fresh a' z := and_congr_right fun _ => forall₂_congr fun y m => by rw [p y (.inl m)]
  have k : s.marks a = s.marks a' := by
    unfold State.marks; congr 1; exact List.filterMap_congr fun y m => by rw [(o y (.inl m)).1]
  have e₃ : s.Clash a x r ↔ s.Clash a' x r := by
    cases x with
    | ask z => simp only [State.Clash, f, k]
    | make y => simp only [State.Clash, f, k, n y (List.mem_cons_self ..), 𝒯.point_local y a a' fun d hd => n d (List.mem_cons_of_mem _ hd)]
    | bind y => simp only [State.Clash, f, k, n y (List.mem_cons_self ..), 𝒯.point_local y a a' fun d hd => n d (List.mem_cons_of_mem _ hd)]
    | _ => rfl
  simp only [State.next, e₁, e₂, e₃]
theorem reply_congr {T : Tab 𝒯.W} {x : 𝒯.Call} (n : ∀ d ∈ x.names, a d = a' d) : reply a T x = reply a' T x := by
  cases x with
  | get y => simp only [reply, n y (List.mem_singleton_self y)]
  | look b => simp only [reply, 𝒯.view_local b a a' n]
  | test t => simp only [reply, holds_iff (t := t) n]
  | _ => rfl
/-- After a stop the run stays stopped, and the charge stands still. -/
theorem State.Stop.next (h : s.Stop) (a : 𝒯.Vals) (x : 𝒯.Call) (r : x.Reply) : (s.next a x r).Stop ∧ (s.next a x r).charge = s.charge := by
  rcases h with h | h
  · exact ⟨.inl (.inl h), if_pos h⟩
  · have : (s.next a x r).charge = ⊤ := by simp only [State.next, h, top_add, ite_self]
    exact ⟨.inr this, this.trans h.symm⟩
theorem State.next_charge (h : ¬ s.hit) (a : 𝒯.Vals) (x : 𝒯.Call) (r : x.Reply) : (s.next a x r).charge = s.charge + s.cost x := if_neg h
theorem State.next_hit (a : 𝒯.Vals) (x : 𝒯.Call) (r : x.Reply) : (s.next a x r).hit ↔ s.hit ∨ s.Meets a x ∨ s.Clash a x r := Iff.rfl
theorem State.fee_ne_top {l : List 𝒯.H} : s.fee l ≠ ⊤ ↔ ∀ d ∈ l, d ∈ s.made := by unfold State.fee; split_ifs with m <;> simpa using m
theorem State.sane_start : (State.start : 𝒯.State).Sane := ⟨by simp [State.start], by simp [State.start], by simp [State.start]⟩
/-- A call at a finite cost keeps the state sane. -/
theorem State.Sane.next (h : s.Sane) (a : 𝒯.Vals) {x : 𝒯.Call} (r : x.Reply) (c : s.cost x ≠ ⊤) : (s.next a x r).Sane := by
  replace c : s.prices x ≠ ⊤ := (ENNReal.add_ne_top.1 c).1
  have f {l : List 𝒯.H} {y : ℝ≥0∞} (c : s.fee l + y ≠ ⊤) : ∀ d ∈ l, d ∈ s.made := State.fee_ne_top.1 (ENNReal.add_ne_top.1 c).1
  obtain ⟨h₁, h₂, h₃⟩ := h
  cases x with
  | ask z => exact ⟨h₁, h₂, h₃⟩
  | test t => exact ⟨h₁, h₂, h₃⟩
  | note d => exact ⟨h₁, h₂, h₃⟩
  | get y => exact ⟨h₁, h₂, List.forall_mem_cons.2 ⟨State.fee_ne_top.1 c, h₃⟩⟩
  | look b => exact ⟨h₁, h₂, List.forall_mem_cons.2 ⟨State.fee_ne_top.1 c, h₃⟩⟩
  | make y =>
    by_cases m : y ∈ s.made
    · simpa only [State.next, State.note, if_pos m] using ⟨h₁, h₂, h₃⟩
    · simp only [State.prices, if_neg m, add_assoc] at c
      simp only [State.next, State.note, if_neg m]
      exact ⟨List.forall_mem_cons.2 ⟨List.mem_cons_self .., fun d hd => List.mem_cons_of_mem _ (h₁ d hd)⟩,
        List.forall_mem_cons.2 ⟨fun d hd => List.mem_cons_of_mem _ (f c d hd), fun d hd e he => List.mem_cons_of_mem _ (h₂ d hd e he)⟩,
        fun d hd e he => List.mem_cons_of_mem _ (h₃ d hd e he)⟩
  | bind y =>
    by_cases m : y ∈ s.made
    · simpa only [State.next, State.note, if_pos m] using ⟨h₁, h₂, h₃⟩
    · simp only [State.prices, if_neg m] at c
      split_ifs at c with o
      · exact (c rfl).elim
      simp only [State.next, State.note, if_neg m]
      exact ⟨fun d hd => List.mem_cons_of_mem _ (h₁ d hd),
        List.forall_mem_cons.2 ⟨fun d hd => List.mem_cons_of_mem _ (f c d hd), fun d hd e he => List.mem_cons_of_mem _ (h₂ d hd e he)⟩,
        List.forall_mem_cons.2 ⟨fun d hd => List.mem_singleton.1 hd ▸ List.mem_cons_self .., List.forall_mem_cons.2
          ⟨fun d hd => List.mem_cons_of_mem _ (f c d hd), fun d hd e he => List.mem_cons_of_mem _ (h₃ d hd e he)⟩⟩⟩
  | unlock P =>
    refine ⟨fun d hd => h₁ d (List.mem_filter.1 hd).1, h₂, fun φ hφ => ?_⟩
    simp only [State.next, State.note, List.mem_append, List.mem_map] at hφ
    rcases hφ with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | hφ
    · exact fun d hd => List.mem_singleton.1 hd ▸ h₁ y (List.mem_filter.1 hy).1
    · exact h₂ y (h₁ y (List.mem_filter.1 hy).1)
    · exact h₃ φ hφ
end Ogive.Terms
