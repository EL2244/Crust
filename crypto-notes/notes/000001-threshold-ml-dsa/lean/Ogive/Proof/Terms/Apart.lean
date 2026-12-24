import Ogive.Proof.Terms.LedgerAlong
/-! # Terms at fixed tables: marks are apart until a stop

In both worlds, while no call has hit and the charge is finite, two cells that were read have one mark only if they are one cell, and a cell that is read after a value
was noted has this mark only if it was read before. -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {𝒯 : Terms} (late : Bool) (G : 𝒯.Table) {s : 𝒯.State}

/-- The answer that a public call at z gets now. -/
def State.now (s : 𝒯.State) (z : 𝒯.Z) : 𝒯.W z := (s.shown late z).getD (G.pub z)
theorem State.now_false (z : 𝒯.Z) : s.now false G z = G.pub z := rfl
theorem State.now_true (z : 𝒯.Z) : s.now true G z = (s.written z).getD (G.pub z) := rfl
theorem step_ask (z : 𝒯.Z) : (step late G (.ask z) s).1 = s.now late G z := rfl
/-- The cell at z was read, and has the mark d. -/
def State.Marked (s : 𝒯.State) (z : 𝒯.Z) (d : 𝒯.D) : Prop :=
  (z ∈ s.asked ∧ 𝒯.mark z (s.now late G z) = some d) ∨ ∃ h ∈ s.made, 𝒯.point h (val late G) = z ∧ 𝒯.stamp h (val late G h) = some d
/-- What holds until a stop. -/
structure State.Sound (s : 𝒯.State) : Prop where
  tidy : s.Tidy
  opened : ∀ h ∈ s.made, h ∉ s.shut → s.now late G (𝒯.point h (val late G)) = shows (val late G) h
  lone : ∀ h ∈ s.shut, 𝒯.point h (val late G) ∉ s.asked ∧ ∀ h' ∈ s.made, 𝒯.point h' (val late G) = 𝒯.point h (val late G) → h' = h
  written : ∀ z, (s.written z).isSome → ∃ h ∈ s.made, h ∉ s.shut ∧ 𝒯.own h ∧ 𝒯.point h (val late G) = z
  heard : ∀ z ∈ s.asked, ∀ d, 𝒯.mark z (s.now late G z) = some d → d ∈ s.heard
  apart : ∀ z z' d, s.Marked late G z d → s.Marked late G z' d → z = z'
variable {late G}
theorem mark_shows (a : 𝒯.Vals) (h : 𝒯.H) : 𝒯.mark (𝒯.point h a) (shows a h) = 𝒯.stamp h (a h) := by
  rw [𝒯.mark_point, shows, cast_cast, cast_eq]
theorem pub_point {h : 𝒯.H} (m : ¬ (late ∧ 𝒯.own h)) : G.pub (𝒯.point h (val late G)) = shows (val late G) h := by
  rw [shows, eq_cast_iff_heq]
  exact (cast_heq _ _).symm.trans (heq_of_eq ((val_eq G h).trans (if_neg m)).symm)
theorem State.now_of_none {z : 𝒯.Z} (m : ¬ (s.written z).isSome) : s.now late G z = G.pub z := by
  cases late
  · rfl
  · rw [now_true, Option.not_isSome_iff_eq_none.1 m]; rfl
theorem State.now_congr {s' : 𝒯.State} {z : 𝒯.Z} (e : s'.written z = s.written z) : s'.now late G z = s.now late G z := by
  cases late
  · rfl
  · rw [now_true, now_true, e]
theorem State.Marked.mem_marks (h : s.Sound late G) {z : 𝒯.Z} {d : 𝒯.D} (m : s.Marked late G z d) : d ∈ s.marks (val late G) := by
  rcases m with ⟨m, e⟩ | ⟨x, m, -, e⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (h.heard z m d e))
  · exact List.mem_append_right _ (List.mem_filterMap.2 ⟨x, m, e⟩)
theorem State.sound_start : (State.start : 𝒯.State).Sound late G :=
  ⟨tidy_start, by simp [start], by simp [start], by simp [start], by simp [start], by simp [start, Marked]⟩
/-- A handle that is not shut and was not written at shows the value at its point. -/
theorem State.Sound.bound (h : s.Sound late G) {x : 𝒯.H} (o : ¬ 𝒯.own x) (n : ∀ y ∈ s.guarded, 𝒯.point x (val late G) ≠ 𝒯.point y (val late G)) :
    s.now late G (𝒯.point x (val late G)) = shows (val late G) x := by
  rw [State.now_of_none fun w => ?_, pub_point fun k => o k.2]
  obtain ⟨y, m, -, k, e⟩ := h.written _ w
  exact n y (List.mem_filter.2 ⟨m, by simp [k]⟩) e.symm
/-- After an unlock the answers at points that were called stay, and each unlocked point shows the value of its handle. -/
theorem State.Sound.now_unlock (h : s.Sound late G) (P : 𝒯.H → Prop) {z : 𝒯.Z} (n : ∀ x ∈ s.shut, 𝒯.point x (val late G) ≠ z) :
    (s.next (val late G) (.unlock P) ()).now late G z = s.now late G z :=
  State.now_congr (write_off _ fun x m => n x (List.mem_filter.1 m).1)
theorem State.Sound.now_unlocked (h : s.Sound late G) {P : 𝒯.H → Prop} {x : 𝒯.H} (m : x ∈ s.shut) (p : P x) :
    (s.next (val late G) (.unlock P) ()).now late G (𝒯.point x (val late G)) = shows (val late G) x := by
  have one y (r : y ∈ s.shut) : 𝒯.point y (val late G) = 𝒯.point x (val late G) → y = x := (h.lone x m).2 y (h.tidy.sub.subset r)
  by_cases o : late ∧ 𝒯.own x
  · obtain ⟨rfl, o⟩ := o
    rw [State.now_true, State.written_unlock, write_at _ (List.mem_filter.2 ⟨m, by simp [p, o]⟩) fun y r => one y (List.mem_filter.1 r).1]; rfl
  · rw [← pub_point o]
    cases late
    · rfl
    refine State.now_of_none fun w => ?_
    rcases (write_isSome _).1 w with w | ⟨y, r, e⟩
    · obtain ⟨y, r, k, -, e⟩ := h.written _ w
      exact k ((h.lone x m).2 y r e ▸ m)
    · obtain rfl := one y (List.mem_filter.1 r).1 e
      exact o ⟨rfl, (by simpa using (List.mem_filter.1 r).2 : _ ∧ _).2⟩
/-- A marked cell after a call was marked before, or it is new and its mark is new. -/
theorem State.Sound.marked_next (h : s.Sound late G) {x : 𝒯.Call} (n : ¬ (step late G x s).2.Stop) {z : 𝒯.Z} {d : 𝒯.D}
    (m : (step late G x s).2.Marked late G z d) : s.Marked late G z d ∨ (d ∉ s.marks (val late G) ∧ s.Fresh (val late G) z ∧
      (x = .ask z ∨ ∃ y, (x = .make y ∨ x = .bind y) ∧ 𝒯.point y (val late G) = z)) := by
  obtain ⟨n₀, n₁, n₂⟩ := State.not_hit_of_next fun k => n (.inl k)
  have old {z d} (k : ¬ s.Fresh (val late G) z) (sh : ∀ y ∈ s.shut, 𝒯.point y (val late G) ≠ z) (e : 𝒯.mark z (s.now late G z) = some d) :
      s.Marked late G z d := by
    by_cases r : z ∈ s.asked
    · exact .inl ⟨r, e⟩
    · obtain ⟨y, u, rfl⟩ : ∃ y ∈ s.made, 𝒯.point y (val late G) = z := by by_contra c; exact k ⟨r, fun y r e => c ⟨y, r, e⟩⟩
      exact .inr ⟨y, u, rfl, by rwa [h.opened y u fun t => sh y t rfl, mark_shows] at e⟩
  cases x with
  | ask w =>
    rcases m with ⟨m, e⟩ | m
    · rcases List.mem_cons.1 m with rfl | m
      · by_cases f : s.Fresh (val late G) z
        · exact .inr ⟨fun k => n₂ ⟨f, d, e, k⟩, f, .inl rfl⟩
        · exact .inl (old f (fun y r e => n₁ ⟨y, r, e⟩) e)
      · exact .inl (.inl ⟨m, e⟩)
    · exact .inl (.inr m)
  | make y =>
    by_cases r : y ∈ s.made
    · rw [step_snd, State.next_make_old _ _ r] at m; exact .inl m
    rcases m with ⟨m, e⟩ | ⟨w, m, e, e'⟩
    · exact .inl (.inl ⟨by simpa using m, by rwa [State.now_congr (s := s) (by simp)] at e⟩)
    · rw [step_snd, State.made_make, if_neg r] at m
      rcases List.mem_cons.1 m with rfl | m
      · have f : s.Fresh (val late G) (𝒯.point w (val late G)) := ⟨fun k => n₁ ⟨r, .inl k⟩, fun u k e => n₁ ⟨r, .inr ⟨u, k, e.symm⟩⟩⟩
        exact .inr ⟨fun k => n₂ ⟨r, f, d, e', k⟩, e ▸ f, .inr ⟨w, .inl rfl, e⟩⟩
      · exact .inl (.inr ⟨w, m, e, e'⟩)
  | bind y =>
    by_cases r : y ∈ s.made
    · rw [step_snd, State.next_bind_old _ _ r] at m; exact .inl m
    rcases m with ⟨m, e⟩ | ⟨w, m, e, e'⟩
    · exact .inl (.inl ⟨by simpa using m, by rwa [State.now_congr (s := s) (by simp)] at e⟩)
    · rw [step_snd, State.made_bind, if_neg r] at m
      rcases List.mem_cons.1 m with rfl | m
      · subst e
        by_cases f : s.Fresh (val late G) (𝒯.point w (val late G))
        · exact .inr ⟨fun k => n₂ ⟨r, f, d, e', k⟩, f, .inr ⟨w, .inr rfl, rfl⟩⟩
        · have o : ¬ 𝒯.own w := fun o => n (.inr (by simp [State.next_charge n₀, State.cost, State.prices, r, o]))
          have g u (k : u ∈ s.guarded) : 𝒯.point w (val late G) ≠ 𝒯.point u (val late G) := fun e => n₁ ⟨r, u, k, e⟩
          refine .inl (old f (fun u k e => g u (List.mem_filter.2 ⟨h.tidy.sub.subset k, by simp [k]⟩) e.symm) ?_)
          rw [h.bound o g, mark_shows, e']
      · exact .inl (.inr ⟨w, m, e, e'⟩)
  | unlock P =>
    rcases m with ⟨m, e⟩ | m
    · exact .inl (.inl ⟨m, by rwa [step_snd, h.now_unlock P fun y r k => (h.lone y r).1 (k ▸ m)] at e⟩)
    · exact .inl (.inr m)
  | _ => exact .inl m
theorem State.Sound.next (h : s.Sound late G) {x : 𝒯.Call} (n : ¬ (step late G x s).2.Stop) : (step late G x s).2.Sound late G := by
  obtain ⟨n₀, n₁, n₂⟩ := State.not_hit_of_next fun k => n (.inl k)
  have ap z z' d (m : (step late G x s).2.Marked late G z d) (m' : (step late G x s).2.Marked late G z' d) : z = z' := by
    rcases h.marked_next n m with k | ⟨k, -, c⟩ <;> rcases h.marked_next n m' with k' | ⟨k', -, c'⟩
    · exact h.apart z z' d k k'
    · exact (k' (k.mem_marks h)).elim
    · exact (k (k'.mem_marks h)).elim
    · rcases c with rfl | ⟨y, rfl | rfl, e⟩ <;> rcases c' with c' | ⟨y', c' | c', e'⟩ <;> cases c' <;> first | rfl | exact e.symm.trans e'
  have ti := h.tidy.next (val late G) x (step late G x s).1
  cases x with
  | ask w =>
    refine ⟨ti, h.opened, fun y r => ⟨fun k => ?_, (h.lone y r).2⟩, h.written, fun z m d e => ?_, ap⟩
    · exact (List.mem_cons.1 k).elim (fun e => n₁ ⟨y, r, e⟩) (h.lone y r).1
    · rcases List.mem_cons.1 m with rfl | m
      · exact List.mem_append_left _ (Option.mem_toList.2 e)
      · exact List.mem_append_right _ (h.heard z m d e)
  | make y =>
    by_cases r : y ∈ s.made
    · rwa [step_snd, State.next_make_old _ _ r]
    have w z : (step late G (.make y) s).2.now late G z = s.now late G z := State.now_congr (by simp)
    refine ⟨ti, fun u => ?_, fun u => ?_, fun z => ?_, fun z => ?_, ap⟩ <;> (try rw [w]) <;>
      simp only [step_snd, State.made_make, State.shut_make, State.asked_make, State.written_make, State.heard_make, if_neg r, List.mem_cons]
    · exact fun k k' => h.opened u (k.resolve_left fun e => k' (.inl e)) fun e => k' (.inr e)
    · rintro (rfl | k)
      · exact ⟨fun k => n₁ ⟨r, .inl k⟩, fun v k e => k.resolve_right fun k => n₁ ⟨r, .inr ⟨v, k, e.symm⟩⟩⟩
      · refine ⟨(h.lone u k).1, fun v k' e => k'.elim (fun c => ?_) fun k' => (h.lone u k).2 v k' e⟩
        exact (n₁ ⟨r, .inr ⟨u, h.tidy.sub.subset k, c ▸ e⟩⟩).elim
    · intro k
      obtain ⟨u, m, k, o⟩ := h.written z k
      exact ⟨u, .inr m, fun c => c.elim (fun e => r (e ▸ m)) k, o⟩
    · exact h.heard z
  | bind y =>
    by_cases r : y ∈ s.made
    · rwa [step_snd, State.next_bind_old _ _ r]
    have w z : (step late G (.bind y) s).2.now late G z = s.now late G z := State.now_congr (by simp)
    have o : ¬ 𝒯.own y := fun o => n (.inr (by simp [State.next_charge n₀, State.cost, State.prices, r, o]))
    have g u (k : u ∈ s.guarded) : 𝒯.point y (val late G) ≠ 𝒯.point u (val late G) := fun e => n₁ ⟨r, u, k, e⟩
    refine ⟨ti, fun u => ?_, fun u => ?_, fun z => ?_, fun z => ?_, ap⟩ <;> (try rw [w]) <;>
      simp only [step_snd, State.made_bind, State.shut_bind, State.asked_bind, State.written_bind, State.heard_bind, if_neg r, List.mem_cons]
    · rintro (rfl | k) k'
      exacts [h.bound o g, h.opened u k k']
    · refine fun k => ⟨(h.lone u k).1, fun v k' e => k'.elim (fun c => ?_) fun k' => (h.lone u k).2 v k' e⟩
      exact (g u (List.mem_filter.2 ⟨h.tidy.sub.subset k, by simp [k]⟩) (c ▸ e)).elim
    · intro k
      obtain ⟨u, m, k⟩ := h.written z k
      exact ⟨u, .inr m, k⟩
    · exact h.heard z
  | unlock P =>
    have sub u (k : u ∈ (step late G (.unlock P) s).2.shut) : u ∈ s.shut := (List.mem_filter.1 k).1
    refine ⟨ti, fun u m k => ?_, fun u k => h.lone u (sub u k), fun z k => ?_, fun z m d e => h.heard z m d ?_, ap⟩
    · by_cases r : u ∈ s.shut
      · exact h.now_unlocked r (by_contra fun p => k (List.mem_filter.2 ⟨r, by simpa using p⟩))
      · exact (h.now_unlock P fun y t e => r ((h.lone y t).2 u m e.symm ▸ t)).trans (h.opened u m r)
    · rcases (write_isSome _).1 k with k | ⟨y, r, e⟩
      · obtain ⟨u, m, k, o⟩ := h.written z k
        exact ⟨u, m, fun c => k (sub u c), o⟩
      · have ⟨r, p⟩ := List.mem_filter.1 r
        have p : P y ∧ 𝒯.own y := by simpa using p
        exact ⟨y, h.tidy.sub.subset r, fun c => by simpa [p.1] using (List.mem_filter.1 c).2, p.2, e⟩
    · rwa [step_snd, h.now_unlock P fun y r k => (h.lone y r).1 (k ▸ m)] at e
  | _ => exact ⟨ti, h.opened, h.lone, h.written, h.heard, ap⟩
end Ogive.Terms
