import ExactSeeds.Robust.Proof.RunsTurns
/-! # The five rounds up to the last Mark -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Runs
open Classical Finset Function Common Robust.Completes
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)

namespace Scene
variable (E : Scene) (r : Request E.Γ) (h : Held E.ρ)
/-- The true values of Top, Shift and Mark, listed by position. -/
def top0 (a : ℕ) : Tops := if a < r.attempts.length then tops (E.a.2.app (modq (h.nonce (r.name a)))) else 0
def shiftV (side : Bool) (a : ℕ) : PerSlot Fp := onSlots E.Γ.σ side fun P j =>
  (h.slots (r.name a) P j).shift P (shiftsOf E.s (E.chal r [.tops (E.top0 r h)] a).2 P) 0
def markV (side : Bool) (a : ℕ) (v : PerSlot Fp) : PerSlot (ZMod 2) := onSlots E.Γ.σ side fun P j =>
  (h.slots (r.name a) P j).mark (v P j)
def s0 (a : ℕ) : PerSlot Fp := if a < r.attempts.length then E.shiftV r h false a else 0
def φ0 (a : ℕ) : PerSlot (ZMod 2) := if a < r.attempts.length then E.markV r h false a (E.s0 r h a) else 0
def s1 (a : ℕ) : PerSlot Fp := if a < r.attempts.length then (if E.φ0 r h a = 0 then E.shiftV r h true a else 0) else 0
def φ1 (a : ℕ) : PerSlot (ZMod 2) :=
  if a < r.attempts.length then (if E.φ0 r h a = 0 then E.markV r h true a (E.s1 r h a) else 0) else 0
/-- The views after three and after five true replies. -/
def three : List Reply := [.tops (E.top0 r h), .shifts (E.s0 r h), .marks (E.φ0 r h)]
def five : List Reply := [.tops (E.top0 r h), .shifts (E.s0 r h), .marks (E.φ0 r h), .shifts (E.s1 r h), .marks (E.φ1 r h)]
end Scene

variable {E : Scene} {r : Request E.Γ} {n a : ℕ} {st s s' : E.St} {o : Answer E.ρ} {v : List Reply}
theorem grows_seen (hc : Clean s) (e) : Grows s { s with seen := e :: s.seen } :=
  ⟨rfl, List.subset_cons_self _ _, hc, fun _ _ => id⟩
theorem grows_errors (hc : Clean s) (e) (x : Name) (side : Bool) :
    Grows s { s with seen := e :: s.seen, errors := update s.errors x (update (s.errors x) side (some 0)) } := by
  refine ⟨rfl, List.subset_cons_self _ _, fun y d => ?_, fun y d h => ?_⟩ <;>
    by_cases c : y = x <;> by_cases c' : d = side <;> simp_all [hc x d, hc y d, hc y side]
/-- A place of the attempt at position `a` may be read at the view `v`. -/
def Reads (r : Request E.Γ) (v : List Reply) (a : ℕ) (s : E.St) : Prop :=
  2 * E.Γ.f + 1 ≤ #r.O ∧ Sent E.C s r v ∧ a < r.attempts.length ∧ ∃ y, s.owner y = some (r.name a)
theorem name_mem {Γ : Profile} {r : Request Γ} (ha : a < r.attempts.length) : r.name a ∈ r.attempts := by
  rw [Request.name, List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha
theorem At.reads (hon : Online r) (h : At r n st v o s) (own : ∀ x ∈ r.attempts, ∃ y, st.owner y = some x) (g : Grows s s')
    (ha : a < r.attempts.length) : Reads r v a s' := by
  refine ⟨hon.card, (h.grows g).sent, ha, ?_⟩
  rw [g.owner, h.owner]
  exact own _ (name_mem ha)
theorem challenges_host (r : Request E.Γ) (v) : challenges (fixedHash E.H) E.pk r v = pure (E.chal r v) :=
  challenges_fixed r v

theorem look_shift {w x φ} {side : Bool} (hr : Reads r v a s) (hc : Clean s) (hv : side = false ∧ v = [.tops w] ∨ side = true ∧
      v = [.tops w, .shifts x, .marks φ] ∧ φ a = 0 ∧ ∃ y, (r, [.tops w, .shifts x], a, .marks y) ∈ s.seen) :
    let y := onSlots E.Γ.σ side fun P j =>
      (s.values.slots (r.name a) P j).shift P (shiftsOf E.s (E.chal r [.tops w] a).2 P) 0
    E.host (.inr (.look r v a 0)) s = pure (.value (.shifts y), { s with
      seen := (r, v, a, .shifts y) :: s.seen
      errors := update s.errors (r.name a) (update (s.errors (r.name a)) side (some 0)) }) := by
  have c := hc (r.name a) side
  simp only [Scene.host, Robust.host, if_pos (show _ ∧ _ from hr), challenges_host, pure_bind]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, h1, h2⟩ := hv
  · simp only [c]; rfl
  · simp only [c]; exact if_pos ⟨h1, h2⟩
theorem look_mark {w x φ x'} {side : Bool} (hr : Reads r v a s) (he : s.errors (r.name a) side = some 0)
    (hv : side = false ∧ v = [.tops w, .shifts x'] ∨ side = true ∧ v = [.tops w, .shifts x, .marks φ, .shifts x'] ∧ φ a = 0) :
    E.host (.inr (.look r v a 0)) s = pure (.value (.marks (E.markV r s.values side a (x' a))), { s with
      seen := (r, v, a, .marks (E.markV r s.values side a (x' a))) :: s.seen }) := by
  have c : s.errors (r.name a) side ≠ none := by rw [he]; simp
  simp only [Scene.host, Robust.host, if_pos (show _ ∧ _ from hr), challenges_host, pure_bind]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, h1⟩ := hv
  · exact if_pos c
  · exact (if_pos h1).trans (if_pos c)
theorem look_refused {w x φ x'} (hr : Reads r v a s) (h : φ a ≠ 0)
    (hv : v = [.tops w, .shifts x, .marks φ] ∨ v = [.tops w, .shifts x, .marks φ, .shifts x']) :
    E.host (.inr (.look r v a 0)) s = pure (.refused, s) := by
  simp only [Scene.host, Robust.host, if_pos (show _ ∧ _ from hr), challenges_host, pure_bind]
  obtain rfl | rfl := hv
  · exact if_neg fun c => h c.1
  · exact if_neg h

theorem mem_unmarked {Γ : Profile} {r : Request Γ} {l a} : a ∈ r.unmarked l ↔ a < r.attempts.length ∧ ∀ x ∈ l, x a = 0 := by
  simp [Request.unmarked]
theorem tail_goes {Γ : Profile} {r : Request Γ} {w e a more free} (h : pick r a free ≠ none) :
    r.tail w e (a :: more) free [] ≠ .stop := by
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 h
  cases c : r.short
  · rw [(tail_long hg c).1]; nofun
  · rw [tail_early hg c]; nofun

/-- The slot of each attempt has a gate. -/
def Gated {Γ : Profile} (r : Request Γ) : Prop := ∀ a < r.attempts.length, pick r a (List.range r.gates.length) ≠ none
/-- All rounds of a run whose attempts are settled and still own their kept parts. -/
theorem ends_rounds (hon : Online r) (h : At r n st [] .done st) (own : ∀ x ∈ r.attempts, ∃ y, st.owner y = some x)
    (set : ∀ x ∈ r.attempts, st.settled x ≠ none) (pos : 0 < r.attempts.length) :
    E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (9 * r.attempts.length + 6) [] .done) st fun p s =>
      Done r n st (result r st.values (E.five r st.values) (r.unmarked [E.φ0 r st.values, E.φ1 r st.values])
        (List.range r.gates.length)) p s ∧
      (p.2.length = 3 ↔ r.unmarked [E.φ0 r st.values] = []) ∧ (p.2.length = 3 → ∀ j ∈ r.O \ E.C,
        s.party j = { (st.party j).closeRun n ⟨r, p.2, true⟩ with refused := (s.party j).refused }) ∧
      (Gated r → Last r st.values p s) := by
  set H := st.values with hH
  have val {v o s s'} (h : At r n st v o s) (g : Grows s s') : s'.values = H := g.values.trans h.values
  have e0 : E.stepAt r [] = .top := by simp only [Scene.stepAt, Request.step]
  rw [rounds, challenges_fixed, pure_bind, step_fold e0]
  refine ends_bind (ends_forAttempts r _ _ (fun a => tops (E.a.2.app (modq (H.nonce (r.name a))))) (fun _ _ => True) h.clean
    (fun _ _ _ _ _ => trivial) fun a ha s g => ends_ask (o := .tops _) (st' := s) (if_pos ?_) ⟨?_, .refl g.clean, trivial⟩)
    fun w s ⟨hw, g, _⟩ => ?_
  · rw [g.settled]; exact set _ (name_mem ha)
  · rw [g.values]; rfl
  obtain rfl : w = E.top0 r H := hw
  have p0 := g.party
  refine ends_bind (ends_replies hon (h.grows g) (by rw [e0]; rfl) (allowed_of_ne e0 nofun)) fun o s ⟨h, _, _, p1⟩ => ?_
  rw [List.nil_append] at h ⊢
  have e1 : E.stepAt r [.tops (E.top0 r H)] = .shift false := by simp only [Scene.stepAt, Request.step]
  rw [rounds, challenges_fixed, pure_bind, step_fold e1]
  refine ends_bind (ends_forAttempts r _ _ (E.shiftV r H false) (fun a s => s.errors (r.name a) false = some 0 ∧
      (r, [Reply.tops (E.top0 r H)], a, Val.shifts (E.s0 r H a)) ∈ s.seen) h.clean
    (fun _ _ _ g x => ⟨g.errors _ _ x.1, g.seen x.2⟩) fun a ha s g =>
      ends_ask (look_shift (x := 0) (φ := 0) (h.reads hon own g ha) g.clean (.inl ⟨rfl, rfl⟩))
        ⟨by rw [val h g]; rfl, grows_errors g.clean _ _ _, by simp, ?_⟩) fun w s ⟨hw, g, r1⟩ => ?_
  · rw [val h g, Scene.s0, if_pos ha]; exact List.mem_cons_self
  obtain rfl : w = E.s0 r H := hw
  have p1' := g.party
  refine ends_bind (ends_replies hon (h.grows g) (by rw [e1]; rfl) (allowed_of_ne e1 nofun)) fun o s' ⟨h, e, i, p2⟩ => ?_
  replace r1 a ha : s'.errors (r.name a) false = some 0 ∧ _ ∈ s'.seen := ⟨e ▸ (r1 a ha).1, i (r1 a ha).2⟩
  rw [List.singleton_append] at h ⊢
  have e2 : E.stepAt r [.tops (E.top0 r H), .shifts (E.s0 r H)] = .mark false := by simp only [Scene.stepAt, Request.step]
  rw [rounds, challenges_fixed, pure_bind, step_fold e2]
  refine ends_bind (ends_forAttempts r _ _ (fun a => E.markV r H false a (E.s0 r H a)) (fun a s =>
      (r, [Reply.tops (E.top0 r H), Reply.shifts (E.s0 r H)], a, Val.marks (E.φ0 r H a)) ∈ s.seen) h.clean
    (fun _ _ _ g x => g.seen x) fun a ha s g =>
      ends_ask (look_mark (x := 0) (φ := 0) (h.reads hon own g ha) (g.errors _ _ (r1 a ha).1) (.inl ⟨rfl, rfl⟩))
        ⟨by rw [val h g], grows_seen g.clean _, ?_⟩) fun w s ⟨hw, g, r2⟩ => ?_
  · rw [val h g, Scene.φ0, if_pos ha]; exact List.mem_cons_self
  obtain rfl : w = E.φ0 r H := hw
  have p2' := g.party
  replace r1 a ha : s.errors (r.name a) false = some 0 ∧ _ ∈ s.seen ∧ _ ∈ s.seen :=
    ⟨g.errors _ _ (r1 a ha).1, g.seen (r1 a ha).2, r2 a ha⟩
  refine ends_bind (ends_replies hon (h.grows g) (by rw [e2]; rfl) (allowed_of_ne e2 nofun)) fun o s' ⟨h, e, i, p3⟩ => ?_
  replace r1 a ha : s'.errors (r.name a) false = some 0 ∧ _ ∈ s'.seen ∧ _ ∈ s'.seen :=
    ⟨e ▸ (r1 a ha).1, i (r1 a ha).2.1, i (r1 a ha).2.2⟩
  change At r n st (E.three r H) o s' at h
  change E.Ends (rounds _ _ _ _ _ _ _ _ (E.three r H) o) _ _
  by_cases c : r.unmarked [E.φ0 r H] = []
  · have e3 : E.stepAt r (E.three r H) = .stop := if_pos c
    have c' : r.unmarked [E.φ0 r H, E.φ1 r H] = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha =>
      List.eq_nil_iff_forall_not_mem.1 c a (mem_unmarked.2 ⟨(mem_unmarked.1 ha).1, by simpa using (mem_unmarked.1 ha).2 _ (by simp)⟩)
    refine ends_stop h e3 ⟨⟨by rw [c']; rfl, ⟨o, h⟩, by rw [c', e3]; rfl⟩, ⟨fun _ => c, fun _ => rfl⟩, fun _ j hj => ?_, fun _ =>
      ⟨[.tops (E.top0 r H), .shifts (E.s0 r H)], _, rfl, (if_pos rfl).mpr ⟨0, pos, ⟨fun d => ?_, nofun⟩, fun i hi _ => ?_⟩⟩⟩
    · rw [p3 j hj, p2', p2 j hj, p1', p1 j hj, p0]
      unfold Scene.three at e3 ⊢
      simp only [took, List.nil_append, List.cons_append, e1, e2, e3]
      simp [Local.act, Local.closeRun, Local.close]
    · exact List.eq_nil_iff_forall_not_mem.1 c 0 (mem_unmarked.2 ⟨pos, by simpa using d⟩)
    · replace hi : i < 3 := hi
      interval_cases i
      exacts [if_pos pos, ⟨(r1 0 pos).1, (r1 0 pos).2.1⟩, (r1 0 pos).2.2]
  have e3 : E.stepAt r (E.three r H) = .shift true := if_neg c
  rw [rounds, challenges_fixed, pure_bind, step_fold e3]
  refine ends_bind (ends_forAttempts r _ _ (fun a => if E.φ0 r H a = 0 then E.shiftV r H true a else 0)
    (fun a s => E.φ0 r H a = 0 → s.errors (r.name a) true = some 0 ∧ (r, E.three r H, a, Val.shifts (E.s1 r H a)) ∈ s.seen)
    h.clean
    (fun _ _ _ g x c => ⟨g.errors _ _ (x c).1, g.seen (x c).2⟩) fun a ha s g => ?_) fun w s ⟨hw, g, r3⟩ => ?_
  · by_cases d : E.φ0 r H a = 0
    · refine ends_ask (look_shift (h.reads hon own g ha) g.clean (.inr ⟨rfl, rfl, d, _, g.seen (r1 a ha).2.2⟩))
        ⟨by rw [val h g, if_pos d]; rfl, grows_errors g.clean _ _ _, fun _ => ⟨by simp, ?_⟩⟩
      rw [val h g, Scene.s1, if_pos ha, if_pos d]; exact List.mem_cons_self
    · exact ends_ask (look_refused (x' := 0) (h.reads hon own g ha) d (.inl rfl)) ⟨by rw [if_neg d], .refl g.clean, fun c => absurd c d⟩
  obtain rfl : w = E.s1 r H := hw
  replace r1 a ha : s.errors (r.name a) false = some 0 ∧ _ ∈ s.seen ∧ _ ∈ s.seen :=
    ⟨g.errors _ _ (r1 a ha).1, g.seen (r1 a ha).2.1, g.seen (r1 a ha).2.2⟩
  refine ends_bind (ends_replies hon (h.grows g) (by rw [e3]; rfl) (allowed_of_ne e3 nofun)) fun o s' ⟨h, e, i, _⟩ => ?_
  replace r1 a ha : s'.errors (r.name a) false = some 0 ∧ _ ∈ s'.seen ∧ _ ∈ s'.seen :=
    ⟨e ▸ (r1 a ha).1, i (r1 a ha).2.1, i (r1 a ha).2.2⟩
  replace r3 a ha d : s'.errors (r.name a) true = some 0 ∧ _ ∈ s'.seen := ⟨e ▸ (r3 a ha d).1, i (r3 a ha d).2⟩
  have e4 : E.stepAt r (E.three r H ++ [.shifts (E.s1 r H)]) = .mark true := if_neg c
  rw [rounds, challenges_fixed, pure_bind, step_fold e4]
  refine ends_bind (ends_forAttempts r _ _ (fun a => if E.φ0 r H a = 0 then E.markV r H true a (E.s1 r H a) else 0)
    (fun a s => E.φ0 r H a = 0 → (r, E.three r H ++ [Reply.shifts (E.s1 r H)], a, Val.marks (E.φ1 r H a)) ∈ s.seen) h.clean
    (fun _ _ _ g x c => g.seen (x c)) fun a ha s g => ?_) fun w s ⟨hw, g, r4⟩ => ?_
  · by_cases d : E.φ0 r H a = 0
    · refine ends_ask (look_mark (h.reads hon own g ha) (g.errors _ _ (r3 a ha d).1) (.inr ⟨rfl, rfl, d⟩))
        ⟨by rw [val h g, if_pos d], grows_seen g.clean _, fun _ => ?_⟩
      rw [val h g, Scene.φ1, if_pos ha, if_pos d]; exact List.mem_cons_self
    · exact ends_ask (look_refused (h.reads hon own g ha) d (.inr rfl)) ⟨by rw [if_neg d], .refl g.clean, fun c => absurd c d⟩
  obtain rfl : w = E.φ1 r H := hw
  refine ends_bind (ends_replies hon (h.grows g) (by rw [e4]; rfl) (allowed_of_ne e4 nofun)) fun o s' ⟨h, e, i, _⟩ => ?_
  have rows a (ha : a < r.attempts.length) (d : E.φ0 r H a = 0) :
      Rows r H (E.top0 r H) (E.s0 r H) (E.s1 r H) (E.φ0 r H) (E.φ1 r H) a s' :=
    ⟨if_pos ha, ⟨e ▸ g.errors _ _ (r1 a ha).1, i (g.seen (r1 a ha).2.1), i (g.seen (r1 a ha).2.2)⟩,
      ⟨e ▸ g.errors _ _ (r3 a ha d).1, i (g.seen (r3 a ha d).2), i (r4 a ha d)⟩⟩
  refine ends_mono (ends_tail hon (b := E.five r H) rfl (r.unmarked [E.φ0 r H, E.φ1 r H]) _ (E.five r H) _ o s' List.prefix_rfl
    (fun u => rfl) h (fun a ha => (mem_unmarked.1 ha).1)
    (fun a ha => rows a (mem_unmarked.1 ha).1 ((mem_unmarked.1 ha).2 _ List.mem_cons_self)) ?_) fun p s ⟨d, b, l⟩ => ?_
  · have := List.length_filter_le (fun a => decide (∀ x ∈ [E.φ0 r H, E.φ1 r H], x a = 0)) (List.range r.attempts.length)
    rw [List.length_range] at this
    exact Nat.mul_le_mul_left 9 this
  have : 5 ≤ p.2.length := b.length_le
  refine ⟨d, ⟨fun x => by omega, fun x => absurd x c⟩, fun x => by omega, fun gates => l.elim ?_ id⟩
  rintro ⟨rfl, rfl, stop⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ c
  obtain ⟨ha, d⟩ := mem_unmarked.1 ha
  replace d := d _ List.mem_cons_self
  refine ⟨E.three r H ++ [.shifts (E.s1 r H)], _, rfl, (if_pos rfl).mpr ⟨a, ha, ?_, fun i hi _ => (rows a ha d).row List.prefix_rfl i hi⟩⟩
  unfold Request.Refuses
  rw [step_before, e4]
  refine ⟨fun d' => ?_, fun _ x => by cases x; exact d⟩
  have mem : a ∈ r.unmarked [E.φ0 r H, E.φ1 r H] := mem_unmarked.2 ⟨ha, by simp [d, d']⟩
  change r.tail _ _ (r.unmarked [E.φ0 r H, E.φ1 r H]) _ [] = .stop at stop
  rcases eu : r.unmarked [E.φ0 r H, E.φ1 r H] with _ | ⟨a', more⟩
  · rw [eu] at mem; cases mem
  · exact tail_goes (gates a' (mem_unmarked.1 (eu ▸ List.mem_cons_self)).1) (eu ▸ stop)
end ExactSeeds.Robust.Proof.Runs
