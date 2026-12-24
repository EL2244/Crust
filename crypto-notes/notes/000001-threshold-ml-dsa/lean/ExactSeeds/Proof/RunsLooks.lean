import ExactSeeds.Proof.RunsTail
/-! # The five rounds up to the last Mark -/
noncomputable section
namespace ExactSeeds.Proof.Runs
open Classical Finset Function Common Protocol Completes
open LowerBounds.Exact (law fixedHash)

namespace Scene
variable (E : Scene) (r : RunReq E.Γ.N) (h : Held E.ρ)
/-- The true values of Top, Shift and Mark, listed by position. -/
def top0 (a : ℕ) : Tops := if a < r.attempts.length then tops (E.a.2.app (modq (h.nonce (E.name r a)))) else 0
def shiftV (side : Bool) (a : ℕ) : PerSlot Fp := onSlots E.Γ.σ side fun P j =>
  (h.slots (E.name r a) P j).shift P (shiftsOf E.s (E.chal r [.tops (E.top0 r h)] a).2 P) 0
def markV (side : Bool) (a : ℕ) (v : PerSlot Fp) : PerSlot (ZMod 2) := onSlots E.Γ.σ side fun P j =>
  (h.slots (E.name r a) P j).mark (v P j)
def s0 (a : ℕ) : PerSlot Fp := if a < r.attempts.length then E.shiftV r h false a else 0
def φ0 (a : ℕ) : PerSlot (ZMod 2) := if a < r.attempts.length then E.markV r h false a (E.s0 r h a) else 0
def s1 (a : ℕ) : PerSlot Fp := if a < r.attempts.length then (if E.φ0 r h a = 0 then E.shiftV r h true a else 0) else 0
def φ1 (a : ℕ) : PerSlot (ZMod 2) :=
  if a < r.attempts.length then (if E.φ0 r h a = 0 then E.markV r h true a (E.s1 r h a) else 0) else 0
/-- The views after three and after five true replies. -/
def three : List Reply := [.tops (E.top0 r h), .shifts (E.s0 r h), .marks (E.φ0 r h)]
def five : List Reply := [.tops (E.top0 r h), .shifts (E.s0 r h), .marks (E.φ0 r h), .shifts (E.s1 r h), .marks (E.φ1 r h)]
end Scene

variable {E : Scene} {r : RunReq E.Γ.N} {n a : ℕ} {st s s' : E.St} {o : Answer E.ρ} {v : List Reply}
theorem grows_seen (hc : Clean s) (e) : Grows s { s with seen := e :: s.seen } :=
  ⟨rfl, List.subset_cons_self _ _, hc, fun _ _ => id⟩
theorem grows_errors (hc : Clean s) (e) (x : Name) (side : Bool) :
    Grows s { s with seen := e :: s.seen, errors := update s.errors x (update (s.errors x) side (some 0)) } := by
  refine ⟨rfl, List.subset_cons_self _ _, fun y d => ?_, fun y d h => ?_⟩ <;>
    by_cases c : y = x <;> by_cases c' : d = side <;> simp_all [hc x d, hc y d, hc y side]
/-- A place of the attempt at position `a` may be read at the view `v`. -/
def Reads (r : RunReq E.Γ.N) (v : List Reply) (a : ℕ) (s : E.St) : Prop :=
  #r.O = E.Γ.T ∧ Sent E.Γ E.C s r v ∧ a < r.attempts.length ∧ ∃ y, s.owner y = r.attempts[a]?
theorem At.reads (hon : Online r) (h : At r n st v o s) (own : ∀ x ∈ r.attempts, ∃ y, st.owner y = some x) (g : Grows s s')
    (ha : a < r.attempts.length) : Reads r v a s' := by
  refine ⟨hon.card, (h.grows g).sent, ha, ?_⟩
  rw [g.owner, h.owner, List.getElem?_eq_getElem ha]
  exact own _ (List.getElem_mem ha)
theorem challenges_host (r : RunReq E.Γ.N) (v) : challenges E.Γ (fixedHash E.H) E.pk r v = pure (E.chal r v) :=
  challenges_fixed r v

theorem look_shift {w x φ} {side : Bool} (hr : Reads r v a s) (hc : Clean s) (hv : side = false ∧ v = [.tops w] ∨ side = true ∧
      v = [.tops w, .shifts x, .marks φ] ∧ φ a = 0 ∧ ∃ y, (r, [.tops w, .shifts x], a, .marks y) ∈ s.seen) :
    let y := onSlots E.Γ.σ side fun P j =>
      (s.values.slots (E.name r a) P j).shift P (shiftsOf E.s (E.chal r [.tops w] a).2 P) 0
    E.host (.inr (.look r v a 0)) s = pure (.value (.shifts y), { s with
      seen := (r, v, a, .shifts y) :: s.seen
      errors := update s.errors (E.name r a) (update (s.errors (E.name r a)) side (some 0)) }) := by
  have c := hc (r.attempts.getD a default) side
  simp only [Scene.host, Protocol.host, if_pos (show _ ∧ _ from hr), challenges_host, pure_bind]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, h1, h2⟩ := hv
  · simp only [c]; rfl
  · simp only [c]; exact if_pos ⟨h1, h2⟩
theorem look_mark {w x φ x'} {side : Bool} (hr : Reads r v a s) (he : s.errors (E.name r a) side = some 0)
    (hv : side = false ∧ v = [.tops w, .shifts x'] ∨ side = true ∧ v = [.tops w, .shifts x, .marks φ, .shifts x'] ∧ φ a = 0) :
    E.host (.inr (.look r v a 0)) s = pure (.value (.marks (E.markV r s.values side a (x' a))), { s with
      seen := (r, v, a, .marks (E.markV r s.values side a (x' a))) :: s.seen }) := by
  have c : s.errors (r.attempts.getD a default) side ≠ none := by erw [he]; simp
  simp only [Scene.host, Protocol.host, if_pos (show _ ∧ _ from hr), challenges_host, pure_bind]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, h1⟩ := hv
  · exact if_pos c
  · exact (if_pos h1).trans (if_pos c)
theorem look_refused {w x φ x'} (hr : Reads r v a s) (h : φ a ≠ 0)
    (hv : v = [.tops w, .shifts x, .marks φ] ∨ v = [.tops w, .shifts x, .marks φ, .shifts x']) :
    E.host (.inr (.look r v a 0)) s = pure (.refused, s) := by
  simp only [Scene.host, Protocol.host, if_pos (show _ ∧ _ from hr), challenges_host, pure_bind]
  obtain rfl | rfl := hv
  · exact if_neg fun c => h c.1
  · exact if_neg h

theorem mem_unmarked {N} {r : RunReq N} {l a} : a ∈ unmarked r l ↔ a < r.attempts.length ∧ ∀ x ∈ l, x a = 0 := by
  simp [unmarked]
theorem took_quiet {side} (e : E.stepAt r v = .shift false ∨ E.stepAt r v = .mark side ∧ side = false) (p : Local E.Γ.N) :
    took r n v p = { p with runs := p.runs.set n ⟨r, true, v, true⟩ } := by
  unfold took
  obtain e | ⟨e, rfl⟩ := e <;> rw [e] <;> rfl

/-- All rounds of a run whose attempts are settled and still own their kept parts. -/
theorem ends_rounds (hon : Online r) (h : At r n st [] .done st) (own : ∀ x ∈ r.attempts, ∃ y, st.owner y = some x)
    (set : ∀ x ∈ r.attempts, st.settled x ≠ none) :
    E.Ends (rounds E.H E.Γ E.ρ E.C E.pk r n (6 * r.attempts.length + 6) [] .done) st fun p s =>
      Done r n st (result r st.values (E.five r st.values) (unmarked r [E.φ0 r st.values, E.φ1 r st.values]) 0) p s ∧
      (p.2.length = 3 ↔ unmarked r [E.φ0 r st.values] = []) ∧ (p.2.length = 3 → ∀ j ∈ r.O \ E.C,
        s.party j = (st.party j).closeRun E.Γ n ⟨r, true, p.2, true⟩) := by
  set H := st.values with hH
  have val {v o s s'} (h : At r n st v o s) (g : Grows s s') : s'.values = H := g.values.trans h.values
  have e0 : E.stepAt r [] = .top := by simp only [Scene.stepAt, step]
  rw [rounds, challenges_fixed, pure_bind, step_fold e0]
  refine ends_bind (ends_forAttempts r _ _ (fun a => tops (E.a.2.app (modq (H.nonce (E.name r a))))) (fun _ _ => True) h.clean
    (fun _ _ _ _ _ => trivial) fun a ha s g => ends_ask (o := .tops _) (st' := s) (if_pos ?_) ⟨?_, .refl g.clean, trivial⟩)
    fun w s ⟨hw, g, _⟩ => ?_
  · rw [g.settled, List.getD_eq_getElem _ _ ha]; exact set _ (List.getElem_mem ha)
  · rw [g.values]; rfl
  obtain rfl : w = E.top0 r H := hw
  have p0 := g.party
  refine ends_bind (ends_replies hon (h.grows g) (by rw [e0]; rfl) (allowed_of_ne e0 nofun)) fun o s ⟨h, _, _, p1⟩ => ?_
  rw [List.nil_append] at h p1 ⊢
  have e1 : E.stepAt r [.tops (E.top0 r H)] = .shift false := by simp only [Scene.stepAt, step]
  rw [rounds, challenges_fixed, pure_bind, step_fold e1]
  refine ends_bind (ends_forAttempts r _ _ (E.shiftV r H false) (fun a s => s.errors (E.name r a) false = some 0 ∧
      (r, [Reply.tops (E.top0 r H)], a, Val.shifts (E.s0 r H a)) ∈ s.seen) h.clean
    (fun _ _ _ g x => ⟨g.errors _ _ x.1, g.seen x.2⟩) fun a ha s g =>
      ends_ask (look_shift (x := 0) (φ := 0) (h.reads hon own g ha) g.clean (.inl ⟨rfl, rfl⟩))
        ⟨by rw [val h g]; rfl, grows_errors g.clean _ _ _, by simp, ?_⟩) fun w s ⟨hw, g, r1⟩ => ?_
  · rw [val h g, Scene.s0, if_pos ha]; exact List.mem_cons_self
  obtain rfl : w = E.s0 r H := hw
  have p1' := g.party
  refine ends_bind (ends_replies hon (h.grows g) (by rw [e1]; rfl) (allowed_of_ne e1 nofun)) fun o s' ⟨h, e, i, p2⟩ => ?_
  replace r1 a ha : s'.errors (E.name r a) false = some 0 ∧ _ ∈ s'.seen := ⟨e ▸ (r1 a ha).1, i (r1 a ha).2⟩
  rw [List.singleton_append] at h p2 ⊢
  have e2 : E.stepAt r [.tops (E.top0 r H), .shifts (E.s0 r H)] = .mark false := by simp only [Scene.stepAt, step]
  rw [rounds, challenges_fixed, pure_bind, step_fold e2]
  refine ends_bind (ends_forAttempts r _ _ (fun a => E.markV r H false a (E.s0 r H a)) (fun a s =>
      (r, [Reply.tops (E.top0 r H), Reply.shifts (E.s0 r H)], a, Val.marks (E.φ0 r H a)) ∈ s.seen) h.clean
    (fun _ _ _ g x => g.seen x) fun a ha s g =>
      ends_ask (look_mark (x := 0) (φ := 0) (h.reads hon own g ha) (g.errors _ _ (r1 a ha).1) (.inl ⟨rfl, rfl⟩))
        ⟨by rw [val h g], grows_seen g.clean _, ?_⟩) fun w s ⟨hw, g, r2⟩ => ?_
  · rw [val h g, Scene.φ0, if_pos ha]; exact List.mem_cons_self
  obtain rfl : w = E.φ0 r H := hw
  have p2' := g.party
  replace r1 a ha : s.errors (E.name r a) false = some 0 ∧ _ ∈ s.seen ∧ _ ∈ s.seen :=
    ⟨g.errors _ _ (r1 a ha).1, g.seen (r1 a ha).2, r2 a ha⟩
  refine ends_bind (ends_replies hon (h.grows g) (by rw [e2]; rfl) (allowed_of_ne e2 nofun)) fun o s' ⟨h, e, i, p3⟩ => ?_
  replace r1 a ha : s'.errors (E.name r a) false = some 0 ∧ _ ∈ s'.seen ∧ _ ∈ s'.seen :=
    ⟨e ▸ (r1 a ha).1, i (r1 a ha).2.1, i (r1 a ha).2.2⟩
  change At r n st (E.three r H) o s' at h
  change E.Ends (rounds _ _ _ _ _ _ _ _ (E.three r H) o) _ _
  by_cases c : unmarked r [E.φ0 r H] = []
  · have e3 : E.stepAt r (E.three r H) = .stop := if_pos c
    have c' : unmarked r [E.φ0 r H, E.φ1 r H] = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha =>
      List.eq_nil_iff_forall_not_mem.1 c a (mem_unmarked.2 ⟨(mem_unmarked.1 ha).1, by simpa using (mem_unmarked.1 ha).2 _ (by simp)⟩)
    refine ends_stop h e3 ⟨⟨by rw [c']; rfl, ⟨o, h⟩, by rw [c', e3]; rfl⟩, ⟨fun _ => c, fun _ => rfl⟩, fun _ j hj => ?_⟩
    rw [p3 j hj, p2', p2 j hj, p1', p1 j hj, p0, took_quiet (.inr ⟨e2, rfl⟩), took_quiet (side := false) (.inl e1), took]
    erw [e3]
    simp [Local.act, Local.closeRun, Local.close, Scene.three]
  have e3 : E.stepAt r (E.three r H) = .shift true := if_neg c
  rw [rounds, challenges_fixed, pure_bind, step_fold e3]
  refine ends_bind (ends_forAttempts r _ _ (fun a => if E.φ0 r H a = 0 then E.shiftV r H true a else 0)
    (fun a s => E.φ0 r H a = 0 → s.errors (E.name r a) true = some 0 ∧ (r, E.three r H, a, Val.shifts (E.s1 r H a)) ∈ s.seen)
    h.clean
    (fun _ _ _ g x c => ⟨g.errors _ _ (x c).1, g.seen (x c).2⟩) fun a ha s g => ?_) fun w s ⟨hw, g, r3⟩ => ?_
  · by_cases d : E.φ0 r H a = 0
    · refine ends_ask (look_shift (h.reads hon own g ha) g.clean (.inr ⟨rfl, rfl, d, _, g.seen (r1 a ha).2.2⟩))
        ⟨by rw [val h g, if_pos d]; rfl, grows_errors g.clean _ _ _, fun _ => ⟨by simp, ?_⟩⟩
      rw [val h g, Scene.s1, if_pos ha, if_pos d]; exact List.mem_cons_self
    · exact ends_ask (look_refused (x' := 0) (h.reads hon own g ha) d (.inl rfl)) ⟨by rw [if_neg d], .refl g.clean, fun c => absurd c d⟩
  obtain rfl : w = E.s1 r H := hw
  replace r1 a ha : s.errors (E.name r a) false = some 0 ∧ _ ∈ s.seen ∧ _ ∈ s.seen :=
    ⟨g.errors _ _ (r1 a ha).1, g.seen (r1 a ha).2.1, g.seen (r1 a ha).2.2⟩
  refine ends_bind (ends_replies hon (h.grows g) (by rw [e3]; rfl) (allowed_of_ne e3 nofun)) fun o s' ⟨h, e, i, _⟩ => ?_
  replace r1 a ha : s'.errors (E.name r a) false = some 0 ∧ _ ∈ s'.seen ∧ _ ∈ s'.seen :=
    ⟨e ▸ (r1 a ha).1, i (r1 a ha).2.1, i (r1 a ha).2.2⟩
  replace r3 a ha d : s'.errors (E.name r a) true = some 0 ∧ _ ∈ s'.seen := ⟨e ▸ (r3 a ha d).1, i (r3 a ha d).2⟩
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
  refine ends_mono (ends_tail hon (b := E.five r H) rfl (unmarked r [E.φ0 r H, E.φ1 r H]) 0 (E.five r H) _ o s' List.prefix_rfl
    (fun u => rfl) h (fun a ha => ?_) ?_) fun p s ⟨d, b⟩ => ?_
  · obtain ⟨ha, d⟩ := mem_unmarked.1 ha
    have d := d _ List.mem_cons_self
    exact ⟨if_pos ha, ⟨e ▸ g.errors _ _ (r1 a ha).1, i (g.seen (r1 a ha).2.1), i (g.seen (r1 a ha).2.2)⟩,
      ⟨e ▸ g.errors _ _ (r3 a ha d).1, i (g.seen (r3 a ha d).2), i (r4 a ha d)⟩⟩
  · have := List.length_filter_le (fun a => decide (∀ x ∈ [E.φ0 r H, E.φ1 r H], x a = 0)) (List.range r.attempts.length)
    rw [List.length_range] at this
    exact Nat.mul_le_mul_left 6 this
  · have : 5 ≤ p.2.length := b.length_le
    exact ⟨d, ⟨fun x => by omega, fun x => absurd x c⟩, fun x => by omega⟩
end ExactSeeds.Proof.Runs
