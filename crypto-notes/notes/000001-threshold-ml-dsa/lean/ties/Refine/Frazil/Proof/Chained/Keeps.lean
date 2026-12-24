import Refine.Frazil.Proof.Chained.Lists
import Refine.Frazil.Proof.Chained.Points
import Refine.Frazil.Proof.Chained.Publics
import Refine.Frazil.Proof.Chained.Tabled
/-! # A run keeps what it holds -/
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open seed_engine.run (Run)
section
variable [X : seed_engine.Ext] {a x : Run} {w : ℕ} {D : Option store.Data}
theorem If.and {α : Type} {m : Result α} {P Q : α → Prop} (h : If m P) (h' : If m Q) : If m fun r => P r ∧ Q r :=
  If.intro fun _ e => ⟨h.out e, h'.out e⟩
theorem mem_next {s} {l : alloc.vec.Vec Usize} {p : Usize} (hl : a.plan.rounds.val[a.done.val]? = some l) (hp : p ∈ l.val)
    (hs : a.plan.steps.val[p.val]? = some s) : s ∈ next a := by
  rw [next, hl]; exact List.mem_filterMap.2 ⟨p, hp, hs⟩
/-- The places of a round keep entry w of the part f of the store, if each one does. -/
theorem places_at (f : store.Store → alloc.vec.Vec store.Data) (h : At w D (f a.store))
    (one : ∀ x p b t c, Stays a x → At w D (f x.store) → (∀ s ∈ a.plan.steps.val[p.val]?, s ∈ next a) →
      If (Run.take_place x p b t c) fun r => At w D (f r.2.1.store))
    (part : ∀ x p b t c, Stays a x → At w D (f x.store) → (∀ s ∈ a.plan.steps.val[p.val]?, s ∈ next a) →
      If (run.parts.Run.take_part x p b t c) fun r => At w D (f r.2.1.store)) (b c) :
    If (Run.take_places a b c) fun r => At w D (f r.2.1.store) := by
  unfold Run.take_places
  refine If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => ?_
  unfold Run.take_places_loop1
  refine If.loop _ (fun s => Stays a s.2.1 ∧ At w D (f s.2.1.store)) _ (fun ⟨_, x, _, _, _⟩ h => ?_) _ ⟨.refl a, h⟩
  unfold Run.take_places_loop1.body
  dsimp only at h ⊢
  refine If.skip fun ⟨o, _⟩ => ?_
  cases o
  · exact If.skip fun _ => If.skip fun _ => If.skip fun _ => If.done h.2
  refine If.next (idx ..) fun l hl => If.next (idx ..) fun p hp => If.skip fun _ => ?_
  have m : ∀ s ∈ a.plan.steps.val[p.val]?, s ∈ next a := fun s hs => mem_next (h.1.1 ▸ h.1.2.2.2.2.1 ▸ hl) (List.mem_of_getElem? hp) hs
  split
  · refine If.next ((take_place_stays h.1 ..).and (one x p _ _ _ h.1 h.2 m)) fun ⟨_, _, _, _⟩ t => If.skip fun _ => ?_
    split
    · exact If.done t
    · exact If.skip fun _ => If.done t.2
  · refine If.skip fun ⟨_, _⟩ => If.skip fun ⟨_, _⟩ =>
      If.next ((take_part_stays h.1 ..).and (part x p _ _ _ h.1 h.2 m)) fun ⟨_, _, _, _⟩ t => If.skip fun _ => ?_
    split
    · exact If.done t
    · exact If.skip fun _ => If.done t.2
theorem taken_at (f : store.Store → alloc.vec.Vec store.Data) (h : At w D (f a.store)) (b)
    (pl : ∀ b c, If (Run.take_places a b c) fun r => At w D (f r.2.1.store))
    (ju : ∀ x i b, If (run.after.Run.judged x i b) fun r => f r.2.store = f x.store)
    (fo : ∀ x i c, If (run.after.Run.fold_active x i c) fun r => f r.2.1.store = f x.store) : If (Run.taken a b) fun r => At w D (f r.2.store) := by
  unfold Run.taken
  refine If.skip fun _ => If.skip fun _ => ?_
  split
  · exact If.done h
  refine If.skip fun _ => If.skip fun _ => ?_
  split
  swap
  · exact If.skip fun _ => If.done h
  refine If.skip fun _ => If.next (pl ..) fun ⟨_, y, _⟩ hy => If.skip fun _ => ?_
  split
  swap
  · exact If.skip fun _ => If.done hy
  refine If.skip fun ⟨g, _⟩ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun ⟨_, _⟩ =>
    If.next (ju ..) fun ⟨_, z⟩ hz => If.skip fun _ => ?_
  have hz : At w D (f z.store) := hz ▸ hy
  split
  swap
  · exact If.skip fun _ => If.done hz
  refine If.next (fo ..) fun ⟨_, u, _⟩ hu => If.skip fun ⟨_, _, _, _⟩ => ?_
  have hu : At w D (f u.store) := hu ▸ hz
  dsimp only [Std.uncurry]
  split <;> exact If.done hu
theorem take_publics (f : x.firm = none) (k b) (ne : w ∉ nats ((next x).flatMap fun s => s.public.toList ++ s.voids.toList)) (h : At w D x.store.publics) :
    If (Run.take x k b) fun r => At w D r.2.store.publics := by
  unfold Run.take
  refine If.plain f ?_
  refine If.skip fun _ => If.next (P := fun y => At w D y.1.store.publics) ?_ fun ⟨y, o⟩ t => (run_Run_ends_pub rfl o).mono fun _ e => e ▸ t
  split
  swap
  · exact If.done h
  split
  · exact If.next (run_Run_joined_pub rfl ..) fun ⟨_, _⟩ e => If.done (e ▸ h)
  · exact If.done h
  · exact If.done h
  · refine If.next (taken_at (·.publics) h b (places_at _ h (fun y p b t c s u m => take_place_publics u (fun z hz => ?_) ..)
      (fun y p b t c _ u _ => (take_part_shape y p b t c).mono fun _ ⟨_, e⟩ => by rw [e]; exact u))
      (fun _ _ _ => run_after_Run_judged_pub rfl ..) fun _ _ _ => run_after_Run_fold_active_pub rfl ..) fun ⟨_, _⟩ t => If.done t
    have := m z (s.1 ▸ hz)
    constructor <;> exact fun i e c => ne (List.mem_map.2 ⟨i, List.mem_flatMap.2 ⟨z, this, by simp [e]⟩, c⟩)
  all_goals exact If.done h
theorem take_points (f : x.firm = none) (k b) (s : x.stage = .Sent)
    (ne : w ∉ nats ((next x).flatMap fun s => s.mask.toList ++ s.out.toList ++ s.also.val.flatMap fun x => [x.1, x.2])) (h : At w D x.store.points) :
    If (Run.take x k b) fun r => r.1 = .Ok () → At w D r.2.store.points := by
  unfold Run.take
  refine If.plain f ?_
  refine If.skip fun _ => If.next (P := fun y => At w D y.1.store.points) ?_ fun ⟨y, o⟩ t => ends_if _ (fun _ _ _ => t) fun _ _ e _ _ c => by cases e.symm.trans c
  split
  swap
  · exact If.done h
  rw [s]
  have no (z) (hz : z ∈ next x) (i : Usize) (m : i ∈ z.mask.toList ++ z.out.toList ++ z.also.val.flatMap fun x => [x.1, x.2]) : i.val ≠ w :=
    fun c => ne (List.mem_map.2 ⟨i, List.mem_flatMap.2 ⟨z, hz, m⟩, c⟩)
  refine If.next (taken_at (·.points) h b (places_at _ h (fun y p b t c s u m => take_place_points u (fun z hz => ?_) ..)
    (fun y p b t c s u m => take_part_points u (fun z hz => ?_) ..))
    (fun _ _ _ => run_after_Run_judged_pts rfl ..) fun _ _ _ => run_after_Run_fold_active_pts rfl ..) fun ⟨_, _⟩ t => If.done t
  · have no := no z (m z (s.1 ▸ hz))
    exact ⟨fun i e => no i (by simp [e]), fun i e => no i (by simp [e]), fun y hy =>
      ⟨no _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, by simp⟩)), no _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, by simp⟩))⟩⟩
  · have no := no z (m z (s.1 ▸ hz))
    exact ⟨fun i e => no i (by simp [e]), fun i e => no i (by simp [e])⟩
theorem finish_points (f : x.firm = none) (b) (lt : w < x.plan.own_wires.val) (h : At w D x.store.points) :
    If (Run.finish x b) fun r => (∃ g, r.1 = .Ok g) → At w D r.2.store.points := by
  unfold Run.finish
  refine If.plain f ?_
  exact If.skip fun _ => If.next (finish_loop_at h _ lt) fun _ t => If.skip fun _ => ends_if _ (fun _ _ _ => t) fun _ _ e _ _ ⟨_, c⟩ => by cases e.symm.trans c
/-- form leaves a part of the list, and changes the wires of the list alone. -/
theorem left_each {p : Usize → Prop} {all left : alloc.vec.Vec Usize} (h : ∀ i ∈ all.val, p i) (h' : ∀ i ∈ left.val, p i) (it P i s y) :
    If (Run.form_loop it P i s y all left) fun r => ∀ i ∈ r.2.val, p i := by
  unfold Run.form_loop
  refine If.loop _ (fun s => ∀ i ∈ s.2.2.val, p i) _ (fun ⟨_, _, l⟩ h' => ?_) _ h'
  unfold Run.form_loop.body
  dsimp only at h' ⊢
  refine If.skip fun ⟨o, _⟩ => ?_
  cases o
  · exact If.done h'
  refine If.skip fun _ => If.skip fun ⟨_, _⟩ => ?_
  dsimp only [Std.uncurry]
  split
  · exact If.done h'
  refine If.next (idx ..) fun j hj => If.bind fun u e => If.done fun z hz => ?_
  rw [pushed e] at hz
  exact (List.mem_append.1 hz).elim (h' z) fun q => List.eq_of_mem_singleton q ▸ h j (List.mem_of_getElem? hj)
theorem form_if {p : Usize → Prop} (h : Each p x.waiting) :
    If (Run.form x) fun r => Each p r.2.waiting ∧ ((∀ i, p i → i.val ≠ w) → At w D x.store.points → At w D r.2.store.points) := by
  unfold Run.form
  refine If.skip fun _ => ?_
  split
  · exact If.done ⟨h, fun _ => id⟩
  refine If.next (idx_mut ..) ?_
  rintro ⟨l, back⟩ ⟨e, hb⟩
  refine If.next (P := fun y => y = (l, alloc.vec.Vec.new Usize)) (If.intro fun _ e => by
    simpa [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default] using e.symm) ?_
  rintro _ rfl
  have hl := h l (List.mem_of_getElem? e)
  refine If.next ((left_each hl (by simp) ..).and (Q := fun r => (∀ i, p i → i.val ≠ w) → At w D x.store.points → At w D r.1.points)
    (If.intro fun _ q ne t => (form_loop_at t (fun i m => ne i (hl i m)) ..).out q)) fun ⟨_, left⟩ t => If.next (idx_mut ..) fun ⟨_, _⟩ ⟨_, hb'⟩ =>
      If.done ⟨fun u hu => ?_, t.2⟩
  erw [hb', hb] at hu
  rcases List.mem_or_eq_of_mem_set hu with hu | rfl
  · rcases List.mem_or_eq_of_mem_set hu with hu | rfl
    exacts [h u hu, by simp]
  · exact t.1
/-- What a step of a message keeps: the plan and the round, the property p of the waiting wires, and the entry w if c holds. -/
def Held (a : Run) (p : Usize → Prop) (c : Prop) (w : ℕ) (D : Option store.Data) (x : Run) : Prop :=
  Stays a x ∧ Each p x.waiting ∧ (c → At w D x.store.points)
variable {p : Usize → Prop} {c : Prop}
theorem Held.next (h : Held a p c w D x) {y : Run} (s : Stays a y) (e : y.waiting = x.waiting) (f : y.store.points = x.store.points) :
    Held a p c w D y := ⟨s, e ▸ h.2.1, f ▸ h.2.2⟩
theorem prepare_held (h : Held a p c w D x) (hc : c → a.plan.link = none ∧ ∀ i, p i → i.val ≠ w) :
    If (Run.prepare x) fun r => Held a p c w D r.2 := by
  unfold Run.prepare
  refine If.next ((form_stays h.1).and (form_if (w := w) (D := D) h.2.1)) fun ⟨_, y⟩ ⟨s, e, f⟩ => If.skip fun _ => ?_
  have h1 : Held a p c w D y := ⟨s, e, fun q => f (hc q).2 (h.2.2 q)⟩
  split
  swap
  · exact If.skip fun _ => If.done h1
  refine If.skip fun _ => If.skip fun _ => ?_
  split
  swap
  · exact If.done h1
  refine If.next (((step_link_stays s).and (run_Run_step_link_wai rfl)).and (Q := fun r => c → r.2 = y) ?_) fun ⟨_, z⟩ ⟨⟨s2, e2⟩, f2⟩ => If.skip fun _ => ?_
  · refine If.intro fun _ q t => ?_
    have : If (Run.step_link y) fun r => r.2 = y := by
      unfold Run.step_link
      rw [show y.plan.link = none from s.1 ▸ (hc t).1]
      refine If.skip fun _ => ?_
      split <;> exact If.done rfl
    exact this.out q
  have h2 : Held a p c w D z := ⟨s2, e2 ▸ e, fun q => (show z = y from f2 q) ▸ h1.2.2 q⟩
  split
  swap
  · exact If.skip fun _ => If.done h2
  refine If.skip fun _ => ?_
  split
  swap
  · exact If.done h2
  refine If.next (((batch_stays s2).and (run_Run_batch_wai rfl)).and (run_Run_batch_pts rfl)) fun _ ⟨⟨s3, e3⟩, f3⟩ =>
    If.next (((prepare_loop_stays s3 _).and (run_Run_prepare_loop_wai rfl _)).and (run_Run_prepare_loop_pts rfl _)) fun _ ⟨⟨s4, e4⟩, f4⟩ =>
    If.next (((active_stays s4).and (run_after_Run_prepare_active_wai rfl)).and (run_after_Run_prepare_active_pts rfl)) fun _ ⟨⟨s5, e5⟩, f5⟩ =>
    If.next (((prepare_firm_stays s5).and (prepare_firm_wai rfl)).and (prepare_firm_pts rfl)) fun _ ⟨⟨s6, e6⟩, f6⟩ =>
    If.done ((((h2.next s3 e3 f3).next s4 e4 f4).next s5 e5 f5).next s6 e6 f6)
theorem no_verdict {G : program.Plan} (h : G.checks.val = []) (r) : If (program.runs.Plan.verdict_in G r) (· = none) := by
  unfold program.runs.Plan.verdict_in program.runs.Plan.verdict_in_loop
  refine If.loop _ (fun s => s.2 = none) _ (fun ⟨_, _⟩ t => ?_) _ rfl
  unfold program.runs.Plan.verdict_in_loop.body
  dsimp only at t ⊢
  refine If.skip fun ⟨o, _⟩ => ?_
  cases o
  · exact If.done t
  · exact If.next (idx ..) fun _ e => by simp [h] at e
theorem next_at (s : Stays a x) (h : At w D x.store.points) (n : a.plan.checks.val = []) (d : a.done.val ≠ rounds a) (k) :
    If (Run.next x k) fun r => At w D r.2.store.points := by
  unfold Run.next
  refine If.bind fun i hi => ?_
  split
  · rename_i q
    obtain rfl := ok_eq hi
    exact absurd (by rw [rounds, ← s.1, ← s.2.2.2.2.1, q]; simp) d
  refine If.next (P := fun r => At w D r.2.store.points) ?_ fun ⟨_, _⟩ t => If.skip fun _ => ?_
  · unfold run.after.Run.round
    refine If.next ((places_stays s _).and (run_Run_places_pts rfl _)) fun ⟨_, y⟩ ⟨u, f⟩ => If.skip fun _ => ?_
    have t : At w D y.store.points := f ▸ h
    split
    · refine If.skip fun _ => If.next (no_verdict (u.1 ▸ n) _) ?_
      rintro _ rfl
      exact If.first (If.next (seal_pts rfl ..) fun ⟨_, _⟩ e => If.done (e ▸ t))
    · exact If.skip fun _ => If.done t
  · split
    · exact If.done t
    · exact If.skip fun _ => If.done t
theorem send_held (f₀ : x.firm = none) (h : Each p x.waiting) (k) (hc : c → At w D x.store.points ∧ x.plan.link = none ∧ (∀ i, p i → i.val ≠ w) ∧ x.plan.checks.val = [] ∧
    x.done.val ≠ rounds x ∧ Each (·.val ≠ w) x.dropped) :
    If (Run.send x k) fun r => Each p r.2.waiting ∧ ((∃ u, r.1 = .Ok u) → c → At w D r.2.store.points) := by
  have h0 : Held x p c w D x := ⟨.refl x, h, fun q => (hc q).1⟩
  unfold Run.send
  refine If.plain f₀ ?_
  refine If.next (P := fun r => Each p r.2.waiting ∧ (c → At w D r.2.store.points)) ?_ fun ⟨o, y⟩ t =>
    ((run_Run_ends_wai rfl o).and (ends_if (Q := fun r => (∃ u, r.1 = .Ok u) → c → At w D r.2.store.points) o (fun _ _ _ => t.2)
      fun _ _ e _ _ ⟨_, q⟩ => by cases e.symm.trans q)).mono fun _ u => ⟨u.1 ▸ t.1, u.2⟩
  unfold Run.message
  refine If.next (If.and (P := fun r => Held x p c w D r.2) ?_ (run_Run_prepared_drp rfl _)) fun ⟨_, y⟩ ⟨t, d1⟩ => If.skip fun _ => ?_
  · unfold Run.prepared
    have := prepare_held h0 fun q => ⟨(hc q).2.1, (hc q).2.2.1⟩
    repeat' first | exact If.done h0 | exact this | refine If.skip fun _ => ?_ | split
  split
  swap
  · exact If.skip fun _ => If.done t.2
  refine If.next (((run_Run_next_wai rfl k).and (run_Run_next_drp rfl k)).and (Q := fun r => c → At w D r.2.store.points) (If.intro fun _ e q =>
    (next_at t.1 (t.2.2 q) (hc q).2.2.2.1 (hc q).2.2.2.2.1 k).out e)) fun ⟨_, z⟩ ⟨⟨e, d2⟩, f⟩ => If.skip fun _ => ?_
  have e : Each p z.waiting := e ▸ t.2.1
  split
  swap
  · exact If.skip fun _ => If.done ⟨e, f⟩
  exact If.skip fun _ => If.next (P := fun s => c → At w D s.points) (If.intro fun _ g q =>
    (message_loop_at (f q) ((d2.trans d1) ▸ (hc q).2.2.2.2.2) ..).out g) fun _ u => If.skip fun _ => If.done ⟨e, u⟩
end
theorem keeps_holds [X : frazil.Ext] : Keeps := fun k b => by
  refine ⟨fun s q G r out e => (start_tabled k s q b G).out e r out rfl, fun r f => ⟨fun a r' e => ⟨fun t => ?_, fun i hi => ((take_publics f k b hi ⟨rfl⟩).out e).eq,
    fun s o i hi => ((take_points f k b s hi ⟨rfl⟩).out e o).eq⟩, fun a r' e => ⟨(run_Run_send_pub rfl f k).out e, fun t => ⟨?_, fun o l c d w x hx g n => ?_⟩⟩,
    fun a r' e => ⟨(run_Run_finish_pub rfl f b).out e, fun o w lt => ((finish_points f b lt ⟨rfl⟩).out e o).eq⟩⟩⟩
  · have p : r'.plan = r.plan := ((take_if f k b).out e).1.1
    have u : r'.waiting = r.waiting := (run_Run_take_wai rfl f k b).out e
    have v : r'.dropped = r.dropped := (run_Run_take_drp rfl f k b).out e
    unfold Tabled; rw [p, u, v]; exact t
  · have p : r'.plan = r.plan := ((send_if f k).out e).1.1
    have v : r'.dropped = r.dropped := (run_Run_send_drp rfl f k).out e
    unfold Tabled; rw [p, v]
    exact ⟨((send_held (p := Summed r.plan.nodes) (c := False) (w := 0) (D := none) f t.1 k nofun).out e).1, t.2⟩
  · refine (((send_held (p := Summed r.plan.nodes) (c := True) f t.1 k fun _ => ⟨⟨rfl⟩, l, fun i s q => ?_, c, d, fun u hu i hi q => ?_⟩).out e).2 o trivial).eq
    · exact g.elim (s x (q ▸ hx)).1 (s x (q ▸ hx)).2
    · obtain ⟨y, z⟩ := t.2 u hu i hi x (q ▸ hx)
      exact n.elim (· y) (by simp [z])

end Refine.Frazil.Chained
