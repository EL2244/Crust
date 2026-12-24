import Refine.Nunatak.Proof.Ends
/-! # Each step of a session keeps the notes sound -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

variable {p : Party} {n : Note} {M : Names} {st : MState} {z : Session} {pos t : ℕ} {u : Stage} {m : NonceNote}
  {r r' : Protocol.AttemptRec etaMac} {k k' : Protocol.NonceRec} {i : Signer}

theorem modify_used (h : n.attempts[t]!.used = true) : n.attempts = n.attempts.modify t ({ · with used := true }) := by
  refine List.ext_getElem? fun x => ?_
  rw [List.getElem?_modify]
  by_cases e : t = x
  · subst e
    cases o : n.attempts[t]? with
    | none => rfl
    | some a => simp only [List.getElem!_eq_getElem?_getD, o, Option.getD_some] at h; simp [← h]
  · simp only [if_neg e]; cases n.attempts[x]? <;> rfl
theorem count_use (ht : t < n.attempts.length) (h : n.attempts[t]!.used = false) :
    (n.attempts.modify t ({ · with used := true })).countP (·.used) = n.attempts.countP (·.used) + 1 := by
  have e : n.attempts[t].used = false := by simpa [ht] using h
  have x : n.attempts.modify t ({ · with used := true }) = n.attempts.set t { n.attempts[t] with used := true } := by
    refine List.ext_getElem (by simp) fun y a b => ?_
    simp only [List.getElem_modify, List.getElem_set]
    split
    · rename_i w; subst w; rfl
    · rfl
  rw [x, List.countP_set ht]
  simp [e]
theorem forall₂_modify {α : Type} {R : α → α → Prop} (refl : ∀ a, R a a) (l : List α) (x : ℕ) {f : α → α}
    (hf : ∀ a, R (f a) a) : List.Forall₂ R (l.modify x f) l := by
  refine List.forall₂_iff_get.2 ⟨by simp, fun y a b => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_modify]
  split
  exacts [hf _, refl _]
theorem filterMap_set {l : List Stage} (h : (l.filterMap (·.attempt)).Nodup) (hu : l[pos]? = some u) {u' : Stage}
    (e : u'.attempt = none ∨ u'.attempt = u.attempt) : ((l.set pos u').filterMap (·.attempt)).Nodup := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  rw [List.set_eq_take_append_cons_drop, if_pos lt]
  rw [← List.take_append_drop pos l, List.drop_eq_getElem_cons lt] at h
  rcases e with e | e
  · refine h.sublist ?_
    simp only [List.filterMap_append, List.filterMap_cons, e]
    refine (List.Sublist.refl _).append ?_
    split
    exacts [.refl _, .cons _ (.refl _)]
  · simpa only [List.filterMap_append, List.filterMap_cons, e] using h
theorem mem_set_other {l : List Stage} (h : (l.filterMap (·.attempt)).Nodup) (hu : l[pos]? = some u) (ht : u.attempt = some t)
    {u' w : Stage} (hw : w ∈ l.set pos u') : w = u' ∨ w ∈ l ∧ w.attempt ≠ some t := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  have h' := h
  rw [← List.take_append_drop pos l, List.drop_eq_getElem_cons lt] at h'
  simp only [List.filterMap_append, List.filterMap_cons, ht, List.nodup_append, List.nodup_cons, List.mem_filterMap,
    List.mem_cons] at h'
  rw [List.set_eq_take_append_cons_drop, if_pos lt, List.mem_append, List.mem_cons] at hw
  rcases hw with x | x | x
  · exact .inr ⟨List.mem_of_mem_take x, fun e => h'.2.2 t ⟨w, x, e⟩ t (.inl rfl) rfl⟩
  · exact .inl x
  · exact .inr ⟨List.mem_of_mem_drop x, fun e => h'.2.1.1 ⟨w, x, e⟩⟩
theorem mem_set_of_ne {l : List Stage} (hu : l[pos]? = some u) {u' w : Stage} (hw : w ∈ l) (e : w ≠ u) : w ∈ l.set pos u' := by
  obtain ⟨x, lx, rfl⟩ := List.getElem_of_mem hw
  have : pos ≠ x := by rintro rfl; simp [lx] at hu; exact e hu
  exact List.mem_of_getElem? (i := x) (by simp [this, lx])

/-- The step at position pos, for attempt t, gives way to u', which is done or in flight for t again. -/
theorem Sound.replace (h : Sound p n M st) (hz : n.session = some z) (hu : z.steps[pos]? = some u) (ht : u.attempt = some t)
    (P : Placed p n M st t m r k i) (more : Log) (eb : r'.batch = r.batch) (en : r'.nonce = r.nonce) (ek : k'.roles = k.roles)
    {n' : Note} {f : NonceNote → NonceNote} {u' : Stage} {z' : Session} (batches : n'.batches = n.batches)
    (attempts : n'.attempts = n.attempts)
    (nonces : n'.nonces = n.nonces.modify n.attempts[t]!.nonce f) (hf : (f m).id = m.id ∧ (f m).roles = m.roles)
    (marks : (f m).spent = false → k'.spent i = false ∧ ((f m).busy = false → k'.live i = none))
    (hz' : n'.session = some z') (same : z'.msg = z.msg ∧ z'.roles = z.roles ∧ z'.width = z.width)
    (steps : z'.steps = z.steps.set pos u')
    (new : u' = .done ∧ k'.live i = none ∨ u'.attempt = some t ∧ Flies p u' z.msg (M.attempt (n.id t)) r' k' ∧
      k'.live i = some (M.attempt (n.id t))) : Sound p n' M (st.put (M.attempt (n.id t)) r' k' more) := by
  obtain ⟨-, -, once, len, fl⟩ := h.session z hz
  have hm := List.mem_of_getElem? hu
  obtain ⟨l, used, roles, -⟩ := fl u hm t ht
  have lt := (List.getElem?_eq_some_iff.1 hu).1
  refine h.put l P more eb en ek batches (attempts.trans (modify_used used)) nonces hf marks
    hz hz' same (Option.some.inj (P.roles.1.symm.trans roles))
    ⟨steps ▸ filterMap_set once hu (new.elim (fun x => .inl (by rw [x.1]; rfl)) fun x => .inr (x.1.trans ht.symm)), by simpa [steps, attempts]⟩
    (fun w hw t' ht' => ?_) (fun w hw t' ht' e => ?_) (fun j e => ?_)
  · rcases mem_set_other once hu ht (steps ▸ hw) with rfl | ⟨x, y⟩
    · rcases new with ⟨rfl, -⟩ | ⟨a, b, -⟩
      · cases ht'
      · exact .inl ⟨Option.some.inj (ht'.symm.trans a), b⟩
    · exact .inr ⟨x, fun e => y (h.flight_inj hz x hm ht' ht e ▸ ht')⟩
  · exact steps ▸ mem_set_of_ne hu hw (by rintro rfl; exact e (by rw [Option.some.inj (ht'.symm.trans ht)]))
  · rcases new with ⟨-, x⟩ | ⟨a, -, x⟩
    · rw [x] at e; cases e
    · exact ⟨Option.some.inj (e.symm.trans x), u', steps ▸ List.mem_of_getElem? (i := pos) (by simp [lt]), a⟩
/-- After the step at position pos is taken and the nonce of its attempt dropped, the session may end. -/
theorem Sound.taken (h : Sound p n M st) (hz : n.session = some z) (hu : z.steps[pos]? = some u) {n' : Note}
    (batches : n'.batches = n.batches) (attempts : n'.attempts = n.attempts)
    (nonces : n'.nonces = (n.dropStage u).nonces) (steps : n'.steps = z.steps.set pos .done) : Ends p n' M st := by
  refine h.ends.weaken batches (attempts ▸ List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, rfl, id⟩)
    ?_ fun a m hm s ⟨w, hw, t, ht, e⟩ => ?_
  · rw [nonces]; unfold Note.dropStage
    cases u.attempt with
    | none => exact List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, id⟩
    | some t => exact forall₂_modify (fun _ => ⟨rfl, rfl, id⟩) _ _ fun _ => ⟨rfl, rfl, fun x => by cases x⟩
  · have hw' : w ∈ z.steps := by simpa [Note.steps, hz] using hw
    by_cases x : w = u
    · subst x
      simp only [nonces, Note.dropStage, Option.mem_def.1 ht, Option.elim, Note.drop, Note.mark, e, List.getElem?_modify,
        if_true, Option.mem_def, Option.map_eq_map, Option.map_eq_some_iff] at hm
      obtain ⟨_, -, rfl⟩ := hm; cases s
    · exact ⟨w, steps ▸ mem_set_of_ne hu hw' x, t, ht, attempts ▸ e⟩
/-- A new step for the unused attempt t, once the steps in flight on its nonce are gone. -/
theorem Sound.push (h : Sound p n M st) (hz : n.session = some z) (l : t < n.attempts.length)
    (unused : n.attempts[t]!.used = false) (roles : n.roles t = some z.roles) (P : Placed p n M st t m r k i) (more : Log)
    (eb : r'.batch = r.batch) (en : r'.nonce = r.nonce) (ek : k'.roles = k.roles) {n' : Note} {z' : Session} {u' : Stage}
    {rest : List Stage} (batches : n'.batches = n.batches) (attempts : n'.attempts = (n.use t).attempts)
    (nonces : n'.nonces = (n.use t).nonces) (free : k'.spent i = false)
    (hz' : n'.session = some z') (same : z'.msg = z.msg ∧ z'.roles = z.roles ∧ z'.width = z.width)
    (steps : z'.steps = rest ++ [u']) (len : rest.length = z.steps.length)
    (sub : (rest.filterMap (·.attempt)).Sublist (z.steps.filterMap (·.attempt)))
    (kept : ∀ w ∈ rest, ∀ t' ∈ w.attempt, w ∈ z.steps ∧ n.attempts[t']!.nonce ≠ n.attempts[t]!.nonce)
    (old : ∀ w ∈ z.steps, ∀ t' ∈ w.attempt, n.attempts[t']!.nonce ≠ n.attempts[t]!.nonce → w ∈ rest)
    (new : u'.attempt = some t ∧ Flies p u' z.msg (M.attempt (n.id t)) r' k' ∧ k'.live i = some (M.attempt (n.id t))) :
    Sound p n' M (st.put (M.attempt (n.id t)) r' k' more) := by
  obtain ⟨-, -, once, len', fl⟩ := h.session z hz
  have cnt : n'.attempts.countP (·.used) = n.attempts.countP (·.used) + 1 := attempts ▸ count_use l unused
  refine h.put l P more eb en ek (f := ({ · with busy := true })) batches attempts
    (nonces.trans (congrArg (List.modify _ · _) (use_nonce n t t))) ⟨rfl, rfl⟩ (fun _ => ⟨free, fun x => by cases x⟩)
    hz hz' same (Option.some.inj (P.roles.1.symm.trans roles)) ⟨?_, by simp [steps]; omega⟩
    (fun w hw t' ht' => ?_) (fun w hw t' ht' e => steps ▸ List.mem_append_left _ (old w hw t' ht' e))
    fun j e => ⟨Option.some.inj (e.symm.trans new.2.2), u', by simp [steps], new.1⟩
  · simp only [steps, List.filterMap_append, List.filterMap_cons, new.1, List.filterMap_nil]
    refine List.nodup_append.2 ⟨once.sublist sub, by simp, fun a ha b hb e => ?_⟩
    obtain ⟨w, hw, x⟩ := List.mem_filterMap.1 ha
    obtain rfl : b = t := by simpa using hb
    exact (kept w hw a x).2 (e ▸ rfl)
  · rcases List.mem_append.1 (steps ▸ hw) with x | x
    · exact .inr (kept w x t' ht')
    · obtain rfl : w = u' := by simpa using x
      exact .inl ⟨Option.some.inj (ht'.symm.trans new.1), new.2.1⟩
/-- A session with no step begins or ends, or its flag changes. -/
theorem Sound.session_change (h : Sound p n M st) {s : Option Session} (steps : s.elim [] (·.steps) = n.steps)
    (ok : ∀ z' ∈ s, Valid z'.roles ∧ (if z'.width = 0 then z'.roles.second else z'.roles.first).val = p ∧
      ∀ z ∈ n.session, z.steps ≠ [] → z'.msg = z.msg ∧ z'.roles = z.roles) : Sound p { n with session := s } M st := by
  refine ⟨h.names, h.apart, h.counts, h.nonces, h.attempts, fun z' hz' => ?_, fun b k hk i j x y => ?_⟩
  · obtain ⟨a, b, c⟩ := ok z' hz'
    have e : z'.steps = n.steps := by obtain rfl : s = some z' := hz'; exact steps
    cases o : n.session with
    | none => simp only [Note.steps, o, Option.elim] at e; simp [a, b, e]
    | some z =>
      simp only [Note.steps, o, Option.elim] at e
      obtain ⟨-, -, x, y, w⟩ := h.session z o
      refine ⟨a, b, e ▸ x, e ▸ y, fun u hu t ht => ?_⟩
      obtain ⟨c₁, c₂⟩ := c z o (List.ne_nil_of_mem (e ▸ hu))
      rw [c₁, c₂]; exact w u (e ▸ hu) t ht
  · obtain ⟨z, hz, u, hu, rest⟩ := h.live b k hk i j x y
    cases s with
    | none => simp only [Note.steps, Option.mem_def.1 hz, Option.elim] at steps; simp [← steps] at hu
    | some z' =>
      simp only [Note.steps, Option.mem_def.1 hz, Option.elim] at steps
      exact ⟨z', rfl, u, steps ▸ hu, rest⟩

end Refine.Nunatak
