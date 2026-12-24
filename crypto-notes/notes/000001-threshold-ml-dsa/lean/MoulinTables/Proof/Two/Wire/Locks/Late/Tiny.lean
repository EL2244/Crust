import MoulinTables.Proof.Two.Wire.Locks.Base

/-! # A lock, the stream over it and the message: two hosts that no caller within the rules tells apart -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Late
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur coupled_maps coupled_binds coupled_seq)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α : Type}

abbrev Pos (p : Profile) := View p × Fin 16 × p.Party
abbrev V5 := Vec 5 Fq
abbrev lockCell (y : Pos p) : Slot R := .spot (.lock y.1 y.2.1 y.2.2)
abbrev pointCell (y : Pos p) : Slot R := .point y.1 y.2.1 y.2.2
abbrev markCell (y : Pos p) : Slot R := .spot (.body y.1 y.2.1 y.2.2)
def getLock (y : Pos p) : Code R V5 := cell (lockCell y)
def getPoint (y : Pos p) : Code R V5 := cell (pointCell y)
def getMark (y : Pos p) : Code R V5 := Prod.snd <$> (cell (markCell y) : Code R (Body R × V5))
/-- The cells that the small hosts keep. -/
def Ours : Slot R → Prop | .spot (.lock ..) | .spot (.body ..) | .point .. => True | _ => False
/-- A message with its response and the state of the accept key, a read of the lock or of the stream, and a pass. -/
inductive Tiny (p : Profile) | send (y : Pos p) (r : V5) (shut : Prop) | lock (y : Pos p) | point (y : Pos p) | pass (y : Pos p) (r : V5)
variable (R) in
abbrev Core := Prog (Slot R ⊕ Tiny p) (Two Slot.Val fun _ => V5)
abbrev Kept' (p : Profile) := Pos p → Option V5
variable (R) in
abbrev Small := Tiny p → Kept' p → Code R (V5 × Kept' p)
def atop (h : Small R) : (x : Slot R ⊕ Tiny p) → Kept' p → Code R (Two Slot.Val (fun _ => V5) x × Kept' p)
  | .inl c, s => (·, s) <$> cell c
  | .inr t, s => h t s
/-- A read that is ignored. -/
def ahead (e : Bool) (y : Pos p) (c : Prop) : Code R V5 := if e then (if c then getPoint y else getLock y) else pure 0
/-- The true locks. -/
def left (e : Bool) : Small R
  | .send y r c, s => do let _ ← ahead e y c; let a ← getLock y; let b ← getPoint y; pure (r + a + b, s)
  | .lock y, s => (·, s) <$> getLock y
  | .point y, s => (·, s) <$> getPoint y
  | .pass .., s => pure (0, s)
def derived (y : Pos p) (s : Kept' p) : Code R (V5 × Kept' p) :=
  (·, s) <$> (s y).elim (getLock y) fun r => do let w ← getMark y; let b ← getPoint y; pure (w - r - b)
/-- The message is a cell, and a lock that was shut at the message follows from it. -/
def tied (e : Bool) : Small R
  | .send y r c, s => do let _ ← ahead e y c; let w ← getMark y; pure (w, if c then update s y (some r) else s)
  | .lock y, s => derived y s
  | .point y, s => (·, s) <$> getPoint y
  | .pass .., s => pure (0, s)
/-- The same, for locks at a pass alone. -/
def passed (e : Bool) : Small R
  | .send y _ _, s => do let _ ← ahead e y True; let w ← getMark y; pure (w, s)
  | .lock y, s => derived y s
  | .point y, s => (·, s) <$> getPoint y
  | .pass y r, s => pure (0, update s y (some r))
/-- The late locks. -/
def right (e : Bool) : Small R
  | .send y _ _, s => do let _ ← ahead e y True; let w ← getMark y; let b ← getPoint y; pure (w + b, s)
  | .lock y, s => (·, s) <$> (s y).elim (getLock y) fun r => (· - r) <$> getMark y
  | .point y, s => (·, s) <$> getPoint y
  | .pass y r, s => pure (0, update s y (some r))

/-! ## The rules -/
structure Record (p : Profile) where
  sent : Pos p → Option (V5 × Prop) := fun _ => none
  (locked pointed passed : Set (Pos p) := ∅)
def Record.Allows (ρ : Record p) : Tiny p → Prop
  | .send y _ c => ρ.sent y = none ∧ (c → y ∉ ρ.locked) ∧ (¬ c → y ∉ ρ.pointed)
  | .lock y => ∀ r, ρ.sent y = some (r, True) → y ∈ ρ.passed ∨ y ∉ ρ.pointed
  | .point y => ∀ r c, ρ.sent y = some (r, c) → c ∧ (y ∈ ρ.passed ∨ y ∉ ρ.locked)
  | .pass y r => ρ.sent y = some (r, True) ∧ y ∉ ρ.locked
def Record.note (ρ : Record p) : Tiny p → Record p
  | .send y r c => { ρ with sent := update ρ.sent y (some (r, c)) }
  | .lock y => { ρ with locked := insert y ρ.locked }
  | .point y => { ρ with pointed := insert y ρ.pointed }
  | .pass y _ => { ρ with passed := insert y ρ.passed }
/-- Each call keeps the rules, and `T` holds at each end. -/
def Obeys (T : α → Record p → Prop) : Core R α → Record p → Prop
  | .ret a, ρ => T a ρ
  | .draw _ k, ρ => ∀ b, Obeys T (k b) ρ
  | .ask (.inl c) k, ρ => ¬ Ours c ∧ ∀ r, Obeys T (k r) ρ
  | .ask (.inr t) k, ρ => ρ.Allows t ∧ ∀ r, Obeys T (k r) (ρ.note t)

def Others (K K' : Cells R) : Prop := ∀ c, ¬ Ours c → K c = K' c
theorem sim_run {h h' : Small R} {Rel : Record p → Kept' p × Cells R → Kept' p × Cells R → Prop}
    (other : ∀ ρ s s' c (v : Slot.Val c), ¬ Ours c → Rel ρ s s' → Rel ρ (s.1, update s.2 c (some v)) (s'.1, update s'.2 c (some v)))
    (same : ∀ ρ s s', Rel ρ s s' → Others s.2 s'.2)
    (step : ∀ ρ t s s', ρ.Allows t → Rel ρ s s' → Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel (ρ.note t) (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro Slot.law) (h t s.1) s.2) (lawWith (ro Slot.law) (h' t s'.1) s'.2))
    {T : α → Record p → Prop} (E : Core R α) {ρ s s'} (o : Obeys T E ρ) (e : Rel ρ s s') :
    Coupled (fun r r' => r.1.1 = r'.1.1) 1 0 (lawWith (ro Slot.law) (E.serve (atop h) s.1) s.2) (lawWith (ro Slot.law) (E.serve (atop h') s'.1) s'.2) := by
  induction E generalizing ρ s s' with
  | ret a => exact Coupled.pure rfl
  | draw l k ih => exact coupled_binds l fun b _ => ih b (o b) e
  | ask x k ih =>
    show Coupled _ _ _ (lawWith _ (atop h x s.1 >>= _) _) (lawWith _ (atop h' x s'.1 >>= _) _)
    rw [lawWith_seq, lawWith_seq]
    cases x with
    | inl c =>
      simp only [atop, lawWith_map, cell, lawWith_call, PMF.bind_map]
      have q := same ρ s s' e c o.1
      rcases d : s.2 c with _ | v
      · rw [ro_none _ d, ro_none _ (q.symm.trans d), PMF.bind_map, PMF.bind_map]
        exact coupled_binds _ fun v _ => ih v (o.2 v) (other ρ s s' c v o.1 e)
      · rw [ro_some _ d, ro_some _ (q.symm.trans d), PMF.pure_bind, PMF.pure_bind]; exact ih v (o.2 v) e
    | inr t =>
      refine coupled_seq (step ρ t s s' o.1 e) ?_
      rintro ⟨⟨a, s₁⟩, K₁⟩ ⟨⟨_, s₂⟩, K₂⟩ ⟨rfl, e₁⟩
      exact ih a (o.2 a) e₁

/-! ## Reads -/
def putL (K : Cells R) (y : Pos p) (a : V5) : Cells R := update K (lockCell y) (some a)
def putP (K : Cells R) (y : Pos p) (a : V5) : Cells R := update K (pointCell y) (some a)
def putM (K : Cells R) (y : Pos p) (a : Body R × V5) : Cells R := update K (markCell y) (some a)
theorem run_cell (c : Slot R) (K : Cells R) : lawWith (ro Slot.law) (cell c) K = ro Slot.law c K := lawWith_call _ _ _
theorem lock_some {y : Pos p} {K : Cells R} {a : V5} (h : K (lockCell y) = some a) : lawWith (ro Slot.law) (getLock y) K = .pure (a, K) :=
  (run_cell _ K).trans (ro_some _ h)
theorem point_some {y : Pos p} {K : Cells R} {a : V5} (h : K (pointCell y) = some a) : lawWith (ro Slot.law) (getPoint y) K = .pure (a, K) :=
  (run_cell _ K).trans (ro_some _ h)
theorem mark_some {y : Pos p} {K : Cells R} {a : Body R × V5} (h : K (markCell y) = some a) : lawWith (ro Slot.law) (getMark y) K = .pure (a.2, K) := by
  rw [getMark, lawWith_map, run_cell, ro_some _ h, PMF.pure_map]
theorem lock_none {y : Pos p} {K : Cells R} (h : K (lockCell y) = none) :
    lawWith (ro Slot.law) (getLock y) K = (unif V5).map fun a => (a, putL K y a) := (run_cell _ K).trans (ro_none _ h)
theorem point_none {y : Pos p} {K : Cells R} (h : K (pointCell y) = none) :
    lawWith (ro Slot.law) (getPoint y) K = (unif V5).map fun a => (a, putP K y a) := (run_cell _ K).trans (ro_none _ h)
theorem mark_none {y : Pos p} {K : Cells R} (h : K (markCell y) = none) (e : V5 ≃ V5) : lawWith (ro Slot.law) (getMark y) K =
    (unif V5).bind fun a => (unif (Body R)).map fun b => (e a, putM K y (b, e a)) := by
  rw [getMark, lawWith_map, run_cell, ro_none _ h, PMF.map_comp]
  refine ext_mean fun φ => ?_
  rw [mean_map, show Slot.law (R := R) (markCell y) = unif (Body R × V5) from rfl, ← unif_map_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr (.refl _) e)),
    mean_map, unif_prod]
  simp only [mean_bind, mean_map]; rfl
/-- A cell that both tables hold alike is read alike. -/
theorem both_read (c : Slot R) {K K' : Cells R} (h : K c = K' c) :
    Coupled (fun r r' => ∃ v, r = (v, update K c (some v)) ∧ r' = (v, update K' c (some v))) 1 0
      (lawWith (ro Slot.law) (cell c) K) (lawWith (ro Slot.law) (cell c) K') := by
  rw [run_cell, run_cell]
  rcases d : K c with _ | v
  · rw [ro_none _ d, ro_none _ (h.symm.trans d)]; exact coupled_maps _ fun v _ => ⟨v, rfl, rfl⟩
  · rw [ro_some _ d, ro_some _ (h.symm.trans d)]
    exact Coupled.pure ⟨v, by rw [← d, update_eq_self], by rw [← d, h, update_eq_self]⟩
theorem both_lock {y : Pos p} {K K' : Cells R} (h : K (lockCell y) = K' (lockCell y)) :
    Coupled (fun r r' => ∃ v, r = (v, putL K y v) ∧ r' = (v, putL K' y v)) 1 0 (lawWith (ro Slot.law) (getLock y) K) (lawWith (ro Slot.law) (getLock y) K') :=
  both_read (lockCell y) h
theorem both_point {y : Pos p} {K K' : Cells R} (h : K (pointCell y) = K' (pointCell y)) :
    Coupled (fun r r' => ∃ v, r = (v, putP K y v) ∧ r' = (v, putP K' y v)) 1 0 (lawWith (ro Slot.law) (getPoint y) K) (lawWith (ro Slot.law) (getPoint y) K') :=
  both_read (pointCell y) h
section Cells
variable {y y' : Pos p} {K : Cells R}
theorem lock_inj (h : (lockCell y : Slot R) = lockCell y') : y = y' := by obtain ⟨_, _, _⟩ := y; obtain ⟨_, _, _⟩ := y'; cases h; rfl
theorem point_inj (h : (pointCell y : Slot R) = pointCell y') : y = y' := by obtain ⟨_, _, _⟩ := y; obtain ⟨_, _, _⟩ := y'; cases h; rfl
theorem mark_inj (h : (markCell y : Slot R) = markCell y') : y = y' := by obtain ⟨_, _, _⟩ := y; obtain ⟨_, _, _⟩ := y'; cases h; rfl
/-- The three cells of a position. -/
def Trio (K : Cells R) (y : Pos p) : Option V5 × Option V5 × Option V5 :=
  (K (lockCell y), K (pointCell y), (K (markCell y) : Option (Body R × V5)).map Prod.snd)
theorem trio_other {c : Slot R} (h : ¬ Ours c) (v) : Trio (update K c v) = Trio K := by
  funext y
  have a : lockCell y ≠ c := fun e => h (e ▸ trivial)
  have b : pointCell y ≠ c := fun e => h (e ▸ trivial)
  have d : markCell y ≠ c := fun e => h (e ▸ trivial)
  simp only [Trio, update_of_ne a, update_of_ne b, update_of_ne d]
theorem trio_lock (a : V5) : Trio (putL K y a) = update (Trio K) y (some a, (Trio K y).2) := by
  funext z
  have b : pointCell z ≠ (lockCell y : Slot R) := nofun
  have d : markCell z ≠ (lockCell y : Slot R) := nofun
  by_cases e : z = y
  · subst e; simp only [Trio, putL, putP, putM, update_self, update_of_ne b, update_of_ne d]
  · simp only [Trio, putL, putP, putM, update_of_ne e, update_of_ne b, update_of_ne d, update_of_ne fun q : lockCell z = (lockCell y : Slot R) => e (lock_inj q)]
theorem trio_point (a : V5) : Trio (putP K y a) = update (Trio K) y ((Trio K y).1, some a, (Trio K y).2.2) := by
  funext z
  have b : lockCell z ≠ (pointCell y : Slot R) := nofun
  have d : markCell z ≠ (pointCell y : Slot R) := nofun
  by_cases e : z = y
  · subst e; simp only [Trio, putL, putP, putM, update_self, update_of_ne b, update_of_ne d]
  · simp only [Trio, putL, putP, putM, update_of_ne e, update_of_ne b, update_of_ne d, update_of_ne fun q : pointCell z = (pointCell y : Slot R) => e (point_inj q)]
theorem trio_mark (a : Body R × V5) : Trio (putM K y a) = update (Trio K) y ((Trio K y).1, (Trio K y).2.1, some a.2) := by
  funext z
  have b : lockCell z ≠ (markCell y : Slot R) := nofun
  have d : pointCell z ≠ (markCell y : Slot R) := nofun
  by_cases e : z = y
  · subst e; simp only [Trio, putL, putP, putM, update_self, update_of_ne b, update_of_ne d, Option.map_some]
  · simp only [Trio, putL, putP, putM, update_of_ne e, update_of_ne b, update_of_ne d, update_of_ne fun q : markCell z = (markCell y : Slot R) => e (mark_inj q)]
/-- Only the cells of one position have changed. -/
def Touch (y : Pos p) (K K₁ : Cells R) : Prop := Others K₁ K ∧ ∀ z, z ≠ y → Trio K₁ z = Trio K z
theorem Touch.refl : Touch y K K := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Touch.lock {K₁ : Cells R} (h : Touch y K K₁) (a : V5) : Touch y K (putL K₁ y a) :=
  ⟨fun z hz => (update_of_ne (fun e : z = lockCell y => hz (e ▸ trivial)) _ _).trans (h.1 z hz), fun z hz => by rw [trio_lock, update_of_ne hz, h.2 z hz]⟩
theorem Touch.point {K₁ : Cells R} (h : Touch y K K₁) (a : V5) : Touch y K (putP K₁ y a) :=
  ⟨fun z hz => (update_of_ne (fun e : z = pointCell y => hz (e ▸ trivial)) _ _).trans (h.1 z hz), fun z hz => by rw [trio_point, update_of_ne hz, h.2 z hz]⟩
theorem Touch.mark {K₁ : Cells R} (h : Touch y K K₁) (a : Body R × V5) : Touch y K (putM K₁ y a) :=
  ⟨fun z hz => (update_of_ne (fun e : z = markCell y => hz (e ▸ trivial)) _ _).trans (h.1 z hz), fun z hz => by rw [trio_mark, update_of_ne hz, h.2 z hz]⟩
theorem Others.both {K' : Cells R} (h : Others K K') (c : Slot R) (v) : Others (update K c v) (update K' c v) := fun z hz => by
  by_cases e : z = c
  · subst e; rw [update_self, update_self]
  · rw [update_of_ne e, update_of_ne e, h z hz]
theorem mark_of {w : V5} (h : (Trio K y).2.2 = some w) : ∃ b, K (markCell y) = some (b, w) := by
  obtain ⟨⟨b, _⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨b, e⟩
theorem mark_not (h : (Trio K y).2.2 = none) : K (markCell y) = none := Option.map_eq_none_iff.1 h
end Cells

/-- A relation position by position. -/
def Each (P : Option (V5 × Prop) → Prop → Prop → Prop → Option V5 → Option V5 → Option V5 × Option V5 × Option V5 →
    Option V5 × Option V5 × Option V5 → Prop) (ρ : Record p) (s s' : Kept' p × Cells R) : Prop := Others s.2 s'.2 ∧
  ∀ y, P (ρ.sent y) (y ∈ ρ.locked) (y ∈ ρ.pointed) (y ∈ ρ.passed) (s.1 y) (s'.1 y) (Trio s.2 y) (Trio s'.2 y)
theorem Each.other {P} (ρ : Record p) (s s' : Kept' p × Cells R) (c) (v : Slot.Val c) (h : ¬ Ours c) (e : Each P ρ s s') :
    Each P ρ (s.1, update s.2 c (some v)) (s'.1, update s'.2 c (some v)) :=
  ⟨e.1.both c _, fun y => by simp only [trio_other h]; exact e.2 y⟩
def Tiny.at : Tiny p → Pos p | .send y .. | .lock y | .point y | .pass y _ => y
/-- A step changes one position. -/
theorem Each.step {P} {ρ : Record p} {s s' u u' : Kept' p} {K K' U U' : Cells R} (e : Each P ρ (s, K) (s', K')) (t : Tiny p) {y : Pos p} (hy : t.at = y)
    (o : Touch y K U) (o' : Touch y K' U') (off : ∀ z, z ≠ y → u z = s z ∧ u' z = s' z)
    (here : P ((ρ.note t).sent y) (y ∈ (ρ.note t).locked) (y ∈ (ρ.note t).pointed) (y ∈ (ρ.note t).passed) (u y) (u' y) (Trio U y) (Trio U' y)) :
    Each P (ρ.note t) (u, U) (u', U') := ⟨fun c hc => (o.1 c hc).trans ((e.1 c hc).trans (o'.1 c hc).symm), fun z => by
  by_cases c : z = y
  · exact c ▸ here
  · dsimp only
    rw [(off z c).1, (off z c).2, o.2 z c, o'.2 z c]
    have := e.2 z
    subst hy
    cases t <;> simp only [Record.note, Tiny.at] at c ⊢ <;> simpa only [update_of_ne c, Set.mem_insert_iff, c, false_or] using this⟩
theorem lock_now {K : Cells R} {y : Pos p} {a : V5} (h : (Trio K y).1 = some a) : lawWith (ro Slot.law) (getLock y) K = .pure (a, K) := lock_some h
theorem point_now {K : Cells R} {y : Pos p} {a : V5} (h : (Trio K y).2.1 = some a) : lawWith (ro Slot.law) (getPoint y) K = .pure (a, K) := point_some h
theorem lock_new {K : Cells R} {y : Pos p} (h : (Trio K y).1 = none) :
    lawWith (ro Slot.law) (getLock y) K = (unif V5).map fun a => (a, putL K y a) := lock_none h
theorem point_new {K : Cells R} {y : Pos p} (h : (Trio K y).2.1 = none) :
    lawWith (ro Slot.law) (getPoint y) K = (unif V5).map fun a => (a, putP K y a) := point_none h
theorem mark_new {K : Cells R} {y : Pos p} (h : (Trio K y).2.2 = none) (e : V5 ≃ V5) : lawWith (ro Slot.law) (getMark y) K =
    (unif V5).bind fun a => (unif (Body R)).map fun b => (e a, putM K y (b, e a)) := mark_none (mark_not h) e

/-! ## From the true locks to locks that follow from the message -/
def First (sent : Option (V5 × Prop)) (locked pointed _passed : Prop) (_s s' : Option V5) (k k' : Option V5 × Option V5 × Option V5) : Prop :=
  match sent with
  | none => s' = none ∧ k.1 = k'.1 ∧ k.2.1 = k'.2.1 ∧ k'.2.2 = none ∧ (¬ locked → k.1 = none) ∧ (¬ pointed → k.2.1 = none)
  | some (r, c) => if c then s' = some r ∧ ∃ w b, k'.2.2 = some w ∧ k.2.1 = some b ∧ k'.2.1 = some b ∧ k.1 = some (w - r - b) else s' = none ∧ k.1 = k'.1
theorem first_step (ρ : Record p) (t : Tiny p) (s s' : Kept' p × Cells R) (a : ρ.Allows t) (e : Each First ρ s s') :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Each First (ρ.note t) (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro Slot.law) (left true t s.1) s.2) (lawWith (ro Slot.law) (tied true t s'.1) s'.2) := by
  obtain ⟨s, K⟩ := s; obtain ⟨s', K'⟩ := s'
  have h := e.2 t.at
  cases t with
  | send y r c =>
    simp only [Tiny.at, a.1, First] at h
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
    simp only [left, tied, ahead, if_true, lawWith_seq, lawWith_pure]
    by_cases x : c
    · simp only [if_pos x]
      refine coupled_seq (both_point h₂) ?_
      rintro _ _ ⟨b, rfl, rfl⟩
      dsimp only
      rw [lock_new (by rw [trio_point, update_self]; exact h₄ (a.2.1 x)), mark_new (by rw [trio_point, update_self]; exact h₃)
        ((Equiv.addLeft r).trans (Equiv.addRight b)), PMF.bind_map, PMF.bind_bind]
      refine coupled_binds _ fun l _ => ?_
      rw [PMF.bind_map, comp_apply, point_now (a := b) (by simp only [trio_lock, trio_point, update_self]), PMF.pure_bind]
      refine MoulinCores.coupled_right _ fun d _ => Coupled.pure ⟨rfl, ?_⟩
      refine e.step _ rfl ((Touch.refl.point b).lock l) ((Touch.refl.point b).mark (d, r + l + b)) (fun z hz => ⟨rfl, update_of_ne hz _ _⟩) ?_
      simp only [Record.note, Tiny.at, update_self, First, if_pos x, trio_lock, trio_point, trio_mark, true_and]
      exact ⟨_, b, rfl, rfl, rfl, congrArg some (show l = r + l + b - r - b by abel)⟩
    · simp only [if_neg x]
      refine coupled_seq (both_lock h₁) ?_
      rintro _ _ ⟨l, rfl, rfl⟩
      dsimp only
      rw [lock_now (a := l) (by rw [trio_lock, update_self]), PMF.pure_bind, point_new (by rw [trio_lock, update_self]; exact h₅ (a.2.2 x)),
        mark_new (by rw [trio_lock, update_self]; exact h₃) (Equiv.addLeft (r + l)), PMF.bind_map, PMF.bind_bind]
      refine coupled_binds _ fun b _ => ?_
      rw [PMF.bind_map]
      refine MoulinCores.coupled_right _ fun d _ => Coupled.pure ⟨rfl, ?_⟩
      refine e.step _ rfl ((Touch.refl.lock l).point b) ((Touch.refl.lock l).mark (d, r + l + b)) (fun z hz => ⟨rfl, rfl⟩) ?_
      simp only [Record.note, Tiny.at, update_self, First, if_neg x, trio_lock, trio_point, trio_mark, and_true]; exact h₀
  | lock y =>
    simp only [left, tied, derived, lawWith_map]
    refine Coupled.map ?_
    have plain (n : s' y = none) (q : K (lockCell y) = K' (lockCell y))
        (fin : ∀ l, First (ρ.sent y) True (y ∈ ρ.pointed) (y ∈ ρ.passed) (s y) (s' y) (some l, (Trio K y).2) (some l, (Trio K' y).2)) :
        Coupled (fun r r' => r.1 = r'.1 ∧ Each First (ρ.note (.lock y)) (s, r.2) (s', r'.2)) 1 0 (lawWith (ro Slot.law) (getLock y) K)
          (lawWith (ro Slot.law) ((s' y).elim (getLock y) fun r => do let w ← getMark y; let b ← getPoint y; pure (w - r - b)) K') := by
      rw [n]
      refine (both_lock q).mono ?_ le_rfl le_rfl
      rintro _ _ ⟨l, rfl, rfl⟩
      refine ⟨rfl, e.step _ rfl (Touch.refl.lock l) (Touch.refl.lock l) (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
      simpa only [Record.note, Tiny.at, trio_lock, update_self, Set.mem_insert_iff, true_or] using fin l
    simp only [Tiny.at] at h
    rcases q : ρ.sent y with _ | ⟨r, c⟩
    · simp only [q, First] at h
      exact plain h.1 h.2.1 fun l => by simp only [q, First]; exact ⟨h.1, trivial, h.2.2.1, h.2.2.2.1, by simp, h.2.2.2.2.2⟩
    · simp only [q, First] at h
      by_cases x : c
      · rw [if_pos x] at h
        obtain ⟨n, w, b, h₁, h₂, h₃, h₄⟩ := h
        obtain ⟨d, h₁'⟩ := mark_of h₁
        rw [n, Option.elim_some, lock_some h₄, lawWith_seq, mark_some h₁', PMF.pure_bind, lawWith_seq, point_some h₃, PMF.pure_bind]
        refine Coupled.pure ⟨rfl, e.step _ rfl .refl .refl (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
        simp only [Record.note, Tiny.at, q, First, if_pos x]; exact ⟨n, w, b, h₁, h₂, h₃, h₄⟩
      · rw [if_neg x] at h
        exact plain h.1 h.2 fun l => by simp only [q, First, if_neg x]; exact ⟨h.1, trivial⟩
  | point y =>
    simp only [left, tied, lawWith_map]
    refine Coupled.map ?_
    simp only [Tiny.at] at h
    rcases q : ρ.sent y with _ | ⟨r, c⟩
    · simp only [q, First] at h
      refine (both_point h.2.2.1).mono ?_ le_rfl le_rfl
      rintro _ _ ⟨l, rfl, rfl⟩
      refine ⟨rfl, e.step _ rfl (Touch.refl.point l) (Touch.refl.point l) (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
      simp only [Record.note, Tiny.at, q, First, trio_point, update_self, Set.mem_insert_iff, true_or]
      exact ⟨h.1, h.2.1, trivial, h.2.2.2.1, h.2.2.2.2.1, by simp⟩
    · have x := (a r c q).1
      simp only [q, First, if_pos x] at h
      obtain ⟨n, w, b, h₁, h₂, h₃, h₄⟩ := h
      rw [point_some h₂, point_some h₃]
      refine Coupled.pure ⟨rfl, e.step _ rfl .refl .refl (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
      simp only [Record.note, Tiny.at, q, First, if_pos x]; exact ⟨n, w, b, h₁, h₂, h₃, h₄⟩
  | pass y r => exact Coupled.pure ⟨rfl, e.step _ rfl .refl .refl (fun _ _ => ⟨rfl, rfl⟩) h⟩

/-! ## From locks that follow from the message to locks at a pass -/
def Second (sent : Option (V5 × Prop)) (locked pointed passed : Prop) (s s' : Option V5) (k k' : Option V5 × Option V5 × Option V5) : Prop :=
  k.2.2 = k'.2.2 ∧ match sent with
  | none => s = none ∧ s' = none ∧ ¬ passed ∧ k.1 = k'.1 ∧ k.2.1 = k'.2.1 ∧ (¬ locked → k'.1 = none) ∧ (¬ pointed → k.2.1 = none)
  | some (r, c) => if c then s = some r ∧ (if passed then s' = some r ∧ k.2.1 = k'.2.1 else s' = none ∧ ∃ w, k.2.2 = some w ∧
      if locked then ∃ b, k.2.1 = some b ∧ k'.1 = some (w - r - b) else k.2.1 = k'.2.1 ∧ k'.1 = none ∧ (¬ pointed → k.2.1 = none))
    else s = none ∧ s' = none ∧ k.1 = k'.1
theorem both_mark {y : Pos p} {K K' : Cells R} (h : (Trio K y).2.2 = (Trio K' y).2.2) :
    Coupled (fun r r' => ∃ v b b', r = (v, putM K y (b, v)) ∧ r' = (v, putM K' y (b', v))) 1 0
      (lawWith (ro Slot.law) (getMark y) K) (lawWith (ro Slot.law) (getMark y) K') := by
  rcases d : (Trio K y).2.2 with _ | v
  · rw [mark_new d (.refl _), mark_new (h.symm.trans d) (.refl _)]
    exact coupled_binds _ fun v _ => coupled_maps _ fun b _ => ⟨v, b, b, rfl, rfl⟩
  · obtain ⟨b, e⟩ := mark_of d; obtain ⟨b', e'⟩ := mark_of (h.symm.trans d)
    rw [mark_some e, mark_some e']
    exact Coupled.pure ⟨v, b, b', by rw [putM, ← e, update_eq_self], by rw [putM, ← e', update_eq_self]⟩
theorem second_step (ρ : Record p) (t : Tiny p) (s s' : Kept' p × Cells R) (a : ρ.Allows t) (e : Each Second ρ s s') :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Each Second (ρ.note t) (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro Slot.law) (tied false t s.1) s.2) (lawWith (ro Slot.law) (passed false t s'.1) s'.2) := by
  obtain ⟨s, K⟩ := s; obtain ⟨s', K'⟩ := s'
  have h := e.2 t.at
  cases t with
  | send y r c =>
    simp only [Tiny.at, a.1, Second] at h
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    simp only [tied, passed, ahead, Bool.false_eq_true, if_false, pure_bind, lawWith_seq, lawWith_pure]
    refine coupled_seq (both_mark h₀) ?_
    rintro _ _ ⟨w, b, b', rfl, rfl⟩
    refine Coupled.pure ⟨rfl, e.step _ rfl (Touch.refl.mark (b, w)) (Touch.refl.mark (b', w)) (fun z hz => ⟨?_, rfl⟩) ?_⟩
    · dsimp only; split_ifs; exacts [update_of_ne hz _ _, rfl]
    · simp only [Record.note, Tiny.at, update_self, Second, trio_mark, true_and]
      by_cases x : c
      · simp only [if_pos x, update_self, if_neg h₃, if_neg (a.2.1 x), true_and]; exact ⟨h₂, w, rfl, h₅, h₆ (a.2.1 x), h₇⟩
      · simp only [if_neg x]; exact ⟨h₁, h₂, h₄⟩
  | lock y =>
    simp only [tied, passed, derived, lawWith_map]
    refine Coupled.map ?_
    have plain (n : s y = none) (n' : s' y = none) (q : K (lockCell y) = K' (lockCell y))
        (fin : ∀ l, Second (ρ.sent y) True (y ∈ ρ.pointed) (y ∈ ρ.passed) (s y) (s' y) (some l, (Trio K y).2) (some l, (Trio K' y).2)) :
        Coupled (fun r r' => r.1 = r'.1 ∧ Each Second (ρ.note (.lock y)) (s, r.2) (s', r'.2)) 1 0
          (lawWith (ro Slot.law) ((s y).elim (getLock y) fun r => do let w ← getMark y; let b ← getPoint y; pure (w - r - b)) K)
          (lawWith (ro Slot.law) ((s' y).elim (getLock y) fun r => do let w ← getMark y; let b ← getPoint y; pure (w - r - b)) K') := by
      rw [n, n']
      refine (both_lock q).mono ?_ le_rfl le_rfl
      rintro _ _ ⟨l, rfl, rfl⟩
      refine ⟨rfl, e.step _ rfl (Touch.refl.lock l) (Touch.refl.lock l) (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
      simpa only [Record.note, Tiny.at, trio_lock, update_self, Set.mem_insert_iff, true_or] using fin l
    simp only [Tiny.at] at h
    rcases q : ρ.sent y with _ | ⟨r, c⟩
    · simp only [q, Second] at h
      obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
      exact plain h₁ h₂ h₄ fun l => by simp only [q, Second]; exact ⟨h₀, h₁, h₂, h₃, trivial, h₅, by simp, h₇⟩
    · simp only [q, Second] at h
      by_cases x : c
      swap
      · rw [if_neg x] at h
        exact plain h.2.1 h.2.2.1 h.2.2.2 fun l => by simp only [q, Second, if_neg x]; exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩
      rw [if_pos x] at h
      obtain ⟨h₀, h₁, h⟩ := h
      by_cases g : y ∈ ρ.passed
      · rw [if_pos g] at h
        simp only [h₁, h.1, Option.elim_some, lawWith_seq, lawWith_pure]
        refine coupled_seq (both_mark h₀) ?_
        rintro _ _ ⟨w, b, b', rfl, rfl⟩
        refine coupled_seq (both_point (show (Trio _ y).2.1 = (Trio _ y).2.1 by simp only [trio_mark, update_self]; exact h.2)) ?_
        rintro _ _ ⟨d, rfl, rfl⟩
        refine Coupled.pure ⟨rfl, e.step _ rfl ((Touch.refl.mark (b, w)).point d) ((Touch.refl.mark (b', w)).point d) (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
        · simp only [Record.note, Tiny.at, q, Second, if_pos x, if_pos g, trio_point, trio_mark, update_self, true_and, and_true]; exact ⟨h₁, h.1⟩
      rw [if_neg g] at h
      obtain ⟨h₂, w, h₃, h⟩ := h
      obtain ⟨m, hm⟩ := mark_of h₃
      simp only [h₁, h₂, Option.elim_some, Option.elim_none, lawWith_seq, lawWith_pure, mark_some hm, PMF.pure_bind]
      by_cases l : y ∈ ρ.locked
      · rw [if_pos l] at h
        obtain ⟨b, h₄, h₅⟩ := h
        rw [point_some h₄, lock_some h₅, PMF.pure_bind]
        refine Coupled.pure ⟨rfl, e.step _ rfl .refl .refl (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
        simp only [Record.note, Tiny.at, q, Second, if_pos x, if_neg g, Set.mem_insert_iff, true_or, if_true]
        exact ⟨h₀, h₁, h₂, w, h₃, b, h₄, h₅⟩
      · rw [if_neg l] at h
        have n := (a r (q.trans (by rw [eq_true x]))).resolve_left g
        have u : (unif V5).map (fun a => (a, putL K' y a)) = (unif V5).bind fun b => .pure (w - r - b, putL K' y (w - r - b)) := by
          conv_lhs => rw [← unif_map_equiv (Equiv.subLeft (w - r)), PMF.map_comp]
          rfl
        rw [point_new (h.2.2 n), lock_new h.2.1, PMF.bind_map, u]
        refine coupled_binds _ fun b _ => Coupled.pure ⟨rfl, e.step _ rfl (Touch.refl.point b) (Touch.refl.lock (w - r - b)) (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
        simp only [Record.note, Tiny.at, q, Second, if_pos x, if_neg g, Set.mem_insert_iff, true_or, if_true, trio_point, trio_lock, update_self]
        exact ⟨h₀, h₁, h₂, w, h₃, _, rfl, rfl⟩
  | point y =>
    simp only [tied, passed, lawWith_map]
    refine Coupled.map ?_
    simp only [Tiny.at] at h
    have plain (q : K (pointCell y) = K' (pointCell y)) (fin : ∀ b, Second (ρ.sent y) (y ∈ ρ.locked) True (y ∈ ρ.passed) (s y) (s' y)
        ((Trio K y).1, some b, (Trio K y).2.2) ((Trio K' y).1, some b, (Trio K' y).2.2)) :
        Coupled (fun r r' => r.1 = r'.1 ∧ Each Second (ρ.note (.point y)) (s, r.2) (s', r'.2)) 1 0
          (lawWith (ro Slot.law) (getPoint y) K) (lawWith (ro Slot.law) (getPoint y) K') := by
      refine (both_point q).mono ?_ le_rfl le_rfl
      rintro _ _ ⟨l, rfl, rfl⟩
      refine ⟨rfl, e.step _ rfl (Touch.refl.point l) (Touch.refl.point l) (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
      simpa only [Record.note, Tiny.at, trio_point, update_self, Set.mem_insert_iff, true_or] using fin l
    rcases q : ρ.sent y with _ | ⟨r, c⟩
    · simp only [q, Second] at h
      obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
      exact plain h₅ fun l => by simp only [q, Second]; exact ⟨h₀, h₁, h₂, h₃, h₄, trivial, h₆, by simp⟩
    · obtain ⟨x, o⟩ := a r c q
      simp only [q, Second, if_pos x] at h
      obtain ⟨h₀, h₁, h⟩ := h
      by_cases g : y ∈ ρ.passed
      · rw [if_pos g] at h
        exact plain h.2 fun l => by simp only [q, Second, if_pos x, if_pos g]; exact ⟨h₀, h₁, h.1, trivial⟩
      · rw [if_neg g] at h
        obtain ⟨h₂, w, h₃, h⟩ := h
        rw [if_neg (o.resolve_left g)] at h
        exact plain h.1 fun l => by
          simp only [q, Second, if_pos x, if_neg g, if_neg (o.resolve_left g)]; exact ⟨h₀, h₁, h₂, w, h₃, trivial, h.2.1, by simp⟩
  | pass y r =>
    refine Coupled.pure ⟨rfl, e.step _ rfl .refl .refl (fun _ hz => ⟨rfl, update_of_ne hz _ _⟩) ?_⟩
    replace h : Second (ρ.sent y) (y ∈ ρ.locked) (y ∈ ρ.pointed) (y ∈ ρ.passed) (s y) (s' y) (Trio K y) (Trio K' y) := h
    simp only [a.1, Second, if_true] at h
    simp only [Record.note, Tiny.at, a.1, Second, if_true, Set.mem_insert_iff, true_or, update_self, true_and]
    obtain ⟨h₀, h₁, h⟩ := h
    refine ⟨h₀, h₁, ?_⟩
    by_cases g : y ∈ ρ.passed
    · rw [if_pos g] at h; exact h.2
    · rw [if_neg g] at h
      obtain ⟨-, w, -, h⟩ := h
      rw [if_neg a.2] at h; exact h.1

/-! ## From there to the late locks -/
def Third (sent : Option (V5 × Prop)) (_locked _pointed _passed : Prop) (s s' : Option V5) (k k' : Option V5 × Option V5 × Option V5) : Prop :=
  s = s' ∧ k.1 = k'.1 ∧ k.2.1 = k'.2.1 ∧ match sent with
  | none => s = none ∧ k.2.2 = none ∧ k'.2.2 = none
  | some _ => ∃ w b, k.2.1 = some b ∧ k.2.2 = some (w + b) ∧ k'.2.2 = some w
theorem third_step (ρ : Record p) (t : Tiny p) (s s' : Kept' p × Cells R) (a : ρ.Allows t) (e : Each Third ρ s s') :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Each Third (ρ.note t) (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro Slot.law) (passed true t s.1) s.2) (lawWith (ro Slot.law) (right true t s'.1) s'.2) := by
  obtain ⟨s, K⟩ := s; obtain ⟨s', K'⟩ := s'
  have h := e.2 t.at
  cases t with
  | send y r c =>
    simp only [Tiny.at, a.1, Third] at h
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
    simp only [passed, right, ahead, if_true, lawWith_seq, lawWith_pure]
    refine coupled_seq (both_point h₂) ?_
    rintro _ _ ⟨b, rfl, rfl⟩
    dsimp only
    rw [mark_new (by rw [trio_point, update_self]; exact h₄) (Equiv.addRight b), mark_new (by rw [trio_point, update_self]; exact h₅) (.refl _),
      PMF.bind_bind, PMF.bind_bind]
    refine coupled_binds _ fun w _ => ?_
    rw [PMF.bind_map, PMF.bind_map]
    refine coupled_binds _ fun d _ => ?_
    rw [comp_apply, comp_apply, point_now (a := b) (by simp only [trio_mark, trio_point, update_self]), PMF.pure_bind]
    refine Coupled.pure ⟨rfl, e.step _ rfl ((Touch.refl.point b).mark (d, w + b)) ((Touch.refl.point b).mark (d, w)) (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
    · simp only [Record.note, Tiny.at, update_self, Third, trio_point, trio_mark, true_and]
      exact ⟨h₀, h₁, w, b, rfl, rfl, rfl⟩
  | lock y =>
    simp only [passed, right, derived, lawWith_map]
    refine Coupled.map ?_
    simp only [Tiny.at] at h
    rw [← show s y = s' y from h.1]
    rcases n : s y with _ | r
    · refine (both_lock h.2.1).mono ?_ le_rfl le_rfl
      rintro _ _ ⟨l, rfl, rfl⟩
      refine ⟨rfl, e.step _ rfl (Touch.refl.lock l) (Touch.refl.lock l) (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
      simp only [Record.note, Tiny.at, trio_lock, update_self, Third, true_and]; exact ⟨h.1, h.2.2⟩
    · rcases q : ρ.sent y with _ | x
      · simp only [q, Third] at h; exact absurd (n.symm.trans h.2.2.2.1) nofun
      simp only [q, Third] at h
      obtain ⟨w, b, h₁, h₂, h₃⟩ := h.2.2.2
      obtain ⟨m, hm⟩ := mark_of h₂; obtain ⟨m', hm'⟩ := mark_of h₃
      simp only [Option.elim_some, lawWith_seq, lawWith_pure, lawWith_map, mark_some hm, mark_some hm', PMF.pure_bind, point_some h₁, PMF.pure_map]
      exact Coupled.pure ⟨by dsimp only; abel, e.step _ rfl .refl .refl (fun _ _ => ⟨rfl, rfl⟩) (e.2 y)⟩
  | point y =>
    simp only [passed, right, lawWith_map]
    refine Coupled.map ?_
    simp only [Tiny.at] at h
    rcases d : K (pointCell y) with _ | b
    · refine (both_point h.2.2.1).mono ?_ le_rfl le_rfl
      rintro _ _ ⟨l, rfl, rfl⟩
      refine ⟨rfl, e.step _ rfl (Touch.refl.point l) (Touch.refl.point l) (fun _ _ => ⟨rfl, rfl⟩) ?_⟩
      rcases q : ρ.sent y with _ | x
      · simp only [q, Third] at h
        simp only [Record.note, Tiny.at, trio_point, update_self, Third, q, true_and]; exact ⟨h.1, h.2.1, h.2.2.2⟩
      · simp only [q, Third] at h
        obtain ⟨w, b, h₁, -⟩ := h.2.2.2
        exact absurd (d.symm.trans h₁) nofun
    · rw [point_some d, point_some (h.2.2.1.symm.trans d)]
      exact Coupled.pure ⟨rfl, e.step _ rfl .refl .refl (fun _ _ => ⟨rfl, rfl⟩) (e.2 y)⟩
  | pass y r =>
    refine Coupled.pure ⟨rfl, e.step _ rfl .refl .refl (fun _ hz => ⟨update_of_ne hz _ _, update_of_ne hz _ _⟩) ?_⟩
    simp only [Tiny.at, a.1, Third] at h
    simp only [Record.note, Tiny.at, a.1, Third, update_self, true_and]; exact h.2

/-! ## The chain -/
theorem blur_ahead {h : Bool → Small R} (e : ∀ t s, Blur Slot.law (h true t s) (h false t s)) (E : Core R α) (F : α → ℝ≥0∞) :
    mean (lawWith (ro Slot.law) (E.serve (atop (h true)) fun _ => none) fun _ => none) (fun r => F r.1.1) =
      mean (lawWith (ro Slot.law) (E.serve (atop (h false)) fun _ => none) fun _ => none) fun r => F r.1.1 := by
  have b : ∀ x s, Blur Slot.law (atop (h true) x s) (atop (h false) x s) := fun x s => by cases x; exacts [.refl _, e _ s]
  have := congrArg (fun l => mean l fun r => F r.1) (Blur.serve b E (fun _ => none) _ pure fun _ => none)
  simpa only [bind_pure, Blur.lazy_ro, mean_map] using this
/-- For a caller within the rules, each score `F ≤ 1` of its result has at most the mean on the true locks that it has on the late locks. -/
theorem tiny {T : α → Record p → Prop} (E : Core R α) (o : Obeys T E {}) (F : α → ℝ≥0∞) (one : ∀ a, F a ≤ 1) :
    mean (lawWith (ro Slot.law) (E.serve (atop (left false)) fun _ => none) fun _ => none) (fun r => F r.1.1) ≤
      mean (lawWith (ro Slot.law) (E.serve (atop (right false)) fun _ => none) fun _ => none) fun r => F r.1.1 := by
  have run {P} {h h' : Small R} (start : Each P ({} : Record p) ((fun _ => none, fun _ => none) : Kept' p × Cells R) (fun _ => none, fun _ => none)) step :=
    sim_run (h := h) (h' := h') (Rel := Each P) Each.other (fun _ _ _ e => e.1) step E o start (fun r => F r.1.1) (fun r => F r.1.1) (fun _ => one _)
      fun _ _ e => by rw [e]
  have drop {h : Bool → Small R} (q : ∀ t s, h true t s = h false t s ∨ ∃ (g : Code R V5), h true t s = g >>= fun _ => h false t s) (t s) :
      Blur Slot.law (h true t s) (h false t s) := by
    rcases q t s with e | ⟨g, e⟩ <;> rw [e]
    exacts [.refl _, Blur.drop _ _]
  have a := run (P := First) ⟨fun _ _ => rfl, fun _ => by simp [First, Trio]⟩ first_step
  have b := run (P := Second) ⟨fun _ _ => rfl, fun _ => by simp [Second, Trio]⟩ second_step
  have c := run (P := Third) ⟨fun _ _ => rfl, fun _ => by simp [Third, Trio]⟩ third_step
  simp only [one_mul, add_zero] at a b c
  rw [← blur_ahead (h := left) (drop fun t s => by cases t; exacts [.inr ⟨_, rfl⟩, .inl rfl, .inl rfl, .inl rfl]),
    ← blur_ahead (h := right) (drop fun t s => by cases t; exacts [.inr ⟨_, rfl⟩, .inl rfl, .inl rfl, .inl rfl])]
  rw [blur_ahead (h := tied) (drop fun t s => by cases t; exacts [.inr ⟨_, rfl⟩, .inl rfl, .inl rfl, .inl rfl])] at a
  rw [← blur_ahead (h := passed) (drop fun t s => by cases t; exacts [.inr ⟨_, rfl⟩, .inl rfl, .inl rfl, .inl rfl])] at b
  exact a.trans (b.trans c)

end MoulinTables.Two.Wire.Locks.Late
