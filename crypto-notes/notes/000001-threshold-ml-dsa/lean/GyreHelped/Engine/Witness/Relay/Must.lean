import GyreHelped.Engine.Witness.RunRounds
/-! # Every path of a program against the engine

Fix a table and one answer `O z` for each private oracle. `Must q s Φ` says that every path of the adversary's program `q` from the
state `s`, on the answers `O` and on all draws inside their supports, ends in a value and a state that meet `Φ`. Such a path exists
(`Must.does`), and every outcome of the game's run whose table of private oracles agrees with `O` is such a path (`Must.support`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Luck

variable {p : Setup} {L : Layer.LockField} {α β : Type}

/-- A program of the host with no outer calls. -/
abbrev Inner (p : Setup) (L : Layer.LockField) := Act p L Empty (fun _ => Unit)

/-- Every path of the host's program, on the answers `O` and on all draws inside their supports, ends in a value that meets `Φ`. -/
def Goes (O : Fix p L) : Inner p L α → (α → Prop) → Prop
  | .ret a, Φ => Φ a
  | .draw l k, Φ => ∀ x ∈ l.support, Goes O (k x) Φ
  | .ask (.inl e) _, _ => e.elim
  | .ask (.inr z) k, Φ => Goes O (k (O z)) Φ
/-- The value of the host's program on the answers `O`, with one value of the support for each draw. -/
def runOn (O : Fix p L) : Inner p L α → α
  | .ret a => a
  | .draw l k => runOn O (k l.support_nonempty.some)
  | .ask (.inl e) _ => e.elim
  | .ask (.inr z) k => runOn O (k (O z))

variable {O : Fix p L}
theorem Goes.mono {q : Inner p L α} {Φ Ψ : α → Prop} (h : Goes O q Φ) (i : ∀ a, Φ a → Ψ a) : Goes O q Ψ := by
  induction q with
  | ret a => exact i a h
  | draw l k ih => exact fun x hx => ih x (h x hx)
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _ h]
theorem goes_bind {q : Inner p L α} {f : α → Inner p L β} {Φ : β → Prop} :
    Goes O (q >>= f) Φ ↔ Goes O q fun a => Goes O (f a) Φ := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun x _ => ih x
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _]
theorem goes_pure {a : α} {Φ : α → Prop} : Goes O (pure a) Φ ↔ Φ a := Iff.rfl
theorem goes_map {q : Inner p L α} {f : α → β} {Φ : β → Prop} : Goes O (f <$> q) Φ ↔ Goes O q fun a => Φ (f a) :=
  goes_bind (f := fun a => pure (f a))
theorem goes_ask (z : Oracle p L) {Φ : z.Reply → Prop} : Goes O (ask z) Φ ↔ Φ (O z) := Iff.rfl
theorem goes_sample {l : PMF α} {Φ : α → Prop} : Goes O (sample l) Φ ↔ ∀ x ∈ l.support, Φ x := Iff.rfl
theorem Goes.bind_eq {q : Inner p L α} {a : α} (h : Goes O q (· = a)) {f : α → Inner p L β} {Φ : β → Prop}
    (h' : Goes O (f a) Φ) : Goes O (q >>= f) Φ := goes_bind.2 (h.mono fun _ e => e ▸ h')
theorem goes_each {n : ℕ} {f : Fin n → Inner p L α} {v : Fin n → α} (h : ∀ i, Goes O (f i) (· = v i)) :
    Goes O (each n f) (· = v) := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih => exact (h 0).bind_eq ((ih (v := fun i => v i.succ) fun i => h i.succ).bind_eq (Fin.cons_self_tail v))
theorem Goes.run {q : Inner p L α} {Φ : α → Prop} (h : Goes O q Φ) : Φ (runOn O q) := by
  induction q with
  | ret a => exact h
  | draw l k ih => exact ih _ (h _ l.support_nonempty.some_mem)
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _ h]
theorem Goes.can {q : Inner p L α} {Φ : α → Prop} (h : Goes O q Φ) : Goes O q fun a => Φ a ∧ Can O q a := by
  induction q with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun x hx => (ih x (h x hx)).mono fun a ha => ⟨ha.1, x, hx, ha.2⟩
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _ h]

theorem tab_keeps (q : Inner p L α) {T : Tab p L} {r : α × Tab p L} (hr : r ∈ (lawWith tabHost q T).support) :
    ∀ z v, T z = some v → r.2 z = some v := by
  refine lawWith_inv (Inv := fun T' => ∀ z v, T z = some v → T' z = some v) (fun x T' hT y hy z v hz => ?_) q (fun _ _ h => h) r hr
  rcases x with e | x
  · exact e.elim
  · cases hx : T' x with
    | some w => simp only [tabHost, hx, PMF.mem_support_pure_iff] at hy; rw [hy]; exact hT z v hz
    | none =>
      simp only [tabHost, hx] at hy
      obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      have : z ≠ x := fun e => by subst e; rw [hT z v hz] at hx; cases hx
      exact (update_of_ne this _ _).trans (hT z v hz)
theorem Goes.support {q : Inner p L α} {Φ : α → Prop} (h : Goes O q Φ) {T : Tab p L} {r : α × Tab p L}
    (hr : r ∈ (lawWith tabHost q T).support) (hO : Agrees O r.2) : Φ r.1 := by
  induction q generalizing T with
  | ret a => rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih => obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih x (h x hx) hr
  | ask z k ih =>
    rcases z with e | z
    · exact e.elim
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have hz : y.2 z = some y.1 := by
      cases hx : T z with
      | some w => simp only [tabHost, hx, PMF.mem_support_pure_iff] at hy; rw [hy]; exact hx
      | none =>
        simp only [tabHost, hx] at hy
        obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        exact update_self z _ T
    have e : y.1 = O z := hO z _ (tab_keeps _ hr z _ hz)
    exact ih y.1 (e ▸ h) hr

variable (O) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
/-- Every path of the adversary's program from the state, on the answers `O` and on all draws inside their supports, ends in a value
and a state that meet `Φ`. -/
def Must : Prg p L α → State p L → (α → State p L → Prop) → Prop
  | .ret a, s, Φ => Φ a s
  | .draw l k, s, Φ => ∀ x ∈ l.support, Must (k x) s Φ
  | .ask mv k, s, Φ => Goes O (answer H E sl ω mv s) fun y => Must (k y.1) y.2 Φ
variable {O H E sl ω}

theorem Must.mono {q : Prg p L α} {s : State p L} {Φ Ψ : α → State p L → Prop} (h : Must O H E sl ω q s Φ)
    (i : ∀ a s', Φ a s' → Ψ a s') : Must O H E sl ω q s Ψ := by
  induction q generalizing s with
  | ret a => exact i a s h
  | draw l k ih => exact fun x hx => ih x (h x hx)
  | ask mv k ih => exact Goes.mono h fun y hy => ih _ hy
theorem must_bind {q : Prg p L α} {f : α → Prg p L β} {s : State p L} {Φ : β → State p L → Prop} :
    Must O H E sl ω (q >>= f) s Φ ↔ Must O H E sl ω q s fun a s' => Must O H E sl ω (f a) s' Φ := by
  induction q generalizing s with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun x _ => ih x
  | ask mv k ih => exact ⟨fun h => Goes.mono h fun y hy => (ih _).1 hy, fun h => Goes.mono h fun y hy => (ih _).2 hy⟩
theorem Must.bind {q : Prg p L α} {f : α → Prg p L β} {s : State p L} {Ψ : α → State p L → Prop} {Φ : β → State p L → Prop}
    (h : Must O H E sl ω q s Ψ) (h' : ∀ a s', Ψ a s' → Must O H E sl ω (f a) s' Φ) : Must O H E sl ω (q >>= f) s Φ :=
  must_bind.2 (h.mono h')
theorem must_pure {a : α} {s : State p L} {Φ : α → State p L → Prop} : Must O H E sl ω (pure a) s Φ ↔ Φ a s := Iff.rfl
theorem must_move {mv : Move p L} {s : State p L} {Φ : mv.Reply → State p L → Prop} :
    Must O H E sl ω (move mv) s Φ ↔ Goes O (answer H E sl ω mv s) fun y => Φ y.1 y.2 := Iff.rfl

/-- A loop, with an invariant `I` on states and, for each pass, a fact `Q` on its value that later passes keep. -/
theorem must_each {n : ℕ} {f : Fin n → Prg p L α} (I : ℕ → State p L → Prop) (Q : Fin n → α → State p L → Prop)
    (h : ∀ (i : Fin n) s, I i s → Must O H E sl ω (f i) s fun a s' => I (i + 1) s' ∧ Q i a s' ∧
      ∀ j < i, ∀ b, Q j b s → Q j b s') {s : State p L} (hs : I 0 s) :
    Must O H E sl ω (each n f) s fun v s' => I n s' ∧ ∀ i, Q i (v i) s' := by
  suffices ∀ (P : State p L → Prop), (∀ (i : Fin n) s, I i s → Must O H E sl ω (f i) s fun a s' => I (i + 1) s' ∧ Q i a s' ∧
      (∀ j < i, ∀ b, Q j b s → Q j b s') ∧ (P s → P s')) → P s →
      Must O H E sl ω (each n f) s fun v s' => I n s' ∧ (∀ i, Q i (v i) s') ∧ P s' from
    (this (fun _ => True) (fun i s hi => (h i s hi).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2, id⟩) trivial).mono
      fun _ _ h => ⟨h.1, h.2.1⟩
  clear h
  induction n generalizing I s with
  | zero => exact fun P _ hP => ⟨hs, fun i => i.elim0, hP⟩
  | succ n ih =>
    intro P h hP
    refine (h 0 s hs).bind fun a s₁ ⟨h1, h2, _, h4⟩ => ?_
    refine (ih (f := fun i => f i.succ) (fun m => I (m + 1)) (fun i => Q i.succ) h1 (fun s => Q 0 a s ∧ P s)
      (fun i s hi => (h i.succ s hi).mono fun b s' ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, fun j hj => a3 j.succ (Fin.succ_lt_succ_iff.2 hj),
        fun ⟨c1, c2⟩ => ⟨a3 0 (Fin.succ_pos i) a c1, a4 c2⟩⟩) ⟨h2, h4 hP⟩).bind fun v s₂ ⟨b1, b2, b3, b4⟩ => ?_
    exact ⟨b1, Fin.cons b3 b2, b4⟩
/-- A loop whose values are known. -/
theorem must_each_eq {n : ℕ} {f : Fin n → Prg p L α} {v : Fin n → α} (I : ℕ → State p L → Prop)
    (h : ∀ (i : Fin n) s, I i s → Must O H E sl ω (f i) s fun a s' => a = v i ∧ I (i + 1) s') {s : State p L} (hs : I 0 s) :
    Must O H E sl ω (each n f) s fun w s' => w = v ∧ I n s' :=
  (must_each I (fun i a _ => a = v i) (fun i s hi => (h i s hi).mono fun _ _ h => ⟨h.2, h.1, fun _ _ _ => id⟩) hs).mono
    fun _ _ h => ⟨funext h.2, h.1⟩

theorem Must.with_does {q : Prg p L α} {s : State p L} {Φ : α → State p L → Prop} (h : Must O H E sl ω q s Φ) :
    Must O H E sl ω q s fun a s' => Φ a s' ∧ Does O H E sl ω q s a s' := by
  induction q generalizing s with
  | ret a => exact ⟨h, rfl, rfl⟩
  | draw l k ih => exact fun x hx => (ih x (h x hx)).mono fun a s' ha => ⟨ha.1, x, hx, ha.2⟩
  | ask mv k ih => exact (Goes.can h).mono fun y hy => (ih _ hy.1).mono fun a s' ha => ⟨ha.1, y.1, y.2, hy.2, ha.2⟩
/-- The states at the ends of the paths are reached from the first. -/
theorem Must.later {q : Prg p L α} {s : State p L} {Φ : α → State p L → Prop} (h : Must O H E sl ω q s Φ) :
    Must O H E sl ω q s fun a s' => Φ a s' ∧ Later H E sl ω s s' := h.with_does.mono fun _ _ h => ⟨h.1, h.2.later⟩
theorem Must.some {q : Prg p L α} {s : State p L} {Φ : α → State p L → Prop} (h : Must O H E sl ω q s Φ) : ∃ a s', Φ a s' := by
  induction q generalizing s with
  | ret a => exact ⟨a, s, h⟩
  | draw l k ih => exact ih _ (h _ l.support_nonempty.some_mem)
  | ask mv k ih => exact ih _ (Goes.run h)
/-- **A path exists.** -/
theorem Must.does {q : Prg p L α} {s : State p L} {Φ : α → State p L → Prop} (h : Must O H E sl ω q s Φ) :
    ∃ a s', Φ a s' ∧ Does O H E sl ω q s a s' := h.with_does.some
/-- **The run is a path.** An outcome of the run whose table of private oracles agrees with `O` meets `Φ`. -/
theorem Must.support {q : Prg p L α} {s : State p L} {Φ : α → State p L → Prop} (h : Must O H E sl ω q s Φ) {T : Tab p L}
    {r : α × State p L × Tab p L} (hr : r ∈ (lawWith (host H E sl ω) q (s, T)).support) (hO : Agrees O r.2.2) : Φ r.1 r.2.1 := by
  induction q generalizing s T with
  | ret a => rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih => obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih x (h x hx) hr
  | ask mv k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    have keep : ∀ z v, x.2 z = .some v → r.2.2 z = .some v :=
      lawWith_inv (Inv := fun st : State p L × Tab p L => ∀ z v, x.2 z = .some v → st.2 z = .some v)
        (fun mv st hT y hy z v hz => by
          obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
          exact tab_keeps _ hw z v (hT z v hz)) _ (fun _ _ h => h) r hr
    exact ih _ (Goes.support h hx fun z v hz => hO z v (keep z v hz)) hr
end GyreHelped.Engine.Witness
