import KeyMoves.Proof.StepsAll

/-! # Which acts change a part of a place, and where a new entry comes from -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st st' : State T} {x : Act T} {p q n m : ℕ}

/-- A part that the new form of place `p` keeps is kept at each place. -/
theorem put_keeps {α : Type} (f : Local T → α) {y : Local T} (h : f y = f (st.place p)) : f ((st.put p y).place q) = f (st.place q) := by
  rw [State.put_place]; split
  · subst q; exact h
  · rfl
theorem put_cases {P : Local T → Prop} {y : Local T} (h : P ((st.put p y).place q)) : (q = p ∧ P y) ∨ (q ≠ p ∧ P (st.place q)) := by
  rw [State.put_place] at h; split at h
  · exact .inl ⟨‹_›, h⟩
  · exact .inr ⟨‹_›, h⟩
theorem update_some {α β : Type} [DecidableEq α] {f : α → Option β} {a b : α} {v w} (h : update f a v b = some w) : (b = a ∧ v = some w) ∨ (b ≠ a ∧ f b = some w) := by
  rw [update_apply] at h; split at h
  · exact .inl ⟨‹_›, h⟩
  · exact .inr ⟨‹_›, h⟩
section
variable {ι β : Type} (f : Local T → ι → Option β) {y : Local T} {i j : ι} {b v : β} (h : f ((st.put p y).place q) i = some b)
include h
theorem put_same (e : f y = f (st.place p)) : f (st.place q) i = some b := (congrFun (put_keeps f e) i).symm.trans h
theorem put_less (e : ∀ i b, f y i = some b → f (st.place p) i = some b) : f (st.place q) i = some b := by
  rcases put_cases (P := fun z => f z i = some b) h with ⟨rfl, h'⟩ | ⟨-, h'⟩
  · exact e _ _ h'
  · exact h'
theorem put_clear (e : f y = fun _ => none) : f (st.place q) i = some b := put_less f h fun _ _ h' => by rw [e] at h'; cases h'
theorem put_drop [DecidableEq ι] (e : f y = update (f (st.place p)) j none) : f (st.place q) i = some b :=
  put_less f h fun _ _ h' => by rw [e] at h'; exact (update_some h').elim (fun x => nomatch x.2) (·.2)
theorem put_new [DecidableEq ι] (e : f y = update (f (st.place p)) j (some v)) : f (st.place q) i = some b ∨ (q = p ∧ i = j ∧ b = v) := by
  rcases put_cases (P := fun z => f z i = some b) h with ⟨rfl, h'⟩ | ⟨-, h'⟩
  · rw [e] at h'; rcases update_some h' with ⟨e', h'⟩ | ⟨-, h'⟩
    · exact .inr ⟨rfl, e', (Option.some.inj h').symm⟩
    · exact .inl h'
  · exact .inl h'
end

theorem Did.seat (h : Did D C k st x st') (q) : (st'.place q).seat = (st.place q).seat ∨ ∃ K j, x = .enter q K j ∧ (st.place q).seat = none ∧
    (st'.place q).seat = some (K, j) ∧ D.named q = false ∧ K.line j = some (q, q) ∧ (K.setting, K.epoch) = D.home q ∧ K.Admissible D := by
  cases h <;> first | exact .inl rfl | exact .inl (put_keeps (·.seat) rfl) | skip
  rename_i p K j a b c d e
  by_cases e : q = p
  · subst e; exact .inr ⟨K, j, rfl, b, by simp, a, c, d, ‹_›⟩
  · exact .inl (by rw [State.put_ne _ e])
theorem Did.gen (h : Did D C k st x st') (q) : (st'.place q).gen = (st.place q).gen ∨ ∃ G, x = .takeGenesis q ∧ (st.place q).gen = none ∧
    (st'.place q).gen = some G ∧ st.gens (D.home q).1 = some G ∧ D.named q = false ∧ G.profile = (D.home q).1.profile := by
  cases h <;> first | exact .inl rfl | exact .inl (put_keeps (·.gen) rfl) | skip
  case genesisFirst p G j v a b c d _ _ | genesisLater p G a b c d _ _ _ =>
    by_cases e : q = p
    · subst e; exact .inr ⟨G, rfl, c, by simp, a, b, d⟩
    · exact .inl (congrArg Local.gen (State.put_ne _ e))
theorem Did.gone (h : Did D C k st x st') (q) : (st'.place q).gone = (st.place q).gone ∨ ((∃ K R Q, x = .erase q K R Q) ∧ (st'.place q).gone = true) := by
  cases h <;> first | exact .inl rfl | exact .inl (put_keeps (·.gone) rfl) | skip
  case erase p K' R Q K j G _ _ _ _ _ =>
    by_cases e : q = p
    · subst e; exact .inr ⟨⟨_, _, _, rfl⟩, by simp⟩
    · exact .inl (congrArg Local.gone (State.put_ne _ e))
theorem put_le (f : Local T → ℕ) {y : Local T} (h : f (st.place p) ≤ f y) : f (st.place q) ≤ f ((st.put p y).place q) := by
  rw [State.put_place]; split
  · subst q; exact h
  · exact le_rfl
theorem Did.count (h : Did D C k st x st') (q) : (st.place q).count ≤ (st'.place q).count := by
  cases h <;> first | exact le_rfl | exact put_le (·.count) le_rfl | exact put_le (·.count) (Nat.le_succ _)
theorem Did.view (h : Did D C k st x st') (q) : (st.place q).view ≤ (st'.place q).view := by
  cases h <;> first | exact le_rfl | exact put_le (·.view) le_rfl | exact put_le (·.view) ‹_›

/-- The place takes an invitation, which starts the run `r`. -/
structure State.Starts (D : Design T) (st : State T) (p : Place) (r : Run T) : Prop where
  sits : st.Sits D p (r.invite.side r.me.new) r.me.index
  (me : r.me ∈ r.invite.invited) (sides : ∀ b, (r.invite.side b).Admissible D)
  lines : ∀ l ∈ r.invite.invited, ((r.invite.side l.new).line l.index).isSome
  loads : (st.place p).Loads r.invite r.me.new r.point
  run : r = (st.place p).fresh D p r.invite r.me r.point
/-- A run after a step is the run before, or it is new, or it comes from the run before by the act. -/
theorem Did.run_step (h : Did D C k st x st') {r' : Run T} (e : (st'.place q).runs m = some r') : (st.place q).runs m = some r' ∨
    (x = .invite q r'.invite r'.me.new ∧ m = (st.place q).count ∧ (st'.place q).count = m + 1 ∧ st.Starts D q r') ∨
    ∃ r, st.Live D q m r ∧ r.Next D st q m x r' := by
  cases h <;> first
    | exact .inl e
    | exact .inl (put_same Local.runs e rfl)
    | exact .inl (put_clear Local.runs e rfl)
    | exact .inl (put_drop Local.runs e rfl)
    | (rcases put_new Local.runs e rfl with e | ⟨rfl, rfl, rfl⟩ <;> first | exact .inl e | exact .inr (.inr ⟨_, ‹State.Live ..›, ‹Run.Next ..›⟩))
    | skip
  case invite p v new j point r a b c d f g run =>
    rcases put_new Local.runs e rfl with e | ⟨rfl, rfl, rfl⟩
    · exact .inl e
    · subst run; exact .inr (.inl ⟨rfl, rfl, by simp [Local.keep], a, b, fun | false => c | true => d, f, g, rfl⟩)
/-- A run that is gone and whose number is below the count stays gone. -/
theorem Did.run_none (h : Did D C k st x st') (e : (st.place q).runs m = none) (lt : m < (st.place q).count) : (st'.place q).runs m = none := by
  rcases e' : (st'.place q).runs m with _ | r'
  · rfl
  · rcases h.run_step e' with a | ⟨-, a, -⟩ | ⟨r, a, -⟩
    · rw [e] at a; cases a
    · omega
    · have := a.run; rw [e] at this; cases this

theorem Did.setups (h : Did D C k st x st') {su s} (e : (st'.place q).setups su = some s) : (st.place q).setups su = some s ∨
    (∃ n list r K kind I, x = .accept q n list ∧ st.Live D q n r ∧ r.step = 4 ∧ r.invite = .setup K kind I ∧ su = D.H (.su r.rid list) ∧
      s = r.written D K kind ∧ st'.past.accepted su r.me.index = some s) ∨
    ∃ kind L heard list K j s₀, x = .admit q kind L heard list ∧ st.Sits D q K j ∧ su = suOf D K kind L heard list ∧ (st.place q).setups su = some s₀ ∧
      s = { s₀ with admitted := true } ∧ (∀ l ∈ L, st.Signed D K l (.claim K l .accept su)) ∧ su ∈ st'.past.admitted := by
  cases h <;> first
    | exact .inl e
    | exact .inl (put_same Local.setups e rfl)
    | exact .inl (put_clear Local.setups e rfl)
    | exact .inl (put_drop Local.setups e rfl)
    | (rcases put_new Local.setups e rfl with e | ⟨rfl, rfl, rfl⟩ <;> first | exact .inl e | skip)
  case accept => exact .inr (.inl ⟨_, _, _, _, _, _, rfl, ‹_›, ‹_›, ‹_›, ‹_›, rfl, by simp⟩)
  case admit => exact .inr (.inr ⟨_, _, _, _, _, _, _, rfl, ‹_›, ‹_›, ‹_›, rfl, ‹_›, by simp⟩)
theorem Did.works (h : Did D C k st x st') {kid w} (e : (st'.place q).works kid = some w) : (st.place q).works kid = some w ∨
    ∃ K j G s Q, st.Member D q K j G ∧ st.Admits D q w.su s j ∧ (∀ l ∈ Q, st.Signed D K l (.claim K l .loaded kid)) ∧
      ((∃ R rest, x = .holdBare q R w.su w.shift rest Q ∧ kid = D.H (.bare (D.H (.genesis G)) K R w.su w.shift rest) ∧ w.use = .shift R ∧
        Q ⊆ s.L ∧ 2 * K.f + 1 ≤ #Q) ∨
       ∃ o : Order T, x = .holdPadded q o w.shift Q ∧ kid = D.H (.padded (D.H (.chain (D.H (.order o)) w.shift))) ∧ w.use = .mask (D.H (.order o)) ∧
         o.su = w.su ∧ o.gen = D.H (.genesis G) ∧ o.K = K ∧ s.kind ≠ .pairs ∧ Q ⊆ o.preparers.toFinset ∧ K.f + 1 ≤ #Q) := by
  cases h <;> first
    | exact .inl e
    | exact .inl (put_same Local.works e rfl)
    | exact .inl (put_clear Local.works e rfl)
    | exact .inl (put_less Local.works e fun _ _ e => (Option.filter_eq_some_iff.1 e).1)
    | (rcases put_new Local.works e rfl with e | ⟨rfl, rfl, rfl⟩ <;> first | exact .inl e | skip)
  case holdBare => exact .inr ⟨_, _, _, _, _, ‹_›, ‹_›, ‹_›, .inl ⟨_, _, rfl, ‹_›, rfl, ‹_›, ‹_›⟩⟩
  case holdPadded => exact .inr ⟨_, _, _, _, _, ‹_›, ‹_›, ‹_›, .inr ⟨_, rfl, ‹_›, rfl, rfl, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩⟩
theorem Did.loads (h : Did D C k st x st') {name l} (e : (st'.place q).loads name = some l) : (st.place q).loads name = some l ∨
    (x = .sendTerm q l.order ∧ name = D.H (.order l.order) ∧ l.last = none) ∨
    ∃ v l₀ own, x = .sendVerdict q name v ∧ (st.place q).loads name = some l₀ ∧ l₀.last = none ∧ l = { l₀ with last := some (D.H (.chain name v), own) } := by
  cases h <;> first
    | exact .inl e
    | exact .inl (put_same Local.loads e rfl)
    | exact .inl (put_clear Local.loads e rfl)
    | exact .inl (put_drop Local.loads e rfl)
    | exact .inl (put_less Local.loads e fun _ _ e => (Option.filter_eq_some_iff.1 e).1)
    | (rcases put_new Local.loads e rfl with e | ⟨rfl, rfl, rfl⟩ <;> first | exact .inl e | skip)
  case sendTerm => exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  case sendVerdict => exact .inr (.inr ⟨_, _, _, rfl, ‹_›, ‹_›, rfl⟩)

end KeyMoves
