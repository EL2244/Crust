import KeyMoves.Proof.ShiftValues

/-! # Tools to compare two runs of code, and how a shift passes through the parts of a state -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {α α' β β' : Type}

/-- On `t'` the code `c'` gives the image under `f` of what `c` gives on `t`, where `A` may be used once `c` is known to succeed. -/
def Moves (t t' : Pos T → Val T) (A : Prop) (f : α → α') (c : Code T α) (c' : Code T α') : Prop :=
  ((val t c).isSome = true → A) → val t' c' = (val t c).map f
namespace Moves
variable {t t' : Pos T → Val T} {A : Prop} {g : β → β'}
theorem bind {f : α → α'} {c : Code T α} {c' : Code T α'} {k : α → Code T β} {k' : α' → Code T β'} (h : val t' c' = (val t c).map f)
    (h' : ∀ a, val t c = some a → Moves t t' A g (k a) (k' (f a))) : Moves t t' A g (c >>= k) (c' >>= k') := by
  intro hA
  rw [val_bind] at hA; rw [val_bind, val_bind, h]
  rcases e : val t c with _ | a
  · rfl
  · rw [e] at hA; exact h' a e hA
theorem same {c c' : Code T α} {k : α → Code T β} {k' : α → Code T β'} (h : val t' c' = val t c)
    (h' : ∀ a, val t c = some a → Moves t t' A g (k a) (k' a)) : Moves t t' A g (c >>= k) (c' >>= k') :=
  bind (f := id) (by rw [h, Option.map_id, id]) h'
theorem get {c : Code T α} {c' : Code T α'} {k : α → Code T β} {k' : α' → Code T β'} {a a'} (h : val t c = some a) (h₁ : val t' c' = some a')
    (h' : Moves t t' A g (k a) (k' a')) : Moves t t' A g (c >>= k) (c' >>= k') :=
  bind (f := fun _ => a') (by rw [h, h₁]; rfl) fun _ e => by rw [h] at e; cases e; exact h'
theorem guard {p p' : Prop} [Decidable p] [Decidable p'] {k : Unit → Code T β} {k' : Unit → Code T β'} (e : p' ↔ p) (h : p → Moves t t' A g (k ()) (k' ())) :
    Moves t t' A g (guard p >>= k) (guard p' >>= k') :=
  same (by simp only [val_guard, e]) fun _ e => h (by by_contra n; simp [n] at e)
theorem pure {a : β} {a' : β'} (h : A → a' = g a) : Moves t t' A g (pure a) (pure a') := fun hA => by rw [h (hA rfl)]; rfl
theorem failure : Moves t t' A g failure failure := fun _ => rfl
theorem refuse {k : α → Code T β} {k' : α' → Code T β'} : Moves t t' A g (Alternative.failure >>= k) (Alternative.failure >>= k') := fun _ => rfl
theorem ite {p p' : Prop} [Decidable p] [Decidable p'] {c d : Code T β} {c' d' : Code T β'} (e : p' ↔ p) (h : p → Moves t t' A g c c')
    (h' : ¬ p → Moves t t' A g d d') : Moves t t' A g (if p then c else d) (if p' then c' else d') := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (e.2 hp)]; exact h hp
  · rw [if_neg hp, if_neg (mt e.1 hp)]; exact h' hp
theorem out {c : Code T β} {c' : Code T β'} (h : Moves t t' True g c c') : val t' c' = (val t c).map g := h fun _ => trivial
end Moves

theorem update_map {X Y Z : Type} [DecidableEq X] (f : X → Option Y) (g : X → Y → Z) (a : X) (v : Option Y) :
    (fun n => (update f a v n).map (g n)) = update (fun n => (f n).map (g n)) a (v.map (g a)) := by
  funext n; by_cases e : n = a
  · subst e; simp
  · simp [e]
theorem filter_map_opt {X Y : Type} (o : Option X) (g : X → Y) (p : Y → Bool) : (o.map g).filter p = (o.filter fun x => p (g x)).map g := by
  cases o <;> simp [Option.filter]
theorem lookup_map_snd {X Y Z : Type} [DecidableEq X] (l : List (X × Y)) (g : X → Y → Z) (a : X) :
    (l.map fun y => (y.1, g y.1 y.2)).lookup a = (l.lookup a).map (g a) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases e : a = b.1
    · subst e; simp [List.lookup]
    · simp [List.lookup, beq_false_of_ne e, ih]

variable {D : Design T} {σ : Shift T} {st : State T} {t t' : Pos T → Val T}
theorem State.shift_place (p : ℕ) : (st.shift σ).place p = (st.place p).shift σ p := rfl
theorem State.put_shift (p : ℕ) (x : Local T) : (st.put p x).shift σ = (st.shift σ).put p (x.shift σ p) := by
  simp only [State.put, State.shift]; congr 1; funext q; by_cases e : q = p
  · subst e; simp
  · simp [e]
theorem State.putRun_shift (p n : ℕ) (r : Option (Run T)) : (st.putRun p n r).shift σ = (st.shift σ).putRun p n (r.map (·.shift σ p n)) := by
  simp only [State.putRun, State.put_shift, State.shift_place, Local.shift, update_map]
theorem State.put_eq {p : ℕ} {x x' : Local T} (h : x.shift σ p = x') : (st.put p x).shift σ = (st.shift σ).put p x' := h ▸ State.put_shift p x
theorem State.putRun_eq {p n : ℕ} {r r' : Run T} (h : r.shift σ p n = r') : (st.putRun p n (some r)).shift σ = (st.shift σ).putRun p n (some r') :=
  h ▸ State.putRun_shift p n (some r)
theorem State.putRun_none (p n : ℕ) : (st.putRun p n none).shift σ = (st.shift σ).putRun p n none := State.putRun_shift p n none
theorem State.sign_shift (p ws) : (st.sign D p ws).shift σ = (st.shift σ).sign D p ws := rfl
theorem State.tag_shift (xs) : (st.tag D xs).shift σ = (st.shift σ).tag D xs := rfl
theorem State.wrap_shift (ws) : (st.wrap ws).shift σ = (st.shift σ).wrap ws := rfl
theorem State.show_shift (ks) : (st.show ks).shift σ = (st.shift σ).show ks := rfl
theorem State.past_shift {s s' : State T} {h : History T} (e : s.shift σ = s') : ({ s with past := h } : State T).shift σ = { s' with past := h } := e ▸ rfl
theorem Local.shift_lookup (x : Local T) (p : ℕ) (R : T.Name) : (x.shift σ p).rows.lookup R = (x.rows.lookup R).map (·.shift σ p R) :=
  lookup_map_snd x.rows (fun R y => y.shift σ p R) R

theorem seat_shift (p : ℕ) : val t' ((st.shift σ).seat D p) = val t (st.seat D p) := by simp only [State.seat, val_bind, val_guard, val_some?]; rfl
theorem seat_of {p K j} (h : val t (st.seat D p) = some (K, j)) : (st.place p).seat = some (K, j) := by
  simp only [State.seat, val_bind, val_guard, val_some?] at h; split at h <;> simp_all
theorem member_shift (p : ℕ) : val t' ((st.shift σ).member D p) = val t (st.member D p) := by
  simp only [State.member, val_bind, val_some?, val_pure, seat_shift (t := t)]; rfl
theorem member_of {p K j G} (h : val t (st.member D p) = some (K, j, G)) : (st.place p).seat = some (K, j) ∧ (st.place p).gen = some G := by
  simp only [State.member, val_bind, val_some?, val_pure, Option.bind_eq_some_iff] at h
  obtain ⟨⟨K, j⟩, h, G, h', e⟩ := h
  cases e; exact ⟨seat_of h, h'⟩
theorem admitted_shift (p : ℕ) (su) : val t' ((st.shift σ).admitted D p su) = val t (st.admitted D p su) := by
  simp only [State.admitted, val_bind, val_some?, val_pure, val_guard, seat_shift (t := t)]; rfl
theorem admitted_of {p su s j y} (h : val t (st.admitted D p su) = some (s, j, y)) :
    (∃ K, (st.place p).seat = some (K, j)) ∧ (st.place p).setups su = some s ∧ s.admitted = true ∧ y = D.forest s.K s.kind s.L := by
  simp only [State.admitted, val_bind, val_some?, val_pure, val_guard, Option.bind_eq_some_iff] at h
  obtain ⟨⟨K, j⟩, h, s, h', _, h'', e⟩ := h
  cases e; exact ⟨⟨K, seat_of h⟩, h', by simpa using h'', rfl⟩
theorem seed_shift (p : ℕ) (su U) : val t' ((st.shift σ).seed D p su U) = val t (st.seed D p su U) := by
  simp only [State.seed, val_bind, val_pure, val_guard, admitted_shift (t := t)]
theorem seed_of {p su U s y} (h : val t (st.seed D p su U) = some (s, y)) :
    (st.place p).setups su = some s ∧ s.admitted = true ∧ y = D.forest s.K s.kind s.L := by
  simp only [State.seed, val_bind, val_pure, val_guard, Option.bind_eq_some_iff] at h
  obtain ⟨⟨s, j, y⟩, h, _, _, e⟩ := h
  cases e; exact (admitted_of h).2
theorem run_shift (p n s : ℕ) : val t' ((st.shift σ).run D p n s) = (val t (st.run D p n s)).map (·.shift σ p n) :=
  Moves.out <| .same (seat_shift p) fun _ _ => .bind (f := (·.shift σ p n)) rfl fun _ _ => .guard .rfl fun _ => .pure fun _ => rfl
theorem run_of {p n s r} (h : val t (st.run D p n s) = some r) : (st.place p).runs n = some r ∧ r.step = s := by
  simp only [State.run, val_bind, val_some?, val_pure, val_guard, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, r, h', _, h'', e⟩ := h
  cases e; exact ⟨h', by simpa using h''⟩
theorem setupRun_shift (p n s : ℕ) : val t' ((st.shift σ).setupRun D p n s) = (val t (st.setupRun D p n s)).map fun y => (y.1.shift σ p n, y.2) :=
  Moves.out <| .bind (run_shift p n s) fun r _ => by
    rcases r with ⟨_ | _⟩
    exacts [.pure fun _ => rfl, .failure]
theorem setupRun_of {p n s r y} (h : val t (st.setupRun D p n s) = some (r, y)) : (st.place p).runs n = some r ∧ r.step = s := by
  simp only [State.setupRun, val_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, h, e⟩ := h
  split at e <;> simp at e
  exact e.1 ▸ run_of h
theorem rowsRun_shift (p n s : ℕ) : val t' ((st.shift σ).rowsRun D p n s) = (val t (st.rowsRun D p n s)).map fun y => (y.1.shift σ p n, y.2) :=
  Moves.out <| .bind (run_shift p n s) fun r _ => by
    rcases r with ⟨_ | _⟩
    exacts [.failure, .pure fun _ => rfl]
theorem rowsRun_of {p n s r old new} (h : val t (st.rowsRun D p n s) = some (r, old, new)) :
    (st.place p).runs n = some r ∧ r.step = s ∧ ∃ S R S' ticket, r.invite = .rows old S R new S' ticket := by
  simp only [State.rowsRun, val_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, h, e⟩ := h
  split at e <;> simp at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨(run_of h).1, (run_of h).2, _, _, _, _, ‹_›⟩
/-- The same for steps, whose values stay and whose states move. -/
abbrev Moved (σ : Shift T) (t t' : Pos T → Val T) (A : Prop) (c c' : Step T) : Prop := Moves t t' A (fun r => (r.1, r.2.shift σ)) c c'
theorem Moves.done {A : Prop} {o o' : List (Val T)} {s s' : State T} (h : A → o' = o) (h' : A → s.shift σ = s') :
    Moved σ t t' A (Pure.pure (o, s)) (Pure.pure (o', s')) := .pure fun hA => Prod.ext (h hA) (h' hA).symm
/-- Below step 4 the mask and the share stand still, and from it on they move. -/
theorem Run.shift_low {r : Run T} {p n : ℕ} (h : r.step < 4) : r.shift σ p n =
    { r with point := r.point + σ.point p n, row := r.row.mapIdx fun h c => c + σ.row p n h } := by simp only [Run.shift, if_neg (not_le.2 h)]
theorem Run.shift_high {r : Run T} {p n : ℕ} (h : 4 ≤ r.step) : r.shift σ p n = { r with
    point := r.point + σ.point p n, mask := r.mask + σ.mask p n, share := r.share + σ.share p n, row := r.row.mapIdx fun h c => c + σ.row p n h } := by
  simp only [Run.shift, if_pos h]

end KeyMoves
