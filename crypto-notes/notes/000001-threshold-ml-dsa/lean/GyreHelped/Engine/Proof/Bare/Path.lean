import GyreHelped.Engine.Statement.Bare
import Common.Tools.Calls
import Common.Tools.Law
/-! # Places in a program, counts of calls, and the reduction's bounds

A run under a host is the run up to the first stopping ask and then the run on from that place (`serve_upTo`). A place is
the end or an ask (`rest_shape`), and a run up to the first stopping ask ends at the end or at such an ask (`upTo_stops`). The
calls made before the place and the calls left after it add up to at most the program's (`upTo_budget`), so the entries of
`G` that `toLayer` draws before the keys and the calls left after them are at most the forger's calls of `G`. `toLayer` keeps
the forger's bounds (`bounded`). -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField KeyShare oracleAt W)

/-! ## Leaves -/

section Leaves
variable {Q α β : Type} {R : Q → Type}

/-- A property of the leaves passes through a bind. -/
theorem leaves_seq {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p.bind f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)

/-- Every leaf has a property that every value has. -/
theorem leaves_all {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
end Leaves

/-! ## Places -/

section Path
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ : Type} (stop : Q → Bool)
  (h : (x : Q) → σ → Prog Q' R' (R x × σ))

/-- At a stopping ask the run up to the first such ask ends. -/
theorem upTo_ask_stop {x : Q} (hx : stop x = true) (k : R x → Prog Q R α) (s : σ) :
    upTo stop h (.ask x k) s = .ret (.inl (), s) := by
  simp only [upTo, hx, if_true]

/-- At any other ask it takes the host's answer and goes on. -/
theorem upTo_ask_pass {x : Q} (hx : stop x = false) (k : R x → Prog Q R α) (s : σ) :
    upTo stop h (.ask x k) s =
      (h x s).bind fun r => (upTo stop h (k r.1) r.2).bind fun w => .ret (.inr ⟨r.1, w.1⟩, w.2) := by
  simp only [upTo, hx, Bool.false_eq_true, if_false]

/-- **A run is the run up to the first stopping ask, then the run on from that place.** -/
theorem serve_upTo (p : Prog Q R α) (s : σ) :
    p.serve h s = (upTo stop h p s).bind fun w => (Path.rest p w.1).serve h w.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih =>
    refine congrArg (Prog.draw l) (funext fun b => ?_)
    show (k b).serve h s = ((upTo stop h (k b) s).bind _).bind _
    rw [Law.bind_assoc, ih b s]
    rfl
  | ask x k ih =>
    cases hx : stop x with
    | true => rw [upTo_ask_stop stop h hx]; rfl
    | false =>
      rw [upTo_ask_pass stop h hx, Law.bind_assoc]
      show (h x s).bind (fun r => (k r.1).serve h r.2) = _
      refine congrArg (h x s).bind (funext fun r => ?_)
      rw [Law.bind_assoc, ih r.1 r.2]
      rfl

/-- If a host on embedded states answers every ask that does not stop as a second host does, then the runs up to the first
stopping ask agree through the embedding. -/
theorem upTo_embed {τ : Type} (h' : (x : Q) → τ → Prog Q' R' (R x × τ)) (e : τ → σ)
    (hh : ∀ x t, stop x = false → h x (e t) = (fun r => (r.1, e r.2)) <$> h' x t) (p : Prog Q R α) (t : τ) :
    upTo stop h p (e t) = (fun w => (w.1, e w.2)) <$> upTo stop h' p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih =>
    refine congrArg (Prog.draw l) (funext fun b => ?_)
    show (upTo stop h (k b) (e t)).bind _ = ((upTo stop h' (k b) t).bind _).bind _
    rw [ih b t, Law.map_bind, Law.bind_assoc]
    rfl
  | ask x k ih =>
    cases hx : stop x with
    | true => rw [upTo_ask_stop stop h hx, upTo_ask_stop stop h' hx]; rfl
    | false =>
      rw [upTo_ask_pass stop h hx, upTo_ask_pass stop h' hx, hh x t hx, Law.map_bind, Law.map_eq, Law.bind_assoc]
      refine congrArg (h' x t).bind (funext fun r => ?_)
      show (upTo stop h (k r.1) (e r.2)).bind _ = _
      rw [ih r.1 r.2, Law.map_bind, Law.bind_assoc]
      rfl

/-- A place is the end of the program, or an ask. -/
theorem rest_shape (p : Prog Q R α) (w : Path p) :
    (∃ a, Path.rest p w = .ret a ∧ Path.ask p w = none) ∨ ∃ x k, Path.rest p w = .ask x k ∧ Path.ask p w = some x := by
  induction p with
  | ret a => exact .inl ⟨a, rfl, rfl⟩
  | draw l k ih => obtain ⟨b, w⟩ := w; exact ih b w
  | ask x k ih =>
    rcases w with _ | ⟨r, w⟩
    · exact .inr ⟨x, k, rfl, rfl⟩
    · exact ih r w

/-- The run up to the first stopping ask ends at the end of the program or at a stopping ask. -/
theorem upTo_stops (p : Prog Q R α) (s : σ) :
    Leaves (fun w : Path p × σ => ∀ x, Path.ask p w.1 = some x → stop x = true) (upTo stop h p s) := by
  induction p generalizing s with
  | ret a => exact fun x e => nomatch e
  | draw l k ih => exact fun b => leaves_seq (ih b s) fun w hw => hw
  | ask x k ih =>
    cases hx : stop x with
    | true =>
      rw [upTo_ask_stop stop h hx]
      intro y e
      cases e
      exact hx
    | false =>
      rw [upTo_ask_pass stop h hx]
      exact leaves_seq (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun r _ =>
        leaves_seq (ih r.1 r.2) fun w hw => hw

variable {o : Q → Bool}

/-- The program on from a place makes no more calls than the whole. -/
theorem calls_rest {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) (w : Path p) : (Path.rest p w).Calls o m := by
  induction p generalizing m with
  | ret a => trivial
  | draw l k ih => obtain ⟨b, w⟩ := w; exact ih b (hp b) w
  | ask x k ih =>
    rcases w with _ | ⟨r, w⟩
    · exact hp
    · exact (ih r (hp.2 r) w).mono (Nat.sub_le _ _)

/-- **The calls before a place and after it.** Let each answer of the host to an ask that does not stop raise a size of its
state by at most one, and only at a marked ask. Then at the place that the run up to the first stopping ask reaches, the
size and the marked calls left add up to at most the size at the start and the program's marked calls. -/
theorem upTo_budget (sz : σ → ℕ∞)
    (hh : ∀ x s, stop x = false → Leaves (fun r : R x × σ => sz r.2 ≤ sz s + (o x).toNat) (h x s))
    {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) (s : σ) :
    Leaves (fun w : Path p × σ => ∃ m' : ℕ, (Path.rest p w.1).Calls o m' ∧ sz w.2 + m' ≤ sz s + m) (upTo stop h p s) := by
  induction p generalizing m s with
  | ret a => exact ⟨m, trivial, le_rfl⟩
  | draw l k ih => exact fun b => leaves_seq (ih b (hp b) s) fun w hw => hw
  | ask x k ih =>
    cases hx : stop x with
    | true => rw [upTo_ask_stop stop h hx]; exact ⟨m, hp, le_rfl⟩
    | false =>
      rw [upTo_ask_pass stop h hx]
      refine leaves_seq (hh x s hx) fun r hr => leaves_seq (ih r.1 (hp.2 r.1) r.2) fun w hw => ?_
      obtain ⟨m', h1, h2⟩ := hw
      refine ⟨m', h1, h2.trans ?_⟩
      calc sz r.2 + ((m - (o x).toNat : ℕ) : ℕ∞) ≤ sz s + (o x).toNat + ((m - (o x).toNat : ℕ) : ℕ∞) := by gcongr
        _ = sz s + m := by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]
end Path

/-! ## The table of `G` before the keys -/

section Early
variable {ν : Type} (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ}

/-- A call of `G` adds at most one entry to a table. -/
theorem oracleAt_size {Q K : Type} {R : Q → Type} (tab : K → Option (Fin 640 → Fq)) (k : K) :
    Leaves (fun r : (Fin 640 → Fq) × (K → Option (Fin 640 → Fq)) =>
      {k | r.2 k ≠ none}.encard ≤ {k | tab k ≠ none}.encard + 1) (oracleAt (Q := Q) (R := R) tab k) := by
  unfold oracleAt
  split
  · exact le_self_add
  · intro v
    refine (Set.encard_le_encard (t := insert k {k | tab k ≠ none}) fun k' hk' => ?_).trans (Set.encard_insert_le _ _)
    by_cases e : k' = k
    · exact .inl e
    · exact .inr (by simpa [update_of_ne e] using hk')

/-- Before the keys, each answer adds at most one entry to `toLayer`'s table, and only at a call of `G`. -/
theorem early_size (x : (W H expandA).Q ⊕ Ask ν L N) (tab : Table ν L N) :
    Leaves (fun r : Two (W H expandA).R Ask.Reply x × Table ν L N => {k | r.2 k ≠ none}.encard ≤
      {k | tab k ≠ none}.encard + ((Sum.elim (fun _ => false) Ask.isOracle x : Bool).toNat : ℕ))
      (early H expandA L x tab) := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | oracle d j g => exact oracleAt_size tab (d, j, g)
  | _ => exact le_self_add

/-- **The entries before the keys and the calls of `G` after them** are at most the forger's calls of `G`. -/
theorem early_budget {α : Type} {p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) α} {m : ℕ}
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isOracle) m) :
    Leaves (fun w : Path p × Table ν L N => ∃ m' : ℕ, (Path.rest p w.1).Calls (Sum.elim (fun _ => false) Ask.isOracle) m' ∧
      {k | w.2 k ≠ none}.encard + m' ≤ m) (upTo (isKeys H expandA L) (early H expandA L) p fun _ => none) := by
  have e := upTo_budget (isKeys H expandA L) (early H expandA L) (fun tab : Table ν L N => {k | tab k ≠ none}.encard)
    (fun x tab _ => early_size H expandA L x tab) hp fun _ => none
  simpa using e
end Early

/-! ## The reduction keeps the bounds -/

section Bounds
variable {ν : Type} (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ}

/-- A call of `G` from a table calls nothing. -/
theorem calls_oracleAt {Q K : Type} {R : Q → Type} (o : Q → Bool) (tab : K → Option (Fin 640 → Fq)) (k : K) (m : ℕ) :
    (oracleAt (Q := Q) (R := R) tab k).Calls o m := by
  unfold oracleAt
  split
  · trivial
  · exact fun _ => trivial

/-- Each answer of `late` makes at most one marked call of the signing layer, and only for a marked ask, when the marks of
the two layers agree on the asks that it passes on. -/
theorem late_calls (pk : (Rho × Mat) × Vec 6 Fq) (C : Finset (Fin N)) (held : Fin N → Option (KeyShare L N))
    (o : Ask ν L N → Bool) (o' : Layer.Ask L N → Bool)
    (h0 : ∀ name d S named coord, o' (.handoff d S named coord) = o (.handoff name d S named coord))
    (h1 : ∀ name n j msg, o' (.round1 n j msg) = o (.round1 name j msg))
    (h2 : ∀ name n j e, o' (.round2 n j e) = o (.round2 name j e))
    (h3 : ∀ name n j psi psi', o' (.round3 n j psi psi') = o (.round3 name j psi psi'))
    (h4 : ∀ name n rest j g, o' (.oracle (n, rest) j g) = o (.oracle (name, rest) j g))
    (x : (W H expandA).Q ⊕ Ask ν L N) (st : Late ν L N) :
    (late H expandA L pk C held x st).Calls (Sum.elim (fun _ => false) o') (1 * (Sum.elim (fun _ => false) o x : Bool).toNat) := by
  rw [one_mul]
  rcases x with y | x
  · exact y.elim
  cases x with
  | keys K => trivial
  | handoff name d S named coord =>
    simp only [late]
    split
    · trivial
    · exact ⟨(congrArg Bool.toNat (h0 name d S named coord)).le, fun _ => trivial⟩
  | round1 name j msg =>
    simp only [late]
    split
    · trivial
    · exact ⟨(congrArg Bool.toNat (h1 name _ j msg)).le, fun _ => trivial⟩
  | round2 name j e =>
    simp only [late]
    split
    · trivial
    · refine (Prog.Calls.call _).bind_le (b := 0) (fun v => ?_) (congrArg Bool.toNat (h2 name _ j e)).le
      split <;> exact trivial
  | round3 name j psi psi' =>
    simp only [late]
    split
    · trivial
    · refine (Prog.Calls.call _).bind_le (b := 0) (fun v => ?_) (congrArg Bool.toNat (h3 name _ j psi psi')).le
      split <;> exact trivial
  | oracle d j g =>
    obtain ⟨name, rest⟩ := d
    simp only [late]
    split
    · trivial
    · exact ⟨(congrArg Bool.toNat (h4 name _ rest j g)).le, fun _ => trivial⟩
    · exact (calls_oracleAt _ _ _ _).bind_le (b := 0) (fun _ => trivial) (Nat.add_zero _).le
end Bounds

/-- **`toLayer` makes no more hand-offs and calls of `G` than the forger that it runs.** -/
theorem bounded : Bounded := by
  intro H expandA ν L N n Q C B hB x held
  refine ⟨Prog.Calls.map ?_, Prog.Calls.map ?_⟩
  · simpa using Prog.Calls.serve (late_calls H expandA L x.1 C held Ask.isHandoff Layer.Ask.isHandoff
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl)
      (calls_rest (hB x.1).1 x.2.1) ⟨[], x.2.2⟩
  · simpa using Prog.Calls.serve (late_calls H expandA L x.1 C held Ask.isOracle Layer.Ask.isOracle
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl)
      (calls_rest (hB x.1).2 x.2.1) ⟨[], x.2.2⟩
end GyreHelped.Engine.Bare
