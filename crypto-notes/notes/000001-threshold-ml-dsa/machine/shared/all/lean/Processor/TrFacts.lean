import Processor.Tr
import Processor.Events
/-! Facts on transducers. -/
namespace Threshold.Processor
open Lang

/-- T turns the events t into u, and goes on as T'. -/
def Turns (T : Tr) (t u : Events) (T' : Tr) : Prop :=
  ∀ rest : Events, T.feed (t ++ rest) = (u ++ (T'.feed rest).1, (T'.feed rest).2)

variable {T T' T'' : Tr} {t t' u u' w : Events} {α β σ τ : Type}
@[simp] theorem K.pure_eq (a : α) (k : α → Tr) : (pure a : K α) k = k a := rfl
@[simp] theorem K.bind_eq (x : K α) (f : α → K β) (k : β → Tr) : (x >>= f) k = x fun a => f a k := rfl
@[simp] theorem K.put_eq (l : List Nat) (k : Unit → Tr) : K.put l k = .put l (k ()) := rfl
theorem K.get_eq (k : List Nat → Tr) : K.get k = .get fun x => k (x.getD []) := rfl
theorem feed_put (l : List Nat) (k : Tr) (t : List (Ev σ)) : (Tr.put l k).feed t = (.leak l :: (k.feed t).1, (k.feed t).2) := by
  cases t <;> rfl
theorem feed_done (t : List (Ev σ)) : Tr.done.feed t = ([], .done) := by cases t <;> rfl
theorem feed_nil (k : Option (List Nat) → Tr) : (Tr.get k).feed ([] : List (Ev σ)) = ([], .get k) := rfl
theorem feed_leak (k : Option (List Nat) → Tr) (l : List Nat) (t : List (Ev σ)) : (Tr.get k).feed (.leak l :: t) = (k (some l)).feed t := rfl
theorem feed_mark (k : Option (List Nat) → Tr) {x : Ev σ} (h : ∀ l, x ≠ .leak l) (t : List (Ev σ)) :
    (Tr.get k).feed (x :: t) = (x :: ((k none).feed t).1, ((k none).feed t).2) := by
  cases x <;> first | rfl | exact absurd rfl (h _)
theorem leak_or (x : Ev σ) : (∃ l, x = .leak l) ∨ ∀ l, x ≠ .leak l := by
  cases x <;> first | exact .inl ⟨_, rfl⟩ | exact .inr fun _ => nofun
/-- Maps that keep words of leakage, and make no other event one, commute with feed. -/
theorem feed_map (f : Ev σ → Ev τ) (hl : ∀ l, f (.leak l) = .leak l) (hm : ∀ x, (∀ l, x ≠ .leak l) → ∀ l, f x ≠ .leak l) (T : Tr)
    (t : List (Ev σ)) : T.feed (t.map f) = ((T.feed t).1.map f, (T.feed t).2) := by
  induction T generalizing t with
  | done => rw [feed_done, feed_done]; rfl
  | put l k ih => rw [feed_put, feed_put, ih, List.map_cons, hl]
  | get k ih =>
    cases t with
    | nil => rfl
    | cons x t =>
      rcases leak_or x with ⟨l, rfl⟩ | h
      · rw [List.map_cons, hl, feed_leak, feed_leak, ih]
      · rw [List.map_cons, feed_mark _ (hm x h), feed_mark _ h, ih, List.map_cons]
theorem Turns.refl (T : Tr) : Turns T [] [] T := fun _ => rfl
theorem Turns.trans (h : Turns T t u T') (h' : Turns T' t' u' T'') : Turns T (t ++ t') (u ++ u') T'' := fun rest => by
  rw [List.append_assoc, h, h', List.append_assoc]
theorem Turns.cast (h : Turns T t u T') (e : t = t') (e' : u = u') : Turns T t' u' T' := e ▸ e' ▸ h
theorem Turns.put (l : List Nat) (h : Turns T t u T') : Turns (.put l T) t (.leak l :: u) T' := fun rest => by
  rw [feed_put, h]; rfl
theorem Turns.put_one (l : List Nat) (T : Tr) : Turns (.put l T) [] [.leak l] T := (Turns.refl T).put l
theorem Turns.get_leak {k : List Nat → Tr} (l : List Nat) (h : Turns (k l) t u T') : Turns (K.get k) (.leak l :: t) u T' :=
  fun rest => h rest
theorem Turns.get_mark {k : List Nat → Tr} {x : Ev Store} (hx : ∀ l, x ≠ .leak l) (h : Turns (k []) t u T') :
    Turns (K.get k) (x :: t) (x :: u) T' := fun rest => by
  rw [List.cons_append, K.get_eq, feed_mark _ hx]
  show (x :: ((k []).feed _).1, ((k []).feed _).2) = _
  rw [h rest]; rfl
/-- At the end of the events. -/
theorem Turns.last (h : Turns T t u .done) : (T.feed t).1 = u := by
  have := h []
  rw [List.append_nil, feed_done, List.append_nil] at this
  rw [this]
theorem Turns.puts (ls : List (List Nat)) (k : Unit → Tr) :
    Turns ((forIn ls PUnit.unit (fun l _ => do K.put l; pure (.yield PUnit.unit)) : K PUnit) k) [] (ls.map .leak) (k ()) := by
  induction ls with
  | nil => exact .refl _
  | cons l ls ih => rw [List.forIn_cons]; exact ih.put l
theorem Turns.rep {f : Nat → K Unit} {t u : Nat → Events} (n j : Nat) (k : Unit → Tr)
    (h : ∀ i, j ≤ i → i < j + n → ∀ k, Turns (f i k) (t i) (u i) (k ())) :
    Turns (K.rep f n j k) ((List.range' j n).flatMap t) ((List.range' j n).flatMap u) (k ()) := by
  induction n generalizing j with
  | zero => exact .refl _
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.flatMap_cons]
    exact (h j (Nat.le_refl _) (by omega) _).trans (ih (j + 1) fun i a b => h i (by omega) (by omega))

theorem feed_push (b : Tr) (f : (Option (List Nat) → Tr) → Tr) (l : List (Ev σ)) :
    (∃ p g, (∀ t : List (Ev σ), b.feed t = (p ++ ((Tr.get g).feed t).1, ((Tr.get g).feed t).2)) ∧
      (Tr.comp.push b f).feed l = (p ++ ((f g).feed l).1, ((f g).feed l).2)) ∨
    ∃ p, (∀ t : List (Ev σ), b.feed t = (p, .done)) ∧ (Tr.comp.push b f).feed l = (p, .done) := by
  induction b with
  | done => exact .inr ⟨[], feed_done, feed_done _⟩
  | get g _ => exact .inl ⟨[], g, fun _ => rfl, rfl⟩
  | put x k ih =>
    rcases ih with ⟨p, g, a, b⟩ | ⟨p, a, b⟩
    · exact .inl ⟨.leak x :: p, g, fun t => by rw [feed_put, a]; rfl, by rw [Tr.comp.push, feed_put, b]; rfl⟩
    · exact .inr ⟨.leak x :: p, fun t => by rw [feed_put, a], by rw [Tr.comp.push, feed_put, b]⟩
theorem comp_done (a : Tr) : a.comp .done = .done := by cases a <;> rw [Tr.comp] <;> rfl
theorem comp_get (k : Option (List Nat) → Tr) : ∃ F : (Option (List Nat) → Tr) → Option (List Nat) → Tr,
    (∀ b, (Tr.get k).comp b = Tr.comp.push b fun g => .get (F g)) ∧ (∀ g l, F g (some l) = (k (some l)).comp (.get g)) ∧
    ∀ g, F g none = (k none).comp (g none) :=
  ⟨_, fun b => by rw [Tr.comp], fun _ _ => rfl, fun _ => rfl⟩
theorem feed_rest (b : Tr) (l : List (Ev σ)) : (Tr.comp.rest b).feed l = ((b.feed []).1, Tr.done.comp (b.feed ([] : List (Ev σ))).2) := by
  induction b with
  | done => exact feed_done _
  | get g _ => exact feed_done _
  | put x k ih => rw [Tr.comp.rest, feed_put, ih, feed_put]
theorem feed_comp (a b : Tr) (l : List (Ev σ)) :
    (a.comp b).feed l = ((b.feed (a.feed l).1).1, (a.feed l).2.comp (b.feed (a.feed l).1).2) := by
  induction a generalizing b l with
  | done => rw [feed_done]; exact feed_rest b l
  | put x k ih =>
    rw [Tr.comp, feed_put]
    rcases feed_push b (fun g => k.comp (g (some x))) l with ⟨p, g, e, e'⟩ | ⟨p, e, e'⟩
    · rw [e', e, ih, feed_leak]
    · rw [e', e, comp_done]
  | get k ih =>
    obtain ⟨F, h1, h2, h3⟩ := comp_get k
    rw [h1]
    rcases feed_push b (fun g => .get (F g)) l with ⟨p, g, e, e'⟩ | ⟨p, e, e'⟩
    · rw [e', e]
      cases l with
      | nil => rw [feed_nil, feed_nil, feed_nil, h1]; rfl
      | cons x t =>
        rcases leak_or x with ⟨l, rfl⟩ | h
        · rw [feed_leak, feed_leak, h2, ih]
        · rw [feed_mark _ h, feed_mark _ h, feed_mark _ h, h3, ih]
    · rw [e', e, comp_done]
theorem Turns.comp {a a' b b' : Tr} (h : Turns a t u a') (h' : Turns b u w b') : Turns (a.comp b) t w (a'.comp b') := fun rest => by
  rw [feed_comp, h, h', feed_comp]

end Threshold.Processor
