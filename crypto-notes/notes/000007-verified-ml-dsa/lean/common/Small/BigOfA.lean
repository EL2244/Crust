import Small.Big
import Lang.Heap
/-! Runs that add events. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang
variable {O : Oracle} {α β : Type}

/-- x adds events, and if none is a fault, they and the result meet P. -/
def Adds (x : Comp α) (P : Events → Option α → Prop) : Prop :=
  ∀ tr, ∃ t, (x.run.run tr).2 = tr ++ t ∧ (Ev.fault ∉ t → P t (x.run.run tr).1)
/-- It ends normally. -/
def Calm (x : Comp α) (P : Events → α → Prop) : Prop := Adds x fun t r => ∃ a, r = some a ∧ P t a
theorem Adds.mono {x : Comp α} {P Q} (h : Adds x P) (k : ∀ t r, P t r → Q t r) : Adds x Q := fun tr =>
  (h tr).imp fun _ h => ⟨h.1, fun n => k _ _ (h.2 n)⟩
theorem Adds.bind {x : Comp α} {f : α → Comp β} {P : Events → Option α → Prop} {Q : α → Events → Option β → Prop} (h : Adds x P)
    (k : ∀ a, Adds (f a) (Q a)) : Adds (x >>= f) fun t r =>
    ∃ t1 r1, P t1 r1 ∧ match r1 with | none => t = t1 ∧ r = none | some a => ∃ t2, Q a t2 r ∧ t = t1 ++ t2 := fun tr => by
  obtain ⟨t1, e, p⟩ := h tr
  rw [comp_bind]
  rcases e1 : x.run.run tr with ⟨_ | a, u⟩ <;> rw [e1] at e p <;> obtain rfl : u = tr ++ t1 := e
  · exact ⟨t1, rfl, fun n => ⟨t1, none, p n, rfl, rfl⟩⟩
  · obtain ⟨t2, e', q⟩ := k a (tr ++ t1)
    exact ⟨t1 ++ t2, by rw [← List.append_assoc]; exact e', fun n => ⟨t1, some a, p fun m => n (List.mem_append_left _ m), t2,
      q fun m => n (List.mem_append_right _ m), rfl⟩⟩
theorem Calm.adds {x : Comp α} {f : α → Comp β} {P : Events → α → Prop} {Q : α → Events → Option β → Prop} (h : Calm x P)
    (k : ∀ a, Adds (f a) (Q a)) : Adds (x >>= f) fun t r => ∃ a t1 t2, P t1 a ∧ Q a t2 r ∧ t = t1 ++ t2 := by
  refine (Adds.bind h k).mono ?_
  rintro t r ⟨t1, _, ⟨a, rfl, p⟩, t2, q, e⟩
  exact ⟨a, t1, t2, p, q, e⟩
theorem Adds.pure (a : α) : Adds (pure a : Comp α) fun t r => t = [] ∧ r = some a :=
  fun _ => ⟨[], (List.append_nil _).symm, fun _ => ⟨rfl, rfl⟩⟩
theorem Adds.emit (e : Ev) : Adds (monadLift (keepAll e) : Comp Unit) fun t r => t = [e] ∧ r = some () :=
  fun _ => ⟨[e], rfl, fun _ => ⟨rfl, rfl⟩⟩
/-- An event, then the result a. -/
theorem Adds.last (e : Ev) (a : α) : Adds ((monadLift (keepAll e) : Comp Unit) >>= fun _ => (Pure.pure a : Comp α))
    fun t r => t = [e] ∧ r = some a := fun _ => ⟨[e], rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem Adds.fault {P : Events → Option α → Prop} : Adds ((monadLift (keepAll .fault) : Comp Unit) >>= fun _ => (failure : Comp α)) P :=
  fun _ => ⟨[.fault], rfl, fun n => absurd (List.mem_singleton.2 rfl) n⟩
theorem Calm.check (b : Bool) : Calm (check keepAll b) fun t _ => t = [] ∧ b = true := by
  cases b
  · exact Adds.fault
  · refine Adds.mono (Adds.pure ()) ?_
    rintro t r ⟨rfl, rfl⟩
    exact ⟨(), rfl, rfl, rfl⟩
theorem Calm.value (s : St) (e : Expr) : Calm (value keepAll s e) fun t v => e.eval s = some v ∧ t = [.leak (e.leak s)] := by
  refine Adds.mono (Adds.bind (Adds.emit (.leak (e.leak s))) (Q := fun _ t r => ∃ v, e.eval s = some v ∧ t = [] ∧ r = some v) fun _ => ?_) ?_
  · cases e.eval s with
    | none => exact Adds.fault
    | some v =>
      refine Adds.mono (Adds.pure v) ?_
      rintro t r ⟨rfl, rfl⟩
      exact ⟨v, rfl, rfl, rfl⟩
  · rintro t r ⟨_, _, ⟨rfl, rfl⟩, _, ⟨v, p, rfl, rfl⟩, rfl⟩
    exact ⟨v, rfl, p, rfl⟩
theorem Calm.shown (s : St) (e : Expr) : Calm (shown keepAll s e) fun t v => Shown s e v t := by
  refine Adds.mono ((Calm.value s e).adds fun v => Adds.last (.leak [v]) v) ?_
  rintro t r ⟨v, _, _, ⟨p, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  exact ⟨v, rfl, p, rfl⟩
theorem Calm.region (s : St) (y : Slice) : Calm (region keepAll s y) fun t r => Reg s y r t := by
  refine Adds.mono ((Calm.shown s y.off).adds fun o => (Calm.shown s y.len).adds fun l =>
    (Calm.check (decide (o + l ≤ (s.arr y.a).size))).adds fun _ => Adds.pure (⟨y.a, o, l⟩ : Region)) ?_
  rintro t r ⟨o, t1, _, p1, ⟨l, t2, _, p2, ⟨_, _, _, ⟨rfl, p3⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  exact ⟨_, rfl, t1, t2, p1, p2, rfl, of_decide_eq_true p3, by simp⟩
theorem Calm.regions (s : St) (ys : List Slice) : Calm (ys.mapM (Lang.region keepAll s)) fun t rs => Regs s ys rs t := by
  induction ys with
  | nil =>
    refine Adds.mono (Adds.pure []) ?_
    rintro t r ⟨rfl, rfl⟩
    exact ⟨[], rfl, rfl, rfl⟩
  | cons y ys ih =>
    rw [List.mapM_cons]
    refine Adds.mono ((Calm.region s y).adds fun q => ih.adds fun rs => Adds.pure (q :: rs)) ?_
    rintro t r ⟨q, t1, _, p1, ⟨rs, t2, _, p2, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, rfl, q, rs, t1, t2, p1, p2, rfl, by simp⟩
theorem Calm.values (s : St) (es : List Expr) : Calm (es.mapM (Lang.value keepAll s)) fun t vs => Vals s es vs t := by
  induction es with
  | nil =>
    refine Adds.mono (Adds.pure []) ?_
    rintro t r ⟨rfl, rfl⟩
    exact ⟨[], rfl, rfl, rfl⟩
  | cons e es ih =>
    rw [List.mapM_cons]
    refine Adds.mono ((Calm.value s e).adds fun v => ih.adds fun vs => Adds.pure (v :: vs)) ?_
    rintro t r ⟨v, _, _, ⟨p1, rfl⟩, ⟨vs, t2, _, p2, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, rfl, v, vs, t2, p1, p2, rfl, by simp⟩
theorem Calm.emit (e : Ev) : Calm (monadLift (keepAll e) : Comp Unit) fun t _ => t = [e] := by
  refine Adds.mono (Adds.emit e) ?_
  rintro t r ⟨rfl, rfl⟩
  exact ⟨(), rfl, rfl⟩
theorem Calm.xof (d : Dom) (x : Bytes) (n : Nat) :
    Calm (OptionT.lift (xof (askO O) d x n)) fun t y => t = [] ∧ y = stream O d x n := fun tr => by
  have e : (OptionT.lift (MlDsa.xof (askO O) d x n) : Comp Bytes).run.run tr = (some (stream O d x n), tr) := by
    show (fun r : Bytes × Events => (some r.1, r.2)) ((MlDsa.xof (askO O) d x n).run tr) = _
    rw [xof_askO]
  rw [e]; exact ⟨[], (List.append_nil _).symm, fun _ => ⟨_, rfl, rfl, rfl⟩⟩

end Small
