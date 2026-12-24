import GyreHelped.Links.Proof.Follow.Defs
/-! # Rules for `eval`, `exec` and `Sim` -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {Z Z' Q α β σ τ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}

section Eval
variable (g : (z : Z) → V z) (h : (x : Q) → σ → R x × σ)
@[simp] theorem eval_pure (a : α) : eval g (pure a : Prog Z V α) = a := rfl
@[simp] theorem eval_call (z : Z) : eval g (call z : Prog Z V (V z)) = g z := rfl
@[simp] theorem eval_bind (c : Prog Z V α) (f : α → Prog Z V β) : eval g (c >>= f) = eval g (f (eval g c)) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask z k ih => exact ih _
@[simp] theorem eval_map (f : α → β) (c : Prog Z V α) : eval g (f <$> c) = f (eval g c) := eval_bind ..
@[simp] theorem exec_pure (a : α) (s : σ) : exec h (pure a : Prog Q R α) s = (a, s) := rfl
@[simp] theorem exec_call (x : Q) (s : σ) : exec h (call x : Prog Q R (R x)) s = h x s := rfl
@[simp] theorem exec_bind (c : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    exec h (c >>= f) s = exec h (f (exec h c s).1) (exec h c s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact ih _ _
  | ask z k ih => exact ih _ _
@[simp] theorem exec_map (f : α → β) (c : Prog Q R α) (s : σ) : exec h (f <$> c) s = (f (exec h c s).1, (exec h c s).2) :=
  exec_bind ..
theorem eval_serve (k : (x : Q) → σ → Prog Z V (R x × σ)) (c : Prog Q R α) (s : σ) :
    eval g (c.serve k s) = exec (fun x s => eval g (k x s)) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l f ih => exact ih _ _
  | ask x f ih => exact (eval_bind g _ _).trans (ih _ _)
theorem eval_via (k : (x : Q) → Prog Z V (R x)) (c : Prog Q R α) : eval g (c.via k) = eval (fun x => eval g (k x)) c := by
  induction c with
  | ret a => rfl
  | draw l f ih => exact ih _
  | ask x f ih => exact (eval_bind g _ _).trans (ih _)
theorem exec_via {Q' : Type} {R' : Q' → Type} (k : (x : Q') → Prog Q R (R' x)) (c : Prog Q' R' α) (s : σ) :
    exec h (c.via k) s = exec (fun x s => exec h (k x) s) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l f ih => exact ih _ _
  | ask x f ih => exact (exec_bind h _ _ _).trans (ih _ _)
theorem exec_inv {P : σ → Prop} (hh : ∀ x s, P s → P (h x s).2) (c : Prog Q R α) {s : σ} (hs : P s) : P (exec h c s).2 := by
  induction c generalizing s with
  | ret a => exact hs
  | draw l f ih => exact ih _ hs
  | ask x f ih => exact ih _ (hh x s hs)
theorem eval_each {n : ℕ} (f : Fin n → Prog Z V α) : eval g (each n f) = fun i => eval g (f i) := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih => rw [each_succ]; simp only [eval_bind, eval_pure, ih]; exact funext fun i => i.cases rfl fun _ => rfl
theorem eval_leaves {P : α → Prop} {c : Prog Z V α} (l : Leaves P c) : P (eval g c) := by
  induction c with
  | ret a => exact l
  | draw q f ih => exact ih _ (l _)
  | ask x f ih => exact ih _ (l _)
end Eval

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ}
theorem Ghost.step_bad (cap : Cap p) {u : Ghost p L κ} (hb : u.bad) (x : Own p L κ) (v : x.Out) : (u.step cap x v).bad := by
  unfold Ghost.step
  split
  · split
    · exact hb
    · exact .inl hb
  · split
    · exact hb
    · exact .inl hb
  · exact hb
/-- A bad record stays bad. -/
theorem opL_bad (x : Call p L κ) (u) (hb : u.2.bad) : (X.opL x u).2.2.bad := by
  have key (x : Call p L κ) : (eval X.far ((host₂ X.z x u.1).serve (watch X.cap) u.2)).2.bad := by
    rw [eval_serve]
    exact exec_inv (P := fun u : Ghost p L κ => u.bad) _ (fun y s hs => by
      simp only [watch, eval_map]; exact Ghost.step_bad _ hs _ _) _ hb
  rcases x with x | x | x
  · simp only [Ctx.opL, hostA, eval_map]; exact key (.inl x)
  · simp only [Ctx.opL, hostA, eval_map]; exact key (.inr (.inl x))
  · exact hb

theorem Core.Le.refl (c : Core p) : c.Le c := ⟨fun _ _ h => h, fun _ h => h, fun _ _ h => h, List.prefix_rfl, List.prefix_rfl⟩
theorem Core.Le.trans {a b c : Core p} (h : a.Le b) (h' : b.Le c) : a.Le c :=
  ⟨fun d m e => h'.get d m (h.get d m e), fun y e => h'.hashed y (h.hashed y e), fun r k e => h'.kids r k (h.kids r k e),
    h.starts.trans h'.starts, h.nonces.trans h'.nonces⟩
theorem Core.Le.label {a b : Core p} (h : a.Le b) {d lb} (e : a.label d = some lb) : b.label d = some lb := by
  obtain ⟨m, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  simp only [Core.label, h.get d m e1, Option.bind_some]; exact e2
theorem Core.Le.runIn {a b : Core p} (h : a.Le b) {x r} (e : a.runIn x = some r) : b.runIn x = some r := by
  have (d : Digest) (e : (a.get d).map (·.run) = some r) : (b.get d).map (·.run) = some r := by
    obtain ⟨m, e1, e2⟩ := Option.map_eq_some_iff.1 e
    rw [h.get d m e1]; exact congrArg some e2
  rcases x with x | x <;> cases x <;> first | exact e | exact this _ e
theorem Calm.refl (T) (w : St p L κ) : Calm T w w := ⟨.refl _, rfl, rfl, rfl, rfl, fun _ h => .inl h, fun _ h => h, rfl⟩
theorem Calm.trans {T} {a b c : St p L κ} (h : Calm T a b) (h' : Calm T b c) : Calm T a c :=
  ⟨h.le.trans h'.le, h'.starts.trans h.starts, h'.nonces.trans h.nonces, h'.kids.trans h.kids, h'.ends.trans h.ends,
    fun e he => (h'.made e he).elim (h.made e) .inr, fun e he => h'.keeps e (h.keeps e he), h'.I.trans h.I⟩
theorem Calm.mono {T T'} {a b : St p L κ} (h : Calm T a b) (hT : T ⊆ T') : Calm T' a b :=
  { h with made := fun e he => (h.made e he).imp id fun x => hT x }

namespace Ctx.Sim
variable {α' β' : Type} {w : St p L κ} {c : Code p L κ α} {c' : Code p L κ β} {P Q' : α → β → St p L κ → Prop}
theorem pure {a : α} {b : β} (h : ¬ w.u.bad → P a b w) : X.Sim (pure a) (pure b) w P := h
theorem mono (h : X.Sim c c' w P) (i : ∀ a b w', P a b w' → Q' a b w') : X.Sim c c' w Q' := fun hb => i _ _ _ (h hb)
theorem bind {f : α → Code p L κ α'} {f' : β → Code p L κ β'} {S : α' → β' → St p L κ → Prop} (h : X.Sim c c' w P)
    (hf : ∀ a b w', P a b w' → X.Sim (f a) (f' b) w' S) : X.Sim (c >>= f) (c' >>= f') w S := by
  intro hb
  simp only [exec_bind] at hb ⊢
  exact hf _ _ _ (h fun e => hb (exec_inv (P := fun u : (net p L).Book κ × Ghost p L κ => u.2.bad) _ opL_bad _ e)) hb
theorem map {f : α → α'} {f' : β → β'} {S : α' → β' → St p L κ → Prop} (h : X.Sim c c' w fun a b => S (f a) (f' b)) :
    X.Sim (f <$> c) (f' <$> c') w S := h.bind fun _ _ _ e _ => e
/-- A program on the left alone, then both. -/
theorem left {f : α → Code p L κ α'} {d : Code p L κ β'} {P : α → Unit → St p L κ → Prop} {S : α' → β' → St p L κ → Prop}
    (h : X.Sim c (Pure.pure ()) w P) (hf : ∀ a w', P a () w' → X.Sim (f a) d w' S) : X.Sim (c >>= f) d w S := by
  simpa only [pure_bind] using h.bind (f' := fun _ => d) fun a _ w' e => hf a w' e
theorem mapLeft {f : α → α'} {S : α' → β → St p L κ → Prop} (h : X.Sim c c' w fun a => S (f a)) : X.Sim (f <$> c) c' w S := by
  simpa only [id_map] using map (f' := id) h
theorem ite {a : Prop} [Decidable a] {a' : Prop} [Decidable a'] {d : Code p L κ α} {d' : Code p L κ β} (e : a ↔ a')
    (h : a → X.Sim c c' w P) (h' : ¬ a → X.Sim d d' w P) : X.Sim (if a then c else d) (if a' then c' else d') w P := by
  by_cases k : a
  · rw [if_pos k, if_pos (e.1 k)]; exact h k
  · rw [if_neg k, if_neg (mt e.2 k)]; exact h' k
/-- A loop of calm parts. -/
theorem each {T} {n : ℕ} {f : Fin n → Code p L κ α} {f' : Fin n → Code p L κ β} {S : Fin n → α → β → Prop} (hw : Wire X w)
    (h : ∀ i w', Wire X w' → Calm T w w' → X.Sim (f i) (f' i) w' fun a b w'' => S i a b ∧ Wire X w'' ∧ Calm T w' w'') :
    X.Sim (each n f) (each n f') w fun v v' w' => (∀ i, S i (v i) (v' i)) ∧ Wire X w' ∧ Calm T w w' := by
  induction n generalizing w with
  | zero => exact pure fun _ => ⟨fun i => i.elim0, hw, .refl ..⟩
  | succ n ih =>
    rw [each_succ, each_succ]
    refine (h 0 w hw (.refl ..)).bind fun a b w' ⟨s, hw', k⟩ => (ih (S := fun i => S i.succ) hw' fun i w'' x y =>
      h i.succ w'' x (k.trans y)).bind fun v v' w'' ⟨s', hw'', k'⟩ => pure fun _ => ⟨fun i => i.cases s s', hw'', k.trans k'⟩
theorem eachOf {T} {ι : Type} [Fintype ι] {f : ι → Code p L κ α} {f' : ι → Code p L κ β} {S : ι → α → β → Prop} (hw : Wire X w)
    (h : ∀ i w', Wire X w' → Calm T w w' → X.Sim (f i) (f' i) w' fun a b w'' => S i a b ∧ Wire X w'' ∧ Calm T w' w'') :
    X.Sim (eachOf f) (eachOf f') w fun v v' w' => (∀ i, S i (v i) (v' i)) ∧ Wire X w' ∧ Calm T w w' :=
  map ((each (S := fun k => S ((Fintype.equivFin ι).symm k)) hw fun _ => h _).mono fun v v' _ e =>
    ⟨fun i => by simpa using e.1 (Fintype.equivFin ι i), e.2⟩)
theorem mapM {T} {ι : Type} {f : ι → Code p L κ α} {f' : ι → Code p L κ β} {S : ι → α → β → Prop} (l : List ι) (hw : Wire X w)
    (h : ∀ i ∈ l, ∀ w', Wire X w' → Calm T w w' → X.Sim (f i) (f' i) w' fun a b w'' => S i a b ∧ Wire X w'' ∧ Calm T w' w'') :
    X.Sim (l.mapM f) (l.mapM f') w fun v v' w' => (v.length = l.length ∧ v'.length = l.length ∧
      ∀ (k : ℕ) (i : ι) a b, l[k]? = some i → v[k]? = some a → v'[k]? = some b → S i a b) ∧ Wire X w' ∧ Calm T w w' := by
  induction l generalizing w with
  | nil => exact pure fun _ => ⟨⟨rfl, rfl, fun _ _ _ _ e => by simp at e⟩, hw, .refl ..⟩
  | cons i l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    refine (h i (by simp) w hw (.refl ..)).bind fun a b w' ⟨s, hw', k⟩ => (ih hw' fun j hj w'' x y =>
      h j (by simp [hj]) w'' x (k.trans y)).bind fun v v' w'' ⟨⟨l1, l2, s'⟩, hw'', k'⟩ => pure fun _ =>
        ⟨⟨by simp [l1], by simp [l2], fun n j a' b' e1 e2 e3 => ?_⟩, hw'', k.trans k'⟩
    cases n with
    | zero => simp at e1 e2 e3; subst e1 e2 e3; exact s
    | succ n => exact s' n j a' b' (by simpa using e1) (by simpa using e2) (by simpa using e3)
end Ctx.Sim
end GyreHelped.Links
