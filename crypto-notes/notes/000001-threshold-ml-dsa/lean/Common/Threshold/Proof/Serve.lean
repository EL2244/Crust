import Common.Threshold.Proof.Fixed
/-! # Serving programs: how hosts compose

These lemmas say how running a program under a host interacts with sequencing, with renaming of calls, with a second host
around the first, and with a map of states. They are equalities of programs, so they hold under every environment. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Function Common

variable {Q Q' Q'' α β γ σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

theorem Pg.map_ret (f : α → β) (a : α) : f <$> (Prog.ret a : Prog Q R α) = Prog.ret (f a) := rfl
theorem Pg.map_bind (f : β → γ) (p : Prog Q R α) (k : α → Prog Q R β) : f <$> (p >>= k) = p >>= fun a => f <$> k a := by
  rw [Pg.map_eq, Pg.bind_assoc]; rfl
theorem Pg.bind_map (f : α → β) (p : Prog Q R α) (k : β → Prog Q R γ) : (f <$> p) >>= k = p >>= fun a => k (f a) := by
  rw [Pg.map_eq, Pg.bind_assoc]; rfl
theorem Pg.map_map (f : α → β) (f' : β → γ) (p : Prog Q R α) : f' <$> (f <$> p) = (f' ∘ f) <$> p := by
  rw [Pg.map_eq, Pg.map_eq, Pg.map_eq, Pg.bind_assoc]; rfl

/-- Running a sequence is running its first part, then the rest from the state that the first part left. -/
theorem Pg.serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (k : α → Prog Q R β) (s : σ) :
    (p >>= k).serve h s = p.serve h s >>= fun r => (k r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x f ih =>
    show (h x s >>= fun r => (f r.1 >>= k).serve h r.2) = ((h x s >>= fun r => (f r.1).serve h r.2) >>= fun r => (k r.1).serve h r.2)
    rw [Pg.bind_assoc]; exact congrArg (fun t => h x s >>= t) (funext fun r => ih r.1 r.2)
theorem Pg.serve_map (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
  rw [Pg.map_eq, Pg.serve_bind, Pg.map_eq]; rfl

theorem Pg.bind_eq (p : Prog Q R α) (k : α → Prog Q R β) : p.bind k = p >>= k := rfl
theorem Pg.serve_call (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ) : (call x).serve h s = h x s := by
  show (h x s >>= fun r => Prog.ret (r.1, r.2)) = h x s
  exact Pg.bind_ret _
theorem Pg.serve_sample (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : PMF α) (s : σ) :
    (sample p : Prog Q R α).serve h s = Prog.draw p fun b => Prog.ret (b, s) := rfl
theorem Pg.serve_pure (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (a : α) (s : σ) :
    (pure a : Prog Q R α).serve h s = Prog.ret (a, s) := rfl
/-- Renaming calls and then serving them is serving the renamed calls directly. -/
theorem Pg.serve_via (v : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (p : Prog Q R α)
    (s : σ) : (p.via v).serve h s = p.serve (fun x s => (v x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x f ih =>
    show (v x >>= fun r => (f r).via v).serve h s = ((v x).serve h s >>= fun r => (f r.1).serve _ r.2)
    rw [Pg.serve_bind]
    exact congrArg (fun t => (v x).serve h s >>= t) (funext fun r => ih r.1 r.2)

/-- A host around a host is one host whose state holds both states. -/
theorem Pg.serve_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q') → σ' → Prog Q'' R'' (R' x × σ'))
    (p : Prog Q R α) (s : σ) (s' : σ') :
    (p.serve h s).serve h' s' = (fun r => ((r.1, r.2.1), r.2.2)) <$>
      p.serve (fun x t => (fun r => (r.1.1, (r.1.2, r.2))) <$> (h x t.1).serve h' t.2) (s, s') := by
  induction p generalizing s s' with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext fun b => ih b s s')
  | ask x f ih =>
    show (h x s >>= fun r => (f r.1).serve h r.2).serve h' s' = (fun r => ((r.1, r.2.1), r.2.2)) <$>
      ((fun r => (r.1.1, (r.1.2, r.2))) <$> (h x s).serve h' s' >>= fun r => (f r.1).serve _ r.2)
    rw [Pg.serve_bind, Pg.bind_map, Pg.map_bind]
    exact congrArg (fun t => (h x s).serve h' s' >>= t) (funext fun r => ih r.1.1 r.1.2 r.2)

/-- A map of states that the hosts respect carries a run under one host to a run under the other. -/
theorem Pg.serve_simulate (H₁ : (x : Q) → σ → Prog Q' R' (R x × σ)) (H₂ : (x : Q) → σ' → Prog Q' R' (R x × σ'))
    (φ : σ' → σ) (hφ : ∀ x s, H₁ x (φ s) = (fun r => (r.1, φ r.2)) <$> H₂ x s) (p : Prog Q R α) (s : σ') :
    p.serve H₁ (φ s) = (fun r => (r.1, φ r.2)) <$> p.serve H₂ s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x f ih =>
    show (H₁ x (φ s) >>= fun r => (f r.1).serve H₁ r.2) = (fun r => (r.1, φ r.2)) <$> (H₂ x s >>= fun r => (f r.1).serve H₂ r.2)
    rw [hφ, Pg.bind_map, Pg.map_bind]
    exact congrArg (fun t => H₂ x s >>= t) (funext fun r => ih r.1 r.2)

theorem Pg.map_id' (p : Prog Q R α) : (fun a => a) <$> p = p := by rw [Pg.map_eq]; exact Pg.bind_ret p
theorem Pg.via_ret (v : (x : Q) → Prog Q' R' (R x)) (a : α) : (Prog.ret a : Prog Q R α).via v = Prog.ret a := rfl
theorem Pg.via_bind (v : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (k : α → Prog Q R β) :
    (p >>= k).via v = p.via v >>= fun a => (k a).via v := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x f ih =>
    show (v x >>= fun r => (f r >>= k).via v) = ((v x >>= fun r => (f r).via v) >>= fun a => (k a).via v)
    rw [Pg.bind_assoc]; exact congrArg (fun t => v x >>= t) (funext ih)
theorem Pg.via_map (v : (x : Q) → Prog Q' R' (R x)) (f : α → β) (p : Prog Q R α) : (f <$> p).via v = f <$> p.via v := by
  rw [Pg.map_eq, Pg.via_bind, Pg.map_eq]; rfl
theorem Pg.via_each (v : (x : Q) → Prog Q' R' (R x)) : ∀ (n : ℕ) (f : Fin n → Prog Q R α),
    (each n f).via v = each n fun i => (f i).via v
  | 0, _ => rfl
  | n + 1, f => by
    show ((f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => Prog.ret (Fin.cons a w : Fin (n + 1) → α)).via v) = _
    rw [Pg.via_bind]
    show _ = (f 0).via v >>= fun a => each n (fun i => (f i.succ).via v) >>= fun w => Prog.ret (Fin.cons a w : Fin (n + 1) → α)
    refine congrArg (fun t => (f 0).via v >>= t) (funext fun a => ?_)
    rw [Pg.via_bind, Pg.via_each v n]; rfl
theorem Pg.each_map {n : ℕ} (f : Fin n → Prog Q R α) (h : Fin n → α → β) :
    (each n fun i => h i <$> f i) = (fun w i => h i (w i)) <$> each n f := by
  induction n with
  | zero => show Prog.ret _ = Prog.ret _; congr 1; funext i; exact i.elim0
  | succ n ih =>
    show (h 0 <$> f 0 >>= fun a => each n (fun i => h i.succ <$> f i.succ) >>= fun w => Prog.ret (Fin.cons a w : Fin (n + 1) → β)) =
      (fun w i => h i (w i)) <$> (f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => Prog.ret (Fin.cons a w : Fin (n + 1) → α))
    rw [Pg.bind_map, Pg.map_bind]
    refine congrArg (fun t => f 0 >>= t) (funext fun a => ?_)
    rw [ih (fun i => f i.succ) (fun i => h i.succ), Pg.bind_map, Pg.map_bind]
    refine congrArg (fun t => each n (fun i => f i.succ) >>= t) (funext fun w => ?_)
    show Prog.ret _ = Prog.ret _
    congr 1; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-! ## What every result of a program meets -/
theorem leaves_ret {P : α → Prop} (a : α) (h : P a) : Leaves P (Prog.ret a : Prog Q R α) := h
theorem leaves_map {P : β → Prop} (f : α → β) (p : Prog Q R α) (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem leaves_bind {P : β → Prop} (p : Prog Q R α) (k : α → Prog Q R β) (h : Leaves (fun a => Leaves P (k a)) p) :
    Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h
  | draw p f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun v => ih v (h v)
theorem leaves_mono {P P' : α → Prop} (p : Prog Q R α) (h : Leaves P p) (hP : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact hP a h
  | draw p f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun v => ih v (h v)
theorem leaves_all {P : α → Prop} (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw p f ih => exact fun b => ih b
  | ask x f ih => exact fun v => ih v
/-- A property of the host's state that each answer keeps holds when the program ends. -/
theorem leaves_serve (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (I : σ → Prop)
    (hH : ∀ x s, I s → Leaves (fun r => I r.2) (H x s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    Leaves (fun r => I r.2) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw p f ih => exact fun b => ih b s hs
  | ask x f ih =>
    show Leaves _ (H x s >>= fun r => (f r.1).serve H r.2)
    exact leaves_bind _ _ (leaves_mono _ (hH x s hs) fun r hr => ih r.1 r.2 hr)

theorem leaves_of_map {P : β → Prop} (f : α → β) (p : Prog Q R α) (h : Leaves P (f <$> p)) : Leaves (fun a => P (f a)) p := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
end Common.Threshold.Witness
