import Cost.Proof.Sim
import Cost.Proof.Table
open Common
noncomputable section
namespace MoulinMajority.Counted.Programs.Mask
open Classical Common
variable {Q Q' Z T α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

structure Ghost (R : Q → Type) (T : Type) where
  (good : T → Q → Prop) (mask : T → (x : Q) → R x → R x) (step : (x : Q) → T → R x → T → Prop)
def Blind (S : Ghost R T) : Prog Q R α → T → (α → T → Prop) → Prop
  | .ret a, t, P => P a t
  | .draw _ k, t, P => ∀ b, Blind S (k b) t P
  | .ask x k, t, P => S.good t x ∧ (∀ y, k (S.mask t x y) = k y) ∧ ∀ y t', S.step x t y t' → Blind S (k y) t' P
def Ghost.sum (S : Ghost R T) (V : Z → Type) : Ghost (Two R V) T where
  good t | .inl x => S.good t x | .inr _ => True
  mask t | .inl x, y => S.mask t x y | .inr _, y => y
  step | .inl x, t, y, t' => S.step x t y t' | .inr _, t, _, t' => t' = t
variable {S : Ghost R T} {S' : Ghost R' T}
theorem Blind.bind {p : Prog Q R α} {f : α → Prog Q R β} {t P P'} (h : Blind S p t P) (u : ∀ a t', P a t' → Blind S (f a) t' P') :
    Blind S (p.bind f) t P' := by
  induction p generalizing t with
  | ret a => exact u a t h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y => congrArg (Prog.bind · f) (h.2.1 y), fun y t' e => ih y (h.2.2 y t' e)⟩
theorem Blind.mono {p : Prog Q R α} {t P P'} (h : Blind S p t P) (u : ∀ a t', P a t' → P' a t') : Blind S p t P' := by
  induction p generalizing t with
  | ret a => exact u a t h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, h.2.1, fun y t' e => ih y (h.2.2 y t' e)⟩
theorem Blind.map {p : Prog Q R α} {f : α → β} {t} {P : β → T → Prop} (h : Blind S p t fun a => P (f a)) : Blind S (f <$> p) t P :=
  h.bind fun _ _ => id
theorem Blind.below {p : Prog Q R α} {t P} (h : Blind S p t P) :
    Blind (S.sum V) (p.via (R' := Two R V) fun y => .ask (.inl y) .ret) t P := by
  induction p generalizing t with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y => congrArg (Prog.via (R' := Two R V) fun y => .ask (.inl y) .ret) (h.2.1 y), fun y t' e => ih y (h.2.2 y t' e)⟩
theorem Blind.side (p : Prog Z V α) (t : T) : Blind (S.sum V) (p.via (R' := Two R V) fun y => .ask (.inr y) .ret) t fun _ t' => t' = t := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun _ => rfl, fun y t' e => (show t' = t from e) ▸ ih y⟩
theorem Blind.keeps (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {t P} (h : Blind (S.sum V) p t P) (tab) :
    Blind S (p.serve (Common.keeps ν) tab) t fun r => P r.1 := by
  induction p generalizing t tab with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) tab
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨h.1, fun y => congrArg (Prog.serve (Common.keeps ν) · tab) (h.2.1 y), fun y t' e => ih y (h.2.2 y t' e) tab⟩
    · rw [Prog.serve, Common.keeps]
      cases tab z with
      | some v => exact ih v (h.2.2 v t rfl) _
      | none => exact fun v => ih v (h.2.2 v t rfl) _
theorem Blind.aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {t P} (h : Blind (S.sum V) p t P) :
    Blind S (Common.aside ν p) t P := (h.keeps ν _).map
theorem Blind.serve {h : (x : Q') → σ → Prog Q R (R' x × σ)} {I : σ → T → Prop}
    (u : ∀ x s t, I s t → Blind S (h x s) t fun r => I r.2) (p : Prog Q' R' α) : ∀ s t, I s t →
    Blind S (p.serve h s) t fun r => I r.2 := by
  induction p with
  | ret a => exact fun _ _ => id
  | draw l k ih => exact fun s t i b => ih b s t i
  | ask x k ih => exact fun s t i => (u x s t i).bind fun r t' i' => ih r.1 r.2 t' i'
theorem Blind.guard {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (u : ∀ x s t, S.good t x → Blind S' (h x s) t fun r => S.step x t r.1)
    {p : Prog Q R α} {t P} (b : Blind S p t P) (s) : Blind S' (p.serve h s) t fun r => P r.1 := by
  induction p generalizing s t with
  | ret a => exact b
  | draw l k ih => exact fun c => ih c (b c) s
  | ask x k ih => exact (u x s t b.1).bind fun r t' e => ih r.1 (b.2.2 r.1 t' e) r.2
theorem bind_leaves {p : Prog Q R α} {f g : α → Prog Q R β} {P : α → Prop} (h : Leaves P p) (u : ∀ a, P a → f a = g a) :
    p.bind f = p.bind g := by
  induction p with
  | ret a => exact u a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem Blind.same {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (τ : σ → T) (u : ∀ x s, Leaves (fun r => S.step x (τ s) r.1 (τ r.2)) (h x s))
    {p : Prog Q R α} {P s} (b : Blind S p (τ s) P) :
    p.serve (fun x s => (fun r => (S.mask (τ s) x r.1, r.2)) <$> h x s) s = p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun c => ih c (b c))
  | ask x k ih =>
    refine (_root_.Cost.bind_bind _ _ _).trans (bind_leaves (u x s) fun r e => ?_)
    change (k (S.mask _ x r.1)).serve _ r.2 = _
    rw [b.2.1]
    exact ih r.1 (b.2.2 _ _ e)
theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop} (h : Leaves P p)
    (u : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p.bind f) := by
  induction p with
  | ret a => exact u a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_any (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_via {p : Prog Q R α} {P : α → Prop} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_any _) fun r _ => ih r (h r)
end MoulinMajority.Counted.Programs.Mask
