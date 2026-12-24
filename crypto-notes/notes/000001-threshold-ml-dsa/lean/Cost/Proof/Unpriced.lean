import Cost.Statement.Machine
/-! # The results of a program do not depend on the prices of its library -/
noncomputable section
namespace Cost.Unpriced
open Classical Common Cost.Val
variable {Q Q' α β α' β' σ σ' : Type} {R : Q → Type} {R' : Q' → Type}

/-- Two programs have the same draws and calls, and their results are related. -/
inductive Like (r : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : r a b → Like r (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ b, Like r (k b) (k' b)) → Like r (.draw p k) (.draw p k')
  | ask (x : Q) {k k'} : (∀ b, Like r (k b) (k' b)) → Like r (.ask x k) (.ask x k')
theorem Like.refl : ∀ p : Prog Q R α, Like Eq p p
  | .ret _ => .ret rfl | .draw p k => .draw p fun b => Like.refl (k b) | .ask x k => .ask x fun b => Like.refl (k b)
theorem Like.eq {p p' : Prog Q R α} (h : Like Eq p p') : p = p' := by
  induction h with
  | ret e => rw [e]
  | draw p _ ih => rw [funext ih]
  | ask x _ ih => rw [funext ih]
theorem Like.bind {r : α → β → Prop} {s : α' → β' → Prop} {p : Prog Q R α} {p' : Prog Q R β} {f : α → Prog Q R α'} {f' : β → Prog Q R β'}
    (h : Like r p p') (hf : ∀ a b, r a b → Like s (f a) (f' b)) : Like s (p.bind f) (p'.bind f') := by
  induction h with
  | ret e => exact hf _ _ e
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem Like.map {r : α → β → Prop} {s : α' → β' → Prop} {p : Prog Q R α} {p' : Prog Q R β} {f : α → α'} {f' : β → β'}
    (h : Like r p p') (hf : ∀ a b, r a b → s (f a) (f' b)) : Like s (f <$> p) (f' <$> p') := h.bind fun a b e => .ret (hf a b e)
theorem Like.via {r : α → β → Prop} {p : Prog Q R α} {p' : Prog Q R β} (v : (x : Q) → Prog Q' R' (R x)) (h : Like r p p') :
    Like r (p.via v) (p'.via v) := by
  induction h with
  | ret e => exact .ret e
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact (Like.refl _).bind fun a b e => e ▸ ih a
theorem Like.serve {r : α → β → Prop} {t : σ → σ' → Prop} {p : Prog Q R α} {p' : Prog Q R β} {H : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {H' : (x : Q) → σ' → Prog Q' R' (R x × σ')} (hH : ∀ x s s', t s s' → Like (fun u v => u.1 = v.1 ∧ t u.2 v.2) (H x s) (H' x s'))
    (h : Like r p p') : ∀ s s', t s s' → Like (fun u v => r u.1 v.1 ∧ t u.2 v.2) (p.serve H s) (p'.serve H' s') := by
  induction h with
  | ret e => exact fun s s' h => .ret ⟨e, h⟩
  | draw p _ ih => exact fun s s' h => .draw p fun b => ih b s s' h
  | ask x _ ih => exact fun s s' h => (hH x s s' h).bind fun a b e => e.1 ▸ ih a.1 a.2 b.2 e.2
abbrev Same (u v : Val × ℕ) : Prop := u.1 = v.1
theorem again_like {f f' : Val → Run (Val × ℕ)} (h : ∀ v, Like Same (f v) (f' v)) : ∀ n s, Like Same (again f n s) (again f' n s)
  | 0, _ => .ret rfl
  | n + 1, s => (h s).bind fun ⟨r, a⟩ ⟨r', a'⟩ e => by
    obtain rfl : r = r' := e
    refine Like.bind (r := Same) ?_ fun ⟨w, b⟩ ⟨w', b'⟩ e => .ret e
    split
    · exact .ret rfl
    · exact again_like h n _
/-- The result of a run does not depend on fees and tolls. -/
theorem run_like {E E' : Library} (hl : E.law = E'.law) (hb : E.box = E'.box) (c : Code) : ∀ v, Like Same (run E c v) (run E' c v) := by
  induction c with
  | id | fst | snd | num | op => exact fun _ => .ret rfl
  | pair f g hf hg => exact fun v => (hf v).bind fun ⟨a, m⟩ ⟨a', m'⟩ e => (hg v).bind fun ⟨b, n⟩ ⟨b', n'⟩ e' => .ret (by
      obtain rfl : a = a' := e; obtain rfl : b = b' := e'; rfl)
  | comp f g hf hg =>
    refine fun v => (hg v).bind fun ⟨a, m⟩ ⟨a', m'⟩ e => ?_
    obtain rfl : a = a' := e
    exact (hf a).bind fun ⟨b, n⟩ ⟨b', n'⟩ e' => .ret e'
  | ite c t e hc ht he =>
    refine fun v => (hc v).bind fun ⟨a, m⟩ ⟨a', m'⟩ h => ?_
    obtain rfl : a = a' := h
    refine Like.bind (r := Same) ?_ fun ⟨b, n⟩ ⟨b', n'⟩ e' => .ret e'
    split
    · exact he v
    · exact ht v
  | loop b hb => exact fun v => again_like hb _ _
  | ask => exact fun v => (Like.refl _).map fun _ _ e => e
  | draw j => intro v; simp only [run, hl]; exact (Like.refl _).map fun _ _ e => e
  | keep j => exact fun v => (Like.refl _).map fun _ _ e => e
  | box j => intro v; simp only [run, hb]; exact (Like.refl _).map fun _ _ e => e
  | serve e h he hh =>
    intro v
    refine (Like.serve (t := Same) (fun x s s' t => ?_) (he v.fst) (v.snd, 0) (v.snd, 0) rfl).map fun a b h => ?_
    · cases x with
      | inl x =>
        have : s.1 = s'.1 := t
        simp only [this]
        exact (hh _).map fun a b e => by have : a.1 = b.1 := e; simp [Same, this]
      | inr z => exact (Like.refl _).map fun a b e => ⟨e, t⟩
    · have h1 : a.1.1 = b.1.1 := h.1
      have h2 : a.2.1 = b.2.1 := h.2
      simp [Same, h1, h2]
section
variable {I I' : Type} [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q']
  [∀ x, Data (R' x)] [Data α'] [Nonempty α']
theorem link_eq {E E' : Library} (hl : E.law = E'.law) (hb : E.box = E'.box) (c : Code) (v : Val) (f : Val → β) :
    (fun r => f r.1) <$> (link E c v : Low R' _) = (fun r => f r.1) <$> link E' c v :=
  (((run_like hl hb c v).via _).map fun _ _ e => congrArg f e).eq
theorem layer_eq {E E' : Library} (hl : E.law = E'.law) (hb : E.box = E'.box) (M : Reduction) (o : Q → Bool) :
    (M.layer E o : Layer I R α I' R' α') = M.layer E' o := by
  unfold Reduction.layer
  congr 1
  · rw [hl]
  · funext i; exact link_eq hl hb _ _ fun r => (decode r.fst, r.snd)
  · funext x s; split
    · exact link_eq hl hb _ _ fun r => (decode r, s)
    · exact link_eq hl hb _ _ fun r => (decode r.fst, r.snd)
  · funext a s; exact link_eq hl hb _ _ decode
end
end Cost.Unpriced
