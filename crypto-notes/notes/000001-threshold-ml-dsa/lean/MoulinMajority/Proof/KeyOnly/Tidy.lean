import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Gauss.Four.Base
import Moulin.Proof.Signer.Whole.Base
open Common.Hop
noncomputable section
namespace Shared.Gauss.Tidy
open Classical Function Shared.Games Common Shared.Gauss.Four
open scoped ENNReal
variable {I Q Q' Z σ α β I' α' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

def Tidy' (P : Q → Prop) (E : α → Prop) : Prog Q R α → Prop
  | .ret a => E a
  | .draw _ k => ∀ b, Tidy' P E (k b)
  | .ask x k => P x ∧ ∀ r, Tidy' P E (k r)
variable {P : Q → Prop} {P' : Q' → Prop} {E : α → Prop} {E' : β → Prop}
theorem tidy_bind' {p : Prog Q R α} {f : α → Prog Q R β} (h : Tidy' P E p) (h' : ∀ a, E a → Tidy' P E' (f a)) : Tidy' P E' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem tidy_map' {p : Prog Q R α} {f : α → β} (h : Tidy' P E p) (h' : ∀ a, E a → E' (f a)) : Tidy' P E' (f <$> p) :=
  tidy_bind' (f := fun a => pure (f a)) h h'
theorem tidy_any' (p : Prog Q R α) : Tidy' (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem tidy_serve' {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop} (step : ∀ x s, P x → Inv s → Tidy' P' (Inv ·.2) (h x s))
    {p : Prog Q R α} (hp : Tidy' P E p) (s : σ) (hs : Inv s) : Tidy' P' (fun r => E r.1 ∧ Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨hp, hs⟩
  | draw q k ih => exact fun b => ih b (hp b) s hs
  | ask x k ih => exact tidy_bind' (step x s hp.1 hs) fun r hr => ih r.1 (hp.2 _) r.2 hr
theorem tidy_aside' (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (hp : Tidy' (Sum.elim P fun _ => True) E p) :
    Tidy' P E (aside ν p) := by
  refine tidy_map' (tidy_serve' (Inv := fun _ => True) (fun x T hx _ => ?_) hp _ trivial) fun _ h => h.1
  cases x with
  | inl x => exact ⟨hx, fun _ => trivial⟩
  | inr z => simp only [keeps]; split; exacts [trivial, fun _ => trivial]
theorem tidy_run' (L : Layer I R α I' R' α') {E' : α' → Prop} (Inv : L.σ → Prop) {A : I → Prog Q R α}
    (first : ∀ i, Tidy' (Sum.elim P' fun _ => True) (Inv ·.2) (L.first i))
    (step : ∀ x s, Inv s → Tidy' (Sum.elim P' fun _ => True) (Inv ·.2) (L.host x s))
    (last : ∀ a s, E a → Tidy' (Sum.elim P' fun _ => True) E' (L.last a s)) (hA : ∀ i, Tidy' (fun _ => True) E (A i)) (i : I') :
    Tidy' P' E' (L.run A i) :=
  tidy_aside' _ (tidy_bind' (first i) fun y hy => tidy_bind' (tidy_serve' (fun x s _ => step x s) (hA y.1) y.2 hy) fun r hr => last r.1 r.2 hr.1)
theorem tidy_free' (p : Prog (Q ⊕ Z) (Two R V) α) : Tidy' (Sum.elim (fun _ => True) fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨by cases x <;> trivial, ih⟩
theorem ends_serve'' {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)} {Inv : σ → Prop}
    (step : ∀ x s, P x → Inv s → Ends g (h x s) (Inv ·.2)) {p : Prog Q R α} (hp : Tidy' P E p) (s : σ) (hs : Inv s) :
    Ends g (p.serve h s) fun r => E r.1 ∧ Inv r.2 := by
  induction p generalizing s with
  | ret a => exact ends_pure ⟨hp, hs⟩
  | draw q k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (hp b) s hs a hb
  | ask x k ih => exact ends_bind (step x s hp.1 hs) fun r hr => ih r.1 (hp.2 _) r.2 hr
theorem last_le'' [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l l' l'' : α → σ → Prog Z V Bool} (Inv : ((z : Z) → V z) → σ → Prop) (first : ∀ g, Ends g f (Inv g ·.2))
    (step : ∀ g x s, P x → Inv g s → Ends g (h x s) (Inv g ·.2))
    (last : ∀ g a s, E a → Inv g s → fixed g (l a s) true ≤ fixed g (l' a s) true + fixed g (l'' a s) true) {A : I → Prog Q R α}
    (hA : ∀ i, Tidy' P E (A i)) : (Game.on ν f h l).chance A ≤ (Game.on ν f h l').chance A + (Game.on ν f h l'').chance A := by
  rw [chance_on, chance_on, chance_on, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  have := lazy_le ν (play f h l A) (play f h l' A) (play f h l'' A) 1 0 fun g => by
    have e (l : α → σ → Prog Z V Bool) : fixed g (play f h l A) true =
        avg (fixed g (f >>= fun y => (A y.1).serve h y.2)) fun r => fixed g (l r.1 r.2) true := by
      rw [← bind_true, ← fixed_bind]; exact congrArg (fixed g · true) (Law.bind_assoc f _ _).symm
    rw [e, e, e, one_mul, add_zero]
    refine (avg_le_avg fun r hr => ?_).trans (mean_add _ _ _).le
    have := ends_bind (first g) (fun y hy => ends_serve'' (step g) (hA y.1) _ hy) r hr
    exact last g r.1 r.2 this.1 this.2
  simpa using this

def post' (R : Q → Type) (f : α → β) : Layer I R α I R β where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, ())
  host x s := .ask (.inl x) fun r => .ret (r, s)
  last a _ := pure (f a)
theorem post_run' (f : α → β) (A : I → Prog Q R α) : (post' R f).run A = fun i => f <$> A i := by
  funext i
  show aside _ ((A i).serve (post' (I := I) R f).host () >>= fun r => pure (f r.1)) = _
  generalize A i = p
  unfold aside
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem bounds_map' {v : Gains} {o : Q → Bool} {A : I → Prog Q R α} {M : ℕ} (f : α → β) (hv : v.Bounds o A) (hM : Sends o A M) :
    v.Bounds o fun i => f <$> A i := by
  have p := tools.passes _ _ _ _ _ _ _ _ (post' (I := I) R f) o o id fun x s hx =>
    ⟨.ask (.inl x) .ret, rfl, fun k => ⟨hx, le_rfl, fun _ => trivial⟩⟩
  have w := (tools.owns _ _ _ _ _ _ _ _ (post' (I := I) R f) o (onBelow o) A M hM).1 (fun _ => True) 0
    ⟨fun _ => trivial, fun x s hx _ => ⟨by show (o x).toNat ≤ 0; simp [hx], fun _ => trivial⟩, fun _ _ _ => trivial⟩
  have := p.1 ⟨()⟩ A v _ w hv
  rw [post_run', zero_mul] at this
  exact this
theorem on_map' (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : β → σ → Prog Z V Bool)
    (t : α → β) (A : I → Prog Q R α) : (Game.on ν f h l).chance (fun i => t <$> A i) = (Game.on ν f h fun a => l (t a)).chance A := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) (congrArg (f >>= ·) (funext fun y => ?_))
  show (A y.1 >>= fun a => pure (t a)).serve h y.2 >>= _ = _
  rw [Moulin.Proof.Up.serve_bind]
  exact Law.bind_assoc _ _ _
end Shared.Gauss.Tidy
