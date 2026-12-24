import Nunatak.Engine.Keygen.Proof.Bind.Step
/-! # Two hosts in step until an event is lost, and a value drawn before the run -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Whole
variable {Q Q' α β γ σ τ V : Type} {R : Q → Type} {R' : Q' → Type}

/-- The two programs make the same draws and calls, and end with related results. -/
inductive Lock (Rel : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : Rel a b → Lock Rel (.ret a) (.ret b)
  | draw {γ : Type} (l : PMF γ) {k k'} : (∀ x, Lock Rel (k x) (k' x)) → Lock Rel (.draw l k) (.draw l k')
  | ask (x : Q) {k k'} : (∀ r, Lock Rel (k r) (k' r)) → Lock Rel (.ask x k) (.ask x k')
variable {Rel : α → β → Prop}
theorem Lock.pure {a : α} {b : β} (h : Rel a b) : Lock Rel (pure a : Prog Q R α) (pure b) := .ret h
theorem Lock.same {P : γ → Prop} {q : Prog Q R γ} (hq : Leaves P q) {f : γ → Prog Q R α} {g : γ → Prog Q R β}
    (h : ∀ x, P x → Lock Rel (f x) (g x)) : Lock Rel (q >>= f) (q >>= g) := by
  induction q with
  | ret a => exact h a hq
  | draw l k ih => exact .draw l fun b => ih b (hq b)
  | ask x k ih => exact .ask x fun b => ih b (hq b)
theorem Lock.maps {P : γ → Prop} {q : Prog Q R γ} (hq : Leaves P q) {f : γ → α} {g : γ → β}
    (h : ∀ x, P x → Rel (f x) (g x)) : Lock Rel (f <$> q) (g <$> q) :=
  Lock.same (f := fun x => Pure.pure (f x)) (g := fun x => Pure.pure (g x)) hq fun x hx => .ret (h x hx)
theorem Lock.all (q : Prog Q R γ) {f : γ → α} {g : γ → β} (h : ∀ x, Rel (f x) (g x)) : Lock Rel (f <$> q) (g <$> q) :=
  Lock.maps (leaves_all (P := fun _ => True) (fun _ => trivial) q) fun x _ => h x
theorem Lock.flip {p : Prog Q R α} {p' : Prog Q R β} (h : Lock Rel p p') : Lock (fun b a => Rel a b) p' p := by
  induction h with
  | ret h => exact .ret h
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem Lock.mono {Rel' : α → β → Prop} {p : Prog Q R α} {p' : Prog Q R β} (h : Lock Rel p p') (e : ∀ a b, Rel a b → Rel' a b) :
    Lock Rel' p p' := by
  induction h with
  | ret h => exact .ret (e _ _ h)
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem Lock.and {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {p' : Prog Q R β} (h : Lock Rel p p') (hp : Leaves P p)
    (hp' : Leaves P' p') : Lock (fun a b => Rel a b ∧ P a ∧ P' b) p p' := by
  induction h with
  | ret h => exact .ret ⟨h, hp, hp'⟩
  | draw l _ ih => exact .draw l fun x => ih x (hp x) (hp' x)
  | ask x _ ih => exact .ask x fun r => ih r (hp r) (hp' r)
theorem Lock.le {p : Prog Q R α} {p' : Prog Q R β} (h : Lock Rel p p') {f : α → Prog Q R Prop} {g : β → Prog Q R Prop}
    (e : ∀ a b, Rel a b → (f a).Below (g b)) : (p >>= f).Below (p' >>= g) := by
  induction h with
  | ret h => exact e _ _ h
  | draw l _ ih => exact Prog.Below.right (sample l) ih
  | ask x _ ih => exact Prog.Below.right (call x) ih
/-- Two hosts keep their invariants. From related states they answer in step, or the first reaches a state in which the event
is lost for good. Then the first event is at most as likely as the second. -/
theorem until_lost {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {I Lost : σ → Prop}
    {I' : τ → Prop} {Near : σ → τ → Prop} {E : α → σ → Prop} {E' : α → τ → Prop}
    (inv : ∀ x s, I s → Leaves (fun y => I y.2 ∧ (Lost s → Lost y.2)) (h x s)) (inv' : ∀ x t, I' t → Leaves (fun y => I' y.2) (h' x t))
    (step : ∀ x s t, I s → I' t → Near s t →
      Lock (fun y y' => y.1 = y'.1 ∧ Near y.2 y'.2) (h x s) (h' x t) ∨ Leaves (fun y => Lost y.2) (h x s))
    (lost : ∀ a s, I s → Lost s → ¬ E a s) (last : ∀ a s t, Near s t → E a s → E' a t) (p : Prog Q R α) {s : σ} {t : τ}
    (hs : I s) (ht : I' t) (n : Near s t) :
    ((fun y => E y.1 y.2) <$> p.serve h s).Below ((fun y => E' y.1 y.2) <$> p.serve h' t) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact Prog.Below.pure (last a s t n)
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind]
    exact Prog.Below.right _ fun b => ih b hs ht n
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind]
    rcases step x s t hs ht n with a | a
    · refine (a.and (inv x s hs) (inv' x t ht)).le ?_
      rintro ⟨r, s'⟩ ⟨r', t'⟩ ⟨⟨rfl, n'⟩, i, i'⟩
      exact ih r i.1 i' n'
    · refine (below_of_leaves.2 ?_).trans (false_below _)
      refine leaves_bind (P := fun y => I y.2 ∧ Lost y.2) (leaves_mono (leaves_and (inv x s hs) a) fun _ e => ⟨e.1.1, e.2⟩)
        fun y hy => leaves_map _ (leaves_mono
        (leaves_serve (Inv := fun s => I s ∧ Lost s) (fun x s hs => leaves_mono (inv x s hs.1) fun _ e => ⟨e.1, e.2 hs.2⟩) _ hy)
        fun z hz => lost _ _ hz.1 hz.2)
/-- The host `h' v` differs from `h` in one step alone, after which `Before` fails for good, and there `h` answers as `h' v` for a
drawn `v`. Then the value may be drawn before the run. -/
theorem early_run {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : V → (x : Q) → σ → Prog Q' R' (R x × σ)} (ν : PMF V)
    (Before : σ → Prop) (after : ∀ x s, ¬ Before s → (∀ v, h' v x s = h x s) ∧ Leaves (fun y => ¬ Before y.2) (h x s))
    (before : ∀ x s, Before s → (∀ v, h' v x s = h x s) ∨ (h x s).Same (sample ν >>= fun v => h' v x s) ∧
      ∀ v, Leaves (fun y => ¬ Before y.2) (h' v x s)) (p : Prog Q R α) (s : σ) :
    (p.serve h s).Same (sample ν >>= fun v => p.serve (h' v) s) := by
  have late (v : V) (p : Prog Q R α) {s : σ} (hs : ¬ Before s) : p.serve (h' v) s = p.serve h s := by
    induction p using Prog.induction_do generalizing s with
    | hp a => rfl
    | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, ih _ hs]
    | hc x k ih =>
      simp only [serve_seq, serve_call, (after x s hs).1]
      exact bind_congr_leaves (after x s hs).2 fun r hr => ih r.1 hr
  induction p using Prog.induction_do generalizing s with
  | hp a => exact (Prog.Same.sample_const _ _).symm
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left]
    exact (Prog.Same.right _ fun b => ih b s).trans (Prog.Same.sample_swap _ _ _)
  | hc x k ih =>
    simp only [serve_seq, serve_call]
    have still (e : ∀ v, h' v x s = h x s) : (h x s >>= fun r => (k r.1).serve h r.2).Same
        (sample ν >>= fun v => h' v x s >>= fun r => (k r.1).serve (h' v) r.2) := by
      simp only [e]
      exact (Prog.Same.right _ fun r : R x × σ => ih r.1 r.2).trans (Prog.Same.sample_comm _ _ _).symm
    by_cases b : Before s
    · rcases before x s b with e | ⟨e, l⟩
      · exact still e
      · refine (e.left _).trans (.of_eq ?_)
        rw [bind_assoc]
        exact congrArg _ (funext fun v => bind_congr_leaves (l v) fun r hr => (late v _ hr).symm)
    · exact still (after x s b).1
end Nunatak.Engine.Keygen.Bind
