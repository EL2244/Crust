import AllLive.Proof.Tools.Leaves
import Common.Tools.Same
/-! # A value drawn at the start, or at the one step that reads it

A host family `he v` reads the value `v` at one step (a trigger) and no other. Drawing `v` at the start and serving a
program with `he v` has the distribution of serving it with the host `hl` that draws the value at the trigger. -/
noncomputable section
namespace AllLive.Proof
open Classical Common
variable {Q Z α β γ σ : Type} {R : Q → Type} {V : Z → Type}

theorem lawWith_leaves {τ : Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → τ → PMF (R x × τ)) (t : τ) :
    ∀ r ∈ (lawWith g p t).support, P r.1 := by
  induction p generalizing t with
  | ret a => intro r hr; simp only [lawWith, PMF.mem_support_pure_iff] at hr; subst hr; exact h
  | draw q k ih => intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr; obtain ⟨b, -, hb⟩ := hr; exact ih b (h b) t r hb
  | ask x k ih =>
    intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨y, -, hy⟩ := hr; exact ih y.1 (h y.1) y.2 r hy
/-- A bind whose second parts agree on the leaves of the first. -/
theorem same_right_on {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) {f f' : α → Prog Q R β}
    (e : ∀ a, P a → (f a).Same (f' a)) : (p >>= f).Same (p >>= f') := fun τ g t => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (lawWith_leaves hp g t r hr) τ g r.2

theorem bind_congr_leaves {Q' γ δ : Type} {R' : Q' → Type} {P : γ → Prop} {p : Prog Q' R' γ} {f f' : γ → Prog Q' R' δ}
    (hp : Leaves P p) (e : ∀ a, P a → f a = f' a) : p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a hp
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (hp b))
variable (μ : PMF β) (he : β → (x : Q) → σ → Prog Z V (R x × σ)) (hl : (x : Q) → σ → Prog Z V (R x × σ))
  (Trig : Q → σ → Prop) (Done : σ → Prop)
/-- What the early and late hosts must meet. -/
structure EarlyLate : Prop where
  done : ∀ x s, Done s → (∀ v, he v x s = hl x s) ∧ Leaves (fun r => Done r.2) (hl x s)
  quiet : ∀ x s, ¬ Done s → ¬ Trig x s → (∀ v, he v x s = hl x s) ∧ Leaves (fun r => ¬ Done r.2) (hl x s)
  trig : ∀ x s, ¬ Done s → Trig x s → (hl x s).Same (sample μ >>= fun v => he v x s) ∧ ∀ v, Leaves (fun r => Done r.2) (he v x s)
variable {μ he hl Trig Done}
theorem serve_done (h : EarlyLate μ he hl Trig Done) (p : Prog Q R α) (v : β) :
    ∀ s, Done s → p.serve (he v) s = p.serve hl s := by
  induction p with
  | ret a => intro s _; rfl
  | draw q k ih => intro s d; exact congrArg _ (funext fun b => ih b s d)
  | ask x k ih =>
    intro s d
    show (he v x s >>= fun r => (k r.1).serve (he v) r.2) = hl x s >>= fun r => (k r.1).serve hl r.2
    rw [(h.done x s d).1 v]
    exact bind_congr_leaves (h.done x s d).2 fun r hr => ih r.1 r.2 hr
/-- The early draw has the law of the late one. -/
theorem serve_early (h : EarlyLate μ he hl Trig Done) (p : Prog Q R α) :
    ∀ s, ¬ Done s → (sample μ >>= fun v => p.serve (he v) s).Same (p.serve hl s) := by
  induction p with
  | ret a => intro s _; exact Prog.Same.sample_const _ _
  | draw q k ih =>
    intro s d
    show (sample μ >>= fun v => sample q >>= fun b => (k b).serve (he v) s).Same (sample q >>= fun b => (k b).serve hl s)
    exact (Prog.Same.sample_swap μ q _).trans (Prog.Same.right _ fun b => ih b s d)
  | ask x k ih =>
    intro s d
    show (sample μ >>= fun v => he v x s >>= fun r => (k r.1).serve (he v) r.2).Same (hl x s >>= fun r => (k r.1).serve hl r.2)
    by_cases t : Trig x s
    · obtain ⟨same, lv⟩ := h.trig x s d t
      have e : (sample μ >>= fun v => he v x s >>= fun r => (k r.1).serve (he v) r.2) =
          (sample μ >>= fun v => he v x s >>= fun r => (k r.1).serve hl r.2) :=
        congrArg _ (funext fun v => bind_congr_leaves (lv v) fun r hr => serve_done h _ v r.2 hr)
      rw [e, show (sample μ >>= fun v => he v x s >>= fun r => (k r.1).serve hl r.2) =
        ((sample μ >>= fun v => he v x s) >>= fun r => (k r.1).serve hl r.2) from (Law.bind_assoc _ _ _).symm]
      exact Prog.Same.left same.symm _
    · obtain ⟨eq, lv⟩ := h.quiet x s d t
      simp only [eq]
      exact (Prog.Same.sample_comm μ (hl x s) _).trans (same_right_on lv fun r hr => ih r.1 r.2 hr)
end AllLive.Proof
