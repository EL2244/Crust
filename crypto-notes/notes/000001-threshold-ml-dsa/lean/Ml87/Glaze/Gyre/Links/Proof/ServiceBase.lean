import Ml87.Glaze.Gyre.Links.Statement.Provider
import Ml87.Glaze.Common.Tools.Coupled
-- A copy of `Gyre.Links.Proof.ServiceBase`, cut to what is used here, with no constant changed.
/-! # Programs with no calls, as distributions -/
noncomputable section
namespace Gyre.Links
open Common Classical Finset Function
open scoped ENNReal
variable {α β σ τ Q : Type} {R : Q → Type}

/-- The distribution of a program with no calls. -/
def dist (p : Prog Empty Nil α) : PMF α := fixed (fun _ => ()) p
@[simp] theorem dist_pure (a : α) : dist (pure a) = .pure a := rfl
theorem dist_bind (p : Prog Empty Nil α) (f : α → Prog Empty Nil β) : dist (p >>= f) = (dist p).bind fun a => dist (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => dist (f a)).symm
  | draw l k ih =>
    show l.bind (fun b => dist (k b >>= f)) = (l.bind fun b => dist (k b)).bind _
    rw [PMF.bind_bind]; exact congrArg _ (funext ih)
  | ask x k ih => exact x.elim
theorem dist_map (f : α → β) (p : Prog Empty Nil α) : dist (f <$> p) = (dist p).map f := by
  rw [← bind_pure_comp, dist_bind]; rfl
@[simp] theorem dist_sample (l : PMF α) : dist (sample l) = l := PMF.bind_pure _
@[simp] theorem closed_self (p : Prog Empty Nil α) : (closed p : Prog Empty Nil α) = p := by
  have : (fun x : Empty => (x.elim : Prog Empty Nil (Nil x))) = call := funext fun x => x.elim
  unfold closed; rw [this, via_self]
theorem via_closed {Q' : Type} {R' : Q' → Type} (p : Prog Empty Nil α) (h : (x : Q) → Prog Q' R' (R x)) :
    (closed p : Prog Q R α).via h = closed p := by
  unfold closed; rw [via_via]; congr 1; funext x; exact x.elim
theorem closed_serve {Q' : Type} {R' : Q' → Type} (p : Prog Empty Nil α) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    (closed p : Prog Q R α).serve h s = (·, s) <$> closed p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact x.elim
theorem dist_each {n : ℕ} (f : Fin n → Prog Empty Nil α) : dist (each n f) = each n fun i => dist (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, dist_bind, ih]; rfl
theorem dist_serve (h : (x : Q) → σ → Prog Empty Nil (R x × σ)) (p : Prog Q R α) (s : σ) :
    dist (p.serve h s) = lawWith (fun x s => dist (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih =>
    show dist (h x s >>= fun r => (k r.1).serve h r.2) = _
    rw [dist_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem pr_closed (p : Prog Empty Nil Prop) : Env.closed.Pr p = (mean (dist p) ind).toReal := by
  rw [mean_ind_true]; exact congrArg (fun l : PMF Prop => (l True).toReal) (Env.law_fixed _ p)

/-- Two hosts run alike until the second has won, and the event of the first needs that. -/
theorem mean_le_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop}
    {Won : τ → Prop} {φ : σ → Prop} (stay : ∀ x t, Won t → ∀ r ∈ (h' x t).support, Won r.2)
    (step : ∀ x s t, Rel s t → Coupled (fun r r' => Won r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (h x s) (h' x t))
    (fin : ∀ s t, Rel s t → ¬ φ s) (p : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) :
    mean (lawWith h p s) (fun r => ind (φ r.2)) ≤ mean (lawWith h' p t) fun r => ind (Won r.2) := by
  induction p generalizing s t with
  | ret a => simp [lawWith, ind_neg (fin s t hs)]
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (step x s t hs _ (fun a => mean (lawWith h' (k a.1) a.2) fun r => ind (Won r.2))
      (fun r => mean_ind_le_one _ _) fun r r' e => ?_).trans (by simp)
    rcases e with w | ⟨e, r₂⟩
    · exact (mean_ind_le_one _ _).trans (le_mean _ fun y hy => (ind_pos (lawWith_inv stay _ w y hy)).ge)
    · obtain ⟨a, s'⟩ := r; obtain ⟨a', t'⟩ := r'; cases e; exact ih a r₂
end Gyre.Links
