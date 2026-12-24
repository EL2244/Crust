import LowerBounds.Generic.Outside.Statement
import LowerBounds.Exact.Proof.Law
import Common.Tools.OracleTable
import Common.Tools.Prog
/-! # General steps on runs -/
noncomputable section
namespace LowerBounds.Generic.Outside
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- A served run with no calls below is a run under the distributions of the replies. -/
theorem law_serve (h : (x : Q) → σ → Game (R x × σ)) (p : Prog Q R α) (s : σ) :
    law (p.serve h s) = lawWith (fun x s => law (h x s)) p s := by
  induction p generalizing s with
  | ret a => exact law_ret _
  | draw l k ih => exact (law_draw _ _).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih => exact (law_bind _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem pr_closed (p : Game Prop) : Env.closed.Pr p = (mean (law p) ind).toReal := by rw [mean_ind_true]; rfl
theorem mean_pure' (a : α) (F : α → ℝ≥0∞) : mean (law (pure a : Game α)) F = F a := by rw [law_pure, mean_pure]
theorem lawWith_closed (h : (x : Q) → σ → PMF (R x × σ)) (p : Game α) (g : (x : Empty) → Prog Q R Unit) (s : σ) :
    lawWith h (p.via g) s = (law p).map (·, s) := by
  induction p with
  | ret a => rw [law_ret, PMF.pure_map]; rfl
  | draw l k ih => rw [law_draw, PMF.map_bind]; exact congrArg _ (funext ih)
  | ask x k _ => exact x.elim
theorem via_closed (p : Game α) (g : (x : Empty) → Prog Q R Unit) (g' : (x : Q) → Prog Q' R' (R x))
    (g'' : (x : Empty) → Prog Q' R' Unit) : (p.via g).via g' = p.via g'' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k _ => exact x.elim
theorem via_same (p : Game α) (g : (x : Empty) → Game Unit) : p.via g = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k _ => exact x.elim
theorem serve_closed (p : Game α) (g : (x : Empty) → Prog Q R Unit) (h : (x : Q) → σ → Game (R x × σ)) (s : σ) :
    (p.via g).serve h s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b)
  | ask x k _ => exact x.elim
theorem calls_closed (o : Q → Bool) (p : Game α) (g : (x : Empty) → Prog Q R Unit) (n : ℕ) : (p.via g).Calls o n := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k _ => exact x.elim
/-- A host that only keeps notes leaves the result as it is. -/
theorem fst_serve (a : (x : Q) → R x) (u : Q → σ → σ) (p : Prog Q R α) (s : σ) :
    Prod.fst <$> p.serve (Q' := Q') (R' := R') (fun x s => pure (a x, u x s)) s = p.via fun x => pure (a x) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact ih _ _

/-- Two hosts that agree until the first is bad, for a test that is zero on bad states. -/
theorem upto_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Bad : σ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (step : ∀ x s t, Rel s t → ∀ (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      (∀ r s', Bad s' → F (r, s') = 0) → mean (h x s) F ≤ mean (h' x t) F')
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (zero : ∀ a s, Bad s → φ (a, s) = 0) (le : ∀ a s t, Rel s t → φ (a, s) ≤ φ' (a, t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) : mean (lawWith h p s) φ ≤ mean (lawWith h' p t) φ' := by
  induction p generalizing s t with
  | ret a => simpa only [lawWith, mean_pure] using le a s t hs
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine step x s t hs _ _ (fun r s' t' h => ih r h) fun r s' hb => le_antisymm (mean_le _ fun y hy => ?_) zero_le
    exact (zero y.1 y.2 (lawWith_inv (Inv := Bad) stays (k r) hb y hy)).le

/-- Actions in a row, each with one value and a fact that later actions keep. -/
theorem each_notes {n : ℕ} (h : (x : Q) → σ → PMF (R x × σ)) (f : Fin n → Prog Q R α) (v : Fin n → α) {Le : σ → σ → Prop}
    (refl : ∀ s, Le s s) (trans : ∀ {a b c}, Le a b → Le b c → Le a c) (P : Fin n → σ → Prop)
    (keep : ∀ i a b, Le a b → P i a → P i b)
    (e : ∀ i s, ∀ r ∈ (lawWith h (f i) s).support, r.1 = v i ∧ Le s r.2 ∧ P i r.2) (s : σ) :
    ∀ r ∈ (lawWith h (each n f) s).support, r.1 = v ∧ Le s r.2 ∧ ∀ i, P i r.2 := by
  induction n generalizing s with
  | zero => intro r hr; rw [each_zero, mem_lawWith_pure] at hr; subst hr; exact ⟨Subsingleton.elim _ _, refl _, fun i => i.elim0⟩
  | succ n ih =>
    intro r hr
    rw [each_succ, mem_lawWith_seq] at hr
    obtain ⟨x, hx, hr⟩ := hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [mem_lawWith_pure] at hr
    obtain ⟨a1, a2, a3⟩ := e 0 s x hx
    obtain ⟨b1, b2, b3⟩ := ih _ (fun i => v i.succ) (fun i => P i.succ) (fun i => keep _) (fun i => e _) _ y hy
    subst hr
    refine ⟨?_, trans a2 b2, fun i => Fin.cases (keep _ _ _ b2 a3) b3 i⟩
    show Fin.cons x.1 y.1 = v
    rw [a1, b1]; exact Fin.cons_self_tail v
theorem calls_sum {o : Q → Bool} {k : ℕ} {f : Fin k → Prog Q R α} {n : Fin k → ℕ} (h : ∀ i, (f i).Calls o (n i)) :
    (each k f).Calls o (∑ i, n i) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [each_succ, Fin.sum_univ_succ]
    exact (h 0).bind fun _ => Prog.Calls.bind (b := 0) (ih fun i => h i.succ) fun _ => trivial

end LowerBounds.Generic.Outside
