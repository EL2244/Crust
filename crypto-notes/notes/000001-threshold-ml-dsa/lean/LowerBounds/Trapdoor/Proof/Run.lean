import LowerBounds.Trapdoor.Proof.Fano
import Common.Laws
/-! # Runs beside a signing oracle

The distribution of a program served by one signer's oracle, with the log of its requests, and how means pass through
such runs. Also three facts on distributions: two draws commute, one of several independent draws may be made again
last, and a pair may be drawn in two steps. -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
open scoped ENNReal
variable {α β : Type} {Γ : Scheme}

theorem ex_comm (p : PMF α) (q : PMF β) (F : α → β → ℝ≥0∞) :
    (ex p fun a => ex q fun b => F a b) = ex q fun b => ex p fun a => F a b := by
  simp only [ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; congr 1; ext b; congr 1; ext a; ring
theorem bind_apply_ex (p : PMF α) (f : α → PMF β) (b : β) : p.bind f b = ex p fun a => f a b := rfl
theorem ex_bool (q : PMF Bool) (F : Bool → ℝ≥0∞) : ex q F = q true * F true + q false * F false := by
  rw [ex, tsum_fintype, Fintype.sum_bool]
theorem each_succ (n : ℕ) (f : Fin (n + 1) → PMF β) : (each (n + 1) f : PMF _) =
    (f 0).bind fun a => (each n fun i => f i.succ).bind fun v => PMF.pure (Fin.cons a v) := rfl

/-- One of several independent draws may be made again, last. What stood at its place before does not matter. -/
theorem ex_each_again : ∀ (n : ℕ) (f g : Fin n → PMF β) (j : Fin n) (_ : ∀ i, i ≠ j → g i = f i)
    (F : (Fin n → β) → ℝ≥0∞), ex (each n f) F = ex (each n g) fun σ => ex (f j) fun s => F (update σ j s)
  | 0, _, _, j, _, _ => j.elim0
  | n + 1, f, g, j, h, F => by
    rw [each_succ, each_succ]
    simp only [ex_bind, ex_pure]
    refine Fin.cases (motive := fun j => (∀ i, i ≠ j → g i = f i) → _ = ex (g 0) fun a => ex _ fun v =>
      ex (f j) fun s => F (update (Fin.cons a v) j s)) (fun h => ?_) (fun j' h => ?_) j h
    · have e : (fun i : Fin n => g i.succ) = fun i => f i.succ := funext fun i => h _ (Fin.succ_ne_zero i)
      simp only [Fin.update_cons_zero, ex_const, e]
      exact ex_comm _ _ _
    · rw [h 0 (Fin.succ_ne_zero j').symm]
      congr 1; funext a
      simp only [← Fin.cons_update]
      exact ex_each_again n _ _ j' (fun i hi => h _ fun e => hi (Fin.succ_injective _ e)) fun v => F (Fin.cons a v)
theorem ex_each_at (n : ℕ) (f : Fin n → PMF β) (j : Fin n) (G : β → ℝ≥0∞) :
    (ex (each n f) fun σ => G (σ j)) = ex (f j) G := by
  rw [ex_each_again n f f j fun _ _ => rfl]; simp only [update_self, ex_const]

/-- The distribution of the second part of a pair, given its first part. -/
def post (p : PMF (α × β)) (a : α) : PMF β :=
  if h : ∑' b, p (a, b) = 0 then p.map Prod.snd else
    PMF.normalize (fun b => p (a, b)) h (ne_top_of_le_ne_top p.tsum_coe_ne_top (by
      rw [ENNReal.tsum_prod']; exact ENNReal.le_tsum (f := fun a => ∑' b, p (a, b)) a))
theorem map_fst_apply (p : PMF (α × β)) (a : α) : p.map Prod.fst a = ∑' b, p (a, b) := by
  rw [apply_eq_ex, ex_map, ex, ENNReal.tsum_prod', tsum_eq_single a fun a' h => by simp [h]]
  simp
/-- A pair may be drawn in two steps. -/
theorem ex_post (p : PMF (α × β)) (F : α × β → ℝ≥0∞) :
    (ex (p.map Prod.fst) fun a => ex (post p a) fun b => F (a, b)) = ex p F := by
  rw [ex, ex, ENNReal.tsum_prod']
  congr 1; funext a
  rw [map_fst_apply, ex, ← ENNReal.tsum_mul_left]
  congr 1; funext b
  unfold post
  split_ifs with h
  · rw [h, ENNReal.tsum_eq_zero.1 h b]; simp
  · have t : ∑' b, p (a, b) ≠ ∞ := ne_top_of_le_ne_top p.tsum_coe_ne_top (by
      rw [ENNReal.tsum_prod']; exact ENNReal.le_tsum (f := fun a => ∑' b, p (a, b)) a)
    rw [PMF.normalize_apply, ← mul_assoc, mul_comm (p (a, b)), ← mul_assoc, ENNReal.mul_inv_cancel h t, one_mul]

/-! ## Programs with no calls -/
theorem distr_eq (p : Prog Empty (fun _ => Unit) α) : distr p = (lawWith Env.closed.answer p ()).map Prod.fst :=
  PMF.pure_bind _ _
theorem distr_ret (a : α) : distr (.ret a) = PMF.pure a := by rw [distr_eq]; exact PMF.pure_map _ _
theorem distr_bind (p : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
    distr (p.bind f) = (distr p).bind fun a => distr (f a) := by
  simp only [distr_eq]
  refine (congrArg (PMF.map Prod.fst) (lawWith_bind p f _)).trans ((PMF.map_bind ..).trans ?_)
  rw [PMF.bind_map]; rfl
theorem distr_draw (q : PMF α) (k : α → Prog Empty (fun _ => Unit) β) :
    distr (.draw q k) = q.bind fun a => distr (k a) := by
  simp only [distr_eq]; exact PMF.map_bind _ _ _
/-- A verdict joined with a fact. -/
theorem distr_and (p : Prog Empty (fun _ => Unit) Prop) (P : Prop) :
    distr (p.bind fun v => .ret (v ∧ P)) True = if P then distr p True else 0 := by
  split_ifs with h
  · simp only [h, and_true]; rw [bind_ret]
  · simp only [h, and_false]; rw [distr_bind]; simp only [distr_ret, PMF.bind_const]; simp [PMF.pure_apply]

/-! ## Runs with a log -/
/-- The signing oracle's log. -/
abbrev Log (Γ : Scheme) := List (Bytes × Option Γ.Sig)
/-- The result and the log of a program that the signer with the key `sk` serves, from the log `l`. -/
def runs (sk : Γ.SK) (p : Asks Γ α) (l : Log Γ) : PMF (α × Log Γ) := distr (p.serve (Γ.oracle sk) l)
variable (sk : Γ.SK)
theorem runs_ret (a : α) (l : Log Γ) : runs sk (.ret a) l = PMF.pure (a, l) := distr_ret _
theorem runs_bind (p : Asks Γ α) (f : α → Asks Γ β) (l : Log Γ) :
    runs sk (p.bind f) l = (runs sk p l).bind fun r => runs sk (f r.1) r.2 := by
  rw [runs, Law.serve_bind, distr_bind]; rfl
theorem runs_draw (q : PMF α) (k : α → Asks Γ β) (l : Log Γ) :
    runs sk (.draw q k) l = q.bind fun a => runs sk (k a) l := distr_draw _ _
theorem runs_ask (m : Bytes) (k : Option Γ.Sig → Asks Γ β) (l : Log Γ) :
    runs sk (.ask (Sum.inr m) k) l = (distr (Γ.sign sk m)).bind fun s => runs sk (k s) ((m, s) :: l) := by
  have : Prog.serve (Γ.oracle sk) (.ask (Sum.inr m) k : Asks Γ β) l =
      ((Γ.sign sk m).bind fun s => .ret (s, (m, s) :: l)).bind fun r => (k r.1).serve (Γ.oracle sk) r.2 := rfl
  rw [runs, this, Law.bind_assoc, distr_bind]; rfl
/-- A run only adds to the log, and what it adds and returns does not depend on the log. -/
theorem runs_append (p : Asks Γ α) (l : Log Γ) : runs sk p l = (runs sk p []).map fun r => (r.1, r.2 ++ l) := by
  induction p generalizing l with
  | ret a => rw [runs_ret, runs_ret, PMF.pure_map]; rfl
  | draw q k ih => rw [runs_draw, runs_draw, PMF.map_bind]; exact congrArg _ (funext fun b => ih b l)
  | ask x k ih =>
    rcases x with e | m
    · exact e.elim
    · rw [runs_ask, runs_ask, PMF.map_bind]
      refine congrArg _ (funext fun s => ?_)
      rw [ih s ((m, s) :: l), ih s [(m, s)], PMF.map_comp]
      congr 1; funext r; simp

end LowerBounds.Trapdoor
