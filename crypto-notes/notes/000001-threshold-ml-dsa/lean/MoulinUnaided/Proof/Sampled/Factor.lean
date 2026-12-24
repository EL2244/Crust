import Common.Tools.Law
import Common.Tools.Ratio
import Common.Tools.Prog
/-! # Programs that run in step, with a factor for some draws -/
noncomputable section
namespace MoulinUnaided.Sampled
open Common Classical Function
open scoped ENNReal
variable {Q Q' α β α' β' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {k : ℝ≥0∞}

/-- `p` wins at most `c` times as often as `p'`, under every host. -/
def Below (c : ℝ≥0∞) (p p' : Prog Q R Prop) : Prop := ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ),
  mean (lawWith h p s) (fun r => ind r.1) ≤ c * mean (lawWith h p' s) fun r => ind r.1
/-- From a budget of `n` factors, the programs end in results that `T` relates with the budget that is left. -/
def Up (k : ℝ≥0∞) (T : ℕ → α → β → Prop) (n : ℕ) (p : Prog Q R α) (p' : Prog Q R β) : Prop :=
  ∀ (f : α → Prog Q R Prop) (f' : β → Prog Q R Prop), (∀ m a b, T m a b → Below (k ^ m) (f a) (f' b)) → Below (k ^ n) (p.bind f) (p'.bind f')
namespace Up
variable {T : ℕ → α → β → Prop} {U : ℕ → α' → β' → Prop} {n : ℕ} {p : Prog Q R α} {p' : Prog Q R β}
theorem ret {a b} (h : T n a b) : Up k T n (.ret a : Prog Q R α) (.ret b) := fun _ _ hf => hf n a b h
theorem bind {f : α → Prog Q R α'} {f' : β → Prog Q R β'} (s : Up k T n p p') (h : ∀ m a b, T m a b → Up k U m (f a) (f' b)) :
    Up k U n (p >>= f) (p' >>= f') := fun g g' hg => by
  show Below _ ((p.bind f).bind g) ((p'.bind f').bind g')
  rw [Prog.bind_assoc, Prog.bind_assoc]; exact s _ _ fun m a b t => h m a b t g g' hg
theorem weigh {γ : Type} {d d' : PMF γ} {c : ℕ} (r : RatioLe (k ^ c) d d') {f : γ → Prog Q R α} {f' : γ → Prog Q R β}
    (h : ∀ x, Up k T n (f x) (f' x)) : Up k T (n + c) (.draw d f) (.draw d' f') := fun g g' hg σ H s => by
  simp only [Prog.bind, lawWith, mean_bind]
  refine (mean_mono _ fun x _ => h x g g' hg σ H s).trans ?_
  rw [mean_mul, pow_add, mul_assoc]
  exact mul_le_mul_right (r.mean_le _) _
theorem draw {γ : Type} (d : PMF γ) {f : γ → Prog Q R α} {f' : γ → Prog Q R β} (h : ∀ x, Up k T n (f x) (f' x)) :
    Up k T n (.draw d f) (.draw d f') := weigh (c := 0) (by rw [pow_zero]; exact .refl d) h
theorem ask (x : Q) {f : R x → Prog Q R α} {f' : R x → Prog Q R β} (h : ∀ r, Up k T n (f r) (f' r)) :
    Up k T n (.ask x f) (.ask x f') := fun g g' hg σ H s => by
  simp only [Prog.bind, lawWith, mean_bind]
  exact (mean_mono _ fun r _ => h r.1 g g' hg σ H r.2).trans (mean_mul ..).le
theorem same (p : Prog Q R α) : Up k (fun m a b => m = n ∧ a = b) n p p := by
  induction p with
  | ret => exact ret ⟨rfl, rfl⟩
  | draw d f ih => exact draw d ih
  | ask x f ih => exact ask x ih
theorem serve {h : (x : Q') → σ → Prog Q R (R' x × σ)} {h' : (x : Q') → σ' → Prog Q R (R' x × σ')} {I : ℕ → σ → σ' → Prop}
    (step : ∀ x m s s', I m s s' → Up k (fun m r r' => r.1 = r'.1 ∧ I m r.2 r'.2) m (h x s) (h' x s')) (q : Prog Q' R' α) {s s'}
    (e : I n s s') : Up k (fun m r r' => r.1 = r'.1 ∧ I m r.2 r'.2) n (q.serve h s) (q.serve h' s') := by
  induction q generalizing n s s' with
  | ret => exact ret ⟨rfl, e⟩
  | draw d f ih => exact draw d fun c => ih c e
  | ask x f ih => exact (step x n s s' e).bind fun m r r' t => by rw [← t.1]; exact ih _ t.2
end Up
theorem Below.ret {c : ℝ≥0∞} (one : 1 ≤ c) {P P' : Prop} (h : P → P') : Below c (.ret P : Prog Q R Prop) (.ret P') := fun _ _ _ => by
  simp only [lawWith, mean_pure]
  exact (ind_mono h).trans (le_mul_of_one_le_left' one)
theorem Below.pr {c : ℝ} (hc : 0 ≤ c) {p p' : Prog Q R Prop} (h : Below (.ofReal c) p p') (E : Env Q R) : E.Pr p ≤ c * E.Pr p' := by
  refine (E.pr_le_of_law E hc le_rfl ?_).trans_eq (add_zero _)
  rw [E.law_true, E.law_true, ENNReal.ofReal_zero, add_zero, ← mean_mul]
  exact mean_mono _ fun s _ => h _ _ s
end MoulinUnaided.Sampled
