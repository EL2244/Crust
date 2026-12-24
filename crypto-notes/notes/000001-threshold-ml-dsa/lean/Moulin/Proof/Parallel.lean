import Moulin.Proof.Uniform
/-! # Independent instances of a host, side by side

A bound for one instance holds in any context of other instances, since they read none of its state. -/
noncomputable section
namespace Moulin.Proof
open Classical Common Function
open scoped ENNReal
variable {Q σ σ' ι α : Type} {R : Q → Type}

/-- The chance that the program returns `True` beside the host `h`, from the state `s`. -/
def win (h : (x : Q) → σ → PMF (R x × σ)) (A : Prog Q R Prop) (s : σ) : ℝ≥0∞ := (lawWith h A s).map Prod.fst True
variable (h : (x : Q) → σ → PMF (R x × σ))
theorem win_ret (a : Prop) (s : σ) : win h (.ret a) s = PMF.pure a True := by rw [win, lawWith, PMF.pure_map]
theorem win_draw (p : PMF α) (k : α → Prog Q R Prop) (s : σ) : win h (.draw p k) s = mean p fun b => win h (k b) s := by
  rw [win, lawWith, PMF.map_bind, bind_apply_eq]; rfl
theorem win_ask (x : Q) (k : R x → Prog Q R Prop) (s : σ) :
    win h (.ask x k) s = mean (h x s) fun r => win h (k r.1) r.2 := by
  rw [win, lawWith, PMF.map_bind, bind_apply_eq]; rfl
theorem win_le_one (A : Prog Q R Prop) (s : σ) : win h A s ≤ 1 := PMF.coe_le_one _ _

/-- Two numbers differ by `ε` at most. -/
def Close (ε a b : ℝ≥0∞) : Prop := a ≤ b + ε ∧ b ≤ a + ε
theorem Close.rfl' {ε a b : ℝ≥0∞} (e : a = b) : Close ε a b := e ▸ ⟨le_self_add, le_self_add⟩
theorem Close.eq {a b : ℝ≥0∞} (c : Close 0 a b) : a = b := le_antisymm (by simpa using c.1) (by simpa using c.2)
theorem Close.trans {ε ε' a b c : ℝ≥0∞} (x : Close ε a b) (y : Close ε' b c) : Close (ε + ε') a c :=
  ⟨x.1.trans ((add_le_add_left y.1 _).trans_eq (by ring)), y.2.trans ((add_le_add_left x.2 _).trans_eq (by ring))⟩
theorem Close.mean {ε : ℝ≥0∞} (p : PMF α) {g g' : α → ℝ≥0∞} (c : ∀ a, Close ε (g a) (g' a)) :
    Close ε (mean p g) (mean p g') :=
  ⟨(mean_mono p fun a => (c a).1).trans_eq (by rw [mean_add, mean_const]),
    (mean_mono p fun a => (c a).2).trans_eq (by rw [mean_add, mean_const])⟩
theorem Close.real {ε a b : ℝ≥0∞} (c : Close ε a b) (ha : a ≤ 1) (hb : b ≤ 1) (hε : ε ≠ ⊤) :
    |a.toReal - b.toReal| ≤ ε.toReal := by
  have fa := ne_top_of_le_ne_top ENNReal.one_ne_top ha; have fb := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fb, hε⟩) c.1
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fa, hε⟩) c.2
  rw [ENNReal.toReal_add (by assumption) hε] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [DecidableEq ι]
/-- One instance of `h` for each index. -/
def par (x : ι × Q) (s : ι → σ) : PMF (R x.2 × (ι → σ)) := (h x.2 (s x.1)).map fun r => (r.1, update s x.1 r.2)

/-- A host that a second host follows under a map of states gives the same chances. -/
theorem win_par_embed (h' : (x : Q) → σ' → PMF (R x × σ')) (f : σ → σ')
    (hf : ∀ x s, h' x (f s) = (h x s).map fun r => (r.1, f r.2)) (A : Prog (ι × Q) (fun x => R x.2) Prop) (s : ι → σ) :
    win (par h') A (f ∘ s) = win (par h) A s := by
  induction A generalizing s with
  | ret a => rw [win_ret, win_ret]
  | draw p k ih => simp only [win_draw, ih]
  | ask x k ih => simp only [win_ask, par, mean_map, comp_apply, hf, ← comp_update, ih]

/-- Let the state of instance `i` be drawn from `μ` or from `μ'`. To bound the gap for all programs and all states of the
other instances, it is enough to treat one call of instance `i`. -/
theorem close_of_step (i : ι) (μ μ' : PMF σ) (ε : ℝ≥0∞)
    (step : ∀ (x : Q) (k : R x → Prog (ι × Q) (fun x => R x.2) Prop) (s : ι → σ),
      (∀ r s', Close ε (mean μ fun a => win (par h) (k r) (update s' i a)) (mean μ' fun a => win (par h) (k r) (update s' i a))) →
      Close ε (mean μ fun a => mean (h x a) fun r => win (par h) (k r.1) (update s i r.2))
        (mean μ' fun a => mean (h x a) fun r => win (par h) (k r.1) (update s i r.2)))
    (A : Prog (ι × Q) (fun x => R x.2) Prop) (s : ι → σ) :
    Close ε (mean μ fun a => win (par h) A (update s i a)) (mean μ' fun a => win (par h) A (update s i a)) := by
  induction A generalizing s with
  | ret a => exact .rfl' (by simp only [win_ret, mean_const])
  | draw p k ih =>
    simp only [win_draw]; rw [mean_comm μ, mean_comm μ']; exact .mean p fun b => ih b s
  | ask x k ih =>
    obtain ⟨j, x⟩ := x
    by_cases e : j = i
    · subst e
      simp only [win_ask, par, mean_map, update_self, update_idem]
      exact step x k s ih
    · simp only [win_ask, par, mean_map, update_of_ne e, update_comm (Ne.symm e)]
      rw [mean_comm μ, mean_comm μ']; exact .mean _ fun r => ih r.1 _

/-- The hybrid argument over `n` instances. -/
theorem close_all {n : ℕ} (a b : σ) (ε : ℝ≥0∞) (A : Prog (Fin n × Q) (fun x => R x.2) Prop)
    (one : ∀ i s, Close ε (win (par h) A (update s i a)) (win (par h) A (update s i b))) :
    Close (n * ε) (win (par h) A fun _ => a) (win (par h) A fun _ => b) := by
  have key (k : ℕ) (hk : k ≤ n) :
      Close (k * ε) (win (par h) A fun _ => a) (win (par h) A fun j => if j.val < k then b else a) := by
    induction k with
    | zero => exact .rfl' (by simp)
    | succ k ih =>
      have c := one ⟨k, hk⟩ fun j => if j.val < k then b else a
      have e1 : update (fun j : Fin n => if j.val < k then b else a) ⟨k, hk⟩ a = fun j => if j.val < k then b else a :=
        update_eq_self_iff.2 (by simp)
      have e2 : update (fun j : Fin n => if j.val < k then b else a) ⟨k, hk⟩ b = fun j => if j.val < k + 1 then b else a := by
        funext j
        by_cases e : j = ⟨k, hk⟩
        · subst e; simp
        · have : j.val ≠ k := fun x => e (Fin.ext x)
          rw [update_of_ne e]; exact if_congr (by omega) rfl rfl
      rw [e1, e2] at c
      simpa only [Nat.cast_succ, add_mul, one_mul] using (ih (by omega)).trans c
  simpa using key n le_rfl
end Moulin.Proof
