import Quantum.Proof.HidePlan
import Quantum.Proof.BaseForm
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Means under a host: the facts that the naming programs use -/
noncomputable section
namespace Quantum.Hiding.Naming
open Classical Common Matrix
open scoped ENNReal
variable {Q N α β γ σ : Type} {R : Q → Type} {S : Regs}
variable (h : (x : Q) → σ → PMF (R x × σ))

theorem lawWith_bind' (p : Prog Q R β) (K : β → Prog Q R γ) (s : σ) :
    lawWith h (p.bind K) s = (lawWith h p s).bind fun r => lawWith h (K r.1) r.2 := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r => lawWith h (K r.1) r.2).symm
  | draw p k ih => simp only [Prog.bind, lawWith, ih, PMF.bind_bind]
  | ask x k ih => simp only [Prog.bind, lawWith, ih, PMF.bind_bind]
theorem mean_ret (a : β) (s : σ) (φ : β × σ → ℝ≥0∞) : mean h (.ret a) s φ = φ (a, s) := avg_pure _ _
theorem mean_draw (p : PMF γ) (k : γ → Prog Q R β) (s : σ) (φ : β × σ → ℝ≥0∞) :
    mean h (.draw p k) s φ = ∑' b, p b * mean h (k b) s φ := avg_bind _ _ _
theorem mean_ask (x : Q) (k : R x → Prog Q R β) (s : σ) (φ : β × σ → ℝ≥0∞) :
    mean h (.ask x k) s φ = ∑' r, h x s r * mean h (k r.1) r.2 φ := avg_bind _ _ _
theorem mean_bind (p : Prog Q R β) (K : β → Prog Q R γ) (s : σ) (φ : γ × σ → ℝ≥0∞) :
    mean h (p.bind K) s φ = mean h p s fun r => mean h (K r.1) r.2 φ := by
  unfold mean
  rw [lawWith_bind']
  exact avg_bind _ _ _
theorem lawWith_each : ∀ (n : ℕ) (F : Fin n → Prog Q R β) (w : Fin n → β) (s : σ),
    (∀ i, lawWith h (F i) s = .pure (w i, s)) → lawWith h (each n F) s = .pure (w, s)
  | 0, F, w, s, _ => by
    have : w = Fin.elim0 := funext fun i => i.elim0
    subst this; rfl
  | n + 1, F, w, s, hF => by
    change lawWith h ((F 0).bind fun a => (each n fun i => F i.succ).bind fun v => .ret (Fin.cons (α := fun _ => β) a v)) s = _
    rw [lawWith_bind', hF 0, PMF.pure_bind]
    dsimp only
    rw [lawWith_bind', lawWith_each n (fun i => F i.succ) (fun i => w i.succ) s fun i => hF i.succ, PMF.pure_bind]
    change PMF.pure ((Fin.cons (α := fun _ => β) (w 0) fun i => w i.succ), s) = _
    exact congrArg (fun v => PMF.pure (v, s)) (Fin.cons_self_tail w)
theorem lawWith_every (f : S.X → Prog Q R S.V) (v : S.X → S.V) (s : σ) (hf : ∀ x, lawWith h (f x) s = .pure (v x, s)) :
    lawWith h (every f) s = .pure (v, s) := by
  change lawWith h ((each _ fun n => f ((Fintype.equivFin S.X).symm n)).bind fun w => .ret fun x => w (Fintype.equivFin S.X x)) s = _
  rw [lawWith_bind', lawWith_each h _ _ (fun n => v ((Fintype.equivFin S.X).symm n)) s fun n => hf _, PMF.pure_bind]
  change PMF.pure ((fun x => v ((Fintype.equivFin S.X).symm (Fintype.equivFin S.X x))), s) = _
  simp only [Equiv.symm_apply_apply]
theorem mean_every_bind (f : S.X → Prog Q R S.V) (v : S.X → S.V) (K : (S.X → S.V) → Prog Q R β) (s : σ)
    (φ : β × σ → ℝ≥0∞) (hf : ∀ x, lawWith h (f x) s = .pure (v x, s)) : mean h (every f >>= K) s φ = mean h (K v) s φ := by
  change mean h ((every f).bind K) s φ = _
  rw [mean_bind]
  unfold mean
  rw [lawWith_every h f v s hf]
  exact avg_pure _ _
theorem mass_shift (l : Finset (Fin S.K)) (v : S.X → S.V) (ψ : S.Basis → ℂ) : mass (shift l v ψ) = mass ψ :=
  Equiv.sum_comp (shiftPerm l v) fun z => ‖ψ z‖ ^ 2
theorem measured_some (ψ : S.Basis → ℂ) (z : S.Basis) : measured ψ (some z) * .ofReal (mass ψ) = .ofReal (‖ψ z‖ ^ 2) := by
  by_cases hψ : ψ = 0
  · simp [hψ]
  have hp : 0 < mass ψ := mass_pos.2 hψ
  have e : ∑ y : Option S.Basis, (y.elim 0 fun z => ENNReal.ofReal (‖ψ z‖ ^ 2 / mass ψ)) = 1 := by
    rw [Fintype.sum_option]
    simp only [Option.elim, zero_add]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (sq_nonneg _) hp.le, ← Finset.sum_div]
    rw [show (∑ z, ‖ψ z‖ ^ 2) = mass ψ from rfl, div_self hp.ne', ENNReal.ofReal_one]
  have hm : measured ψ = PMF.ofFintype (fun y : Option S.Basis => y.elim 0 fun z => ENNReal.ofReal (‖ψ z‖ ^ 2 / mass ψ)) e := by
    unfold measured; exact dif_pos e
  rw [hm, PMF.ofFintype_apply]
  change ENNReal.ofReal (‖ψ z‖ ^ 2 / mass ψ) * _ = _
  rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hp.le), div_mul_cancel₀ _ hp.ne']
theorem measured_none (ψ : S.Basis → ℂ) : measured ψ none * .ofReal (mass ψ) = 0 := by
  by_cases hψ : ψ = 0
  · simp [hψ]
  have hp : 0 < mass ψ := mass_pos.2 hψ
  have e : ∑ y : Option S.Basis, (y.elim 0 fun z => ENNReal.ofReal (‖ψ z‖ ^ 2 / mass ψ)) = 1 := by
    rw [Fintype.sum_option]
    simp only [Option.elim, zero_add]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (sq_nonneg _) hp.le, ← Finset.sum_div]
    rw [show (∑ z, ‖ψ z‖ ^ 2) = mass ψ from rfl, div_self hp.ne', ENNReal.ofReal_one]
  have hm : measured ψ = PMF.ofFintype (fun y : Option S.Basis => y.elim 0 fun z => ENNReal.ofReal (‖ψ z‖ ^ 2 / mass ψ)) e := by
    unfold measured; exact dif_pos e
  rw [hm, PMF.ofFintype_apply]
  change (0 : ℝ≥0∞) * _ = _
  exact zero_mul _
/-- A weighted sum of finite double sums. -/
theorem tsum_mul_sums {ι : Type} (w : ι → ℝ≥0∞) (F : ι → ℕ → ℕ → ℝ≥0∞) (q J : ℕ) (M : ℝ≥0∞) :
    ∑' b, w b * (∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, F b c i * M) =
      ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, (∑' b, w b * F b c i) * M := by
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun b => (mul_assoc _ _ _).symm
theorem tsum_mul_sum {ι : Type} (w : ι → ℝ≥0∞) (F : ι → ℕ → ℝ≥0∞) (n : ℕ) (M : ℝ≥0∞) :
    ∑' b, w b * (∑ c ∈ Finset.range n, F b c * M) = ∑ c ∈ Finset.range n, (∑' b, w b * F b c) * M := by
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun b => (mul_assoc _ _ _).symm
end Quantum.Hiding.Naming
