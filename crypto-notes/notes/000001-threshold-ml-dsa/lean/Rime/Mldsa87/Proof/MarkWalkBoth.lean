import Quantum.Proof.BaseFormTop
import Quantum.Proof.RangeDeg
import Rime.Mldsa87.Proof.MarkSpec
open Quantum Quantum.Range
noncomputable section
namespace Rime.Lemmas.OneRound.Mark.Walk
open Classical Finset Matrix Common Quantum
variable {Q α : Type} {R : Q → Type} {S : Regs}

def both (g : (x : Q) → R x) (ev : Prog Q R S.V → S.V) (P : α → Prop) :
    _root_.Quantum.Tree S Q R α → (S.Basis → ℂ) → (S.Basis → ℂ) → ℂ
  | .ret a, φ, ψ => if P a then star φ ⬝ᵥ ψ else 0
  | .draw p k, φ, ψ => ∑' b, ((p b).toReal : ℂ) * both g ev P (k b) φ ψ
  | .ask x k, φ, ψ => both g ev P (k (g x)) φ ψ
  | .act _ op k, φ, ψ => ∑ o, both g ev P (k o) (op o *ᵥ φ) (op o *ᵥ ψ)
  | .layer l f k, φ, ψ => both g ev P k (shift l (fun x => ev (f x)) φ) (shift l (fun x => ev (f x)) ψ)
variable (g : (x : Q) → R x) (ev : Prog Q R S.V → S.V) (P : α → Prop)
theorem both_self (t : _root_.Quantum.Tree S Q R α) (ψ) : both g ev P t ψ ψ = (t.real g ev P ψ : ℂ) := by
  induction t generalizing ψ with
  | ret a => by_cases e : P a <;> simp [both, Tree.real, e, mass_eq_dot]
  | draw p k ih => simp only [both, Tree.real, ih, Complex.ofReal_tsum, Complex.ofReal_mul]
  | ask x k ih => exact ih _ _
  | act m op k ih => simp only [both, Tree.real, ih, Complex.ofReal_sum]
  | layer l f k ih => exact ih _
theorem both_smul (t : _root_.Quantum.Tree S Q R α) (a c : ℂ) (φ ψ) :
    both g ev P t (a • φ) (c • ψ) = star a * c * both g ev P t φ ψ := by
  induction t generalizing φ ψ with
  | ret x =>
    by_cases e : P x
    · simp only [both, if_pos e, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    · simp only [both, if_neg e, mul_zero]
  | draw p k ih => simp only [both, ih, ← tsum_mul_left]; exact tsum_congr fun b => by ring
  | ask x k ih => exact ih _ _ _
  | act m op k ih => simp only [both, mulVec_smul, ih, mul_sum]
  | layer l f k ih => simp only [both, shift_smul, ih]
theorem both_zero (t : _root_.Quantum.Tree S Q R α) : both g ev P t 0 0 = 0 := by
  simpa using both_smul g ev P t 0 0 0 0

theorem draw_le {β : Type} (p : PMF β) (x : β → ℂ) {c : ℝ} (h : ∀ b ∈ p.support, ‖x b‖ ≤ c) :
    Summable (fun b => ((p b).toReal : ℂ) * x b) ∧ ‖∑' b, ((p b).toReal : ℂ) * x b‖ ≤ c := by
  have s1 : HasSum (fun b => (p b).toReal) 1 := by
    have := ENNReal.hasSum_toReal p.tsum_coe_ne_top
    rwa [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at this
  have s2 : HasSum (fun b => (p b).toReal * c) c := by simpa using s1.mul_right c
  have le (b) : ‖((p b).toReal : ℂ) * x b‖ ≤ (p b).toReal * c := by
    by_cases hb : p b = 0
    · simp [hb]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (h b hb) ENNReal.toReal_nonneg
  exact ⟨Summable.of_norm_bounded s2.summable le, tsum_of_norm_bounded s2 le⟩
theorem outcomes {O : Type} [Fintype O] (x : O → ℂ) (a b : O → ℝ) {F c A B : ℝ} (hF : 0 ≤ F) (hc : 0 ≤ c)
    (ha : ∀ o, 0 ≤ a o) (hb : ∀ o, 0 ≤ b o) (h : ∀ o, ‖x o‖ ≤ F * (√(a o) * √(b o))) (hA : ∑ o, a o ≤ c * A)
    (hB : ∑ o, b o ≤ c * B) : ‖∑ o, x o‖ ≤ F * c * (√A * √B) := by
  have k := Real.sum_mul_le_sqrt_mul_sqrt univ (fun o => √(a o)) fun o => √(b o)
  simp only [Real.sq_sqrt (ha _), Real.sq_sqrt (hb _)] at k
  have e : √(c * A) * √(c * B) = c * (√A * √B) := by
    rw [Real.sqrt_mul hc, Real.sqrt_mul hc, mul_mul_mul_comm, Real.mul_self_sqrt hc]
  calc ‖∑ o, x o‖ ≤ ∑ o, F * (√(a o) * √(b o)) := (norm_sum_le _ _).trans (sum_le_sum fun o _ => h o)
    _ ≤ F * (√(c * A) * √(c * B)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (k.trans (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hF
    _ = F * c * (√A * √B) := by rw [e, mul_assoc]
theorem both_le {o ok} {t : _root_.Quantum.Tree S Q R α} {q d n} (c : t.Caps o ok q d n) (φ ψ) :
    ‖both g ev P t φ ψ‖ ≤ √(mass φ) * √(mass ψ) := by
  induction t generalizing φ ψ q d n with
  | ret a =>
    by_cases e : P a
    · simpa only [both, if_pos e] using norm_dot_le φ ψ
    · simp only [both, if_neg e, norm_zero]; positivity
  | draw p k ih => exact (draw_le p _ fun b hb => ih b (c b hb) φ ψ).2
  | ask x k ih => exact ih _ (c.2 _) φ ψ
  | act m op k ih =>
    simpa only [one_mul, both] using outcomes (F := 1) (c := 1) (A := mass φ) (B := mass ψ) _ (fun i => mass (op i *ᵥ φ))
      (fun i => mass (op i *ᵥ ψ)) zero_le_one zero_le_one (fun _ => mass_nonneg _) (fun _ => mass_nonneg _)
      (fun i => by rw [one_mul]; exact ih i (c.2 i) _ _) (by rw [one_mul, sum_mass_op c.1]) (by rw [one_mul, sum_mass_op c.1])
  | layer l f k ih => simpa only [mass_shift, both] using ih c.2.2.2 (shift l (fun x => ev (f x)) φ) (shift l (fun x => ev (f x)) ψ)

theorem law_plain {β : Type} [Zero β] {o : Q → Bool} {f : Prog Q R β} {j : ℕ} (h : Law.Plain o f j) (u : Unit) :
    lawWith (fixedHost g) f u = .pure (eval g f, u) := by
  induction f generalizing j with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask x k ih => rw [lawWith, fixedHost, PMF.pure_bind]; exact ih _ (h.2.2 _)
theorem val_eq {E : Type} {t : _root_.Quantum.Tree S E (fun _ => Bool) Bool} {o o' j q d n} (c : t.Caps o (Law.Plain o' · j) q d n) {ψ}
    (h : mass ψ = 1) (b : E → Bool) : val (t.shadow ψ) b = t.real b (eval b) (· = true) ψ := by
  have r := real_form (R := fun _ => Bool) b (eval b) (· = true) c ψ
  rw [val, fixed_eq_law, map_fst_apply, mean_eq_form _ (fun _ => eval b) _ c (fun f s hf => law_plain b hf s) h,
    ← ENNReal.toReal_ofReal r.1, r.2]
end Rime.Lemmas.OneRound.Mark.Walk
