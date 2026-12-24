import Quantum.Extract.Statement.Front
import Quantum.Lift.Proof.Mixture
import Quantum.Textbook.Proof.Basic
/-! # Bounds on tables pass to mixtures -/
noncomputable section
namespace Quantum.Extract
open Classical Common MeasureTheory Textbook
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool} {E : Env Q R}
theorem mix_le (hE : Tabled E o) {p : Prog Q R α} {p' : Prog Q R β} {P : α → Prop} {P' : β → Prop} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s, Still o host →
      chance host s (fun r => P r.1) p ≤ a * chance host s (fun r => P' r.1) p' + c) :
    pr (E.law p) P ≤ a * pr (E.law p') P' + c := by
  obtain ⟨M⟩ := hE
  have key : avg (E.law p) (ind P) ≤ .ofReal a * avg (E.law p') (ind P') + .ofReal c := by
    unfold avg
    rw [M.mean, M.mean, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have one : ENNReal.ofReal c = ∫⁻ _, ENNReal.ofReal c ∂M.μ := by simp
    rw [one, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun ω => ?_
    rw [Lifting.mean_law, Lifting.mean_law, ← ENNReal.tsum_mul_left, ← one_mul (ENNReal.ofReal c), ← (M.part ω).start.tsum_coe,
      ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun s => ?_
    rw [mul_left_comm, ← mul_add]
    refine mul_le_mul_right ?_ _
    have := ENNReal.ofReal_le_ofReal (h _ _ s (M.still ω))
    rwa [chance, chance, pr_eq, pr_eq, ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_mul ha,
      ENNReal.ofReal_toReal (avg_ne_top _ _), ENNReal.ofReal_toReal (avg_ne_top _ _)] at this
  rw [pr_eq, pr_eq]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (avg_ne_top _ _), ENNReal.ofReal_ne_top⟩)
    key).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (avg_ne_top _ _)) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hc]
theorem mix_root (hE : Tabled E o) {p p' : Prog Q R α} {P : α → Prop} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s, Still o host →
      √(chance host s (fun r => P r.1) p) ≤ √(chance host s (fun r => P r.1) p' + 0) + x) :
    √(pr (E.law p) P) ≤ √(pr (E.law p') P + 0) + x := by
  rw [add_zero, ← Real.sqrt_sq hx]
  refine sqrt_le_of_linear (pr_nonneg _ _) (sq_nonneg x) fun t ht => mix_le hE (by positivity) (by positivity) fun σ host s hs => ?_
  exact linear_of_sqrt_le (pr_nonneg _ _) (sq_nonneg x) ht (by simpa [Real.sqrt_sq hx] using h σ host s hs)
theorem mixed_of (hG : Gentle) (hB : Binding) : Mixed := by
  intro C T Q Y α R S _ _ _ _ mark t ψ o j q d h l γ E hψ ht hγ hE
  refine ⟨fun hb P => ?_, fun γ' hγ' => ?_⟩
  · have g := fun σ host s hs => hG C T Q Y α σ R S mark t ψ o j q d h l γ host s (fun r => P r.1) hψ ht hγ hs hb
    have hx : 0 ≤ 8 * ((q : ℝ) + h) * √(l * γ) := by positivity
    refine ⟨abs_sub_le_iff.2 ⟨?_, ?_⟩, mix_root hE hx fun σ host s hs => (g σ host s hs).2.1,
      mix_root hE hx fun σ host s hs => (g σ host s hs).2.2⟩
    · have := mix_le hE zero_le_one hx (p := real t ψ) (p' := simulated mark t ψ) (P := P) (P' := P) fun σ host s hs => by
        linarith [(abs_sub_le_iff.1 (g σ host s hs).1).1]
      linarith
    · have := mix_le hE zero_le_one hx (p' := real t ψ) (p := simulated mark t ψ) (P := P) (P' := P) fun σ host s hs => by
        linarith [(abs_sub_le_iff.1 (g σ host s hs).1).2]
      linarith
  · have := hγ.1; have := hγ'.1
    simpa using mix_le hE le_rfl (by positivity) (p' := real t ψ) (P' := fun _ => True) fun σ host s hs => by
      simpa using hB C T Q Y α σ R S mark t ψ o j q d h l γ γ' host s hψ ht hγ hγ' hs
end Quantum.Extract
