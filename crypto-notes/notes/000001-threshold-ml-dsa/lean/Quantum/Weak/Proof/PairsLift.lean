import Quantum.Puncture.Proof.Top
/-! # Bounds with several terms on each side pass from fixed tables to the game -/
noncomputable section
namespace Quantum.Puncture
open Classical Common Matrix Reset MeasureTheory
open Textbook (M pr ind ind_le avg_le_one)
open scoped ENNReal
variable {Q G Z α β γ σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {S : Regs}

theorem lift2 (E : Env G RG) (ν : (z : Z) → PMF (V z)) {ι ι' : Type} (s₀ : Finset ι') (t₀ : ι' → Term RG V) (c₀ : ι' → ℝ≥0∞)
    (s : Finset ι) (t : ι → Term RG V) (c : ι → ℝ≥0∞)
    (h : ∀ g e, ∑ j ∈ s₀, c₀ j * (t₀ j).at E g e ≤ ∑ j ∈ s, c j * (t j).at E g e) :
    ∑ j ∈ s₀, c₀ j * (t₀ j).val E ν ≤ ∑ j ∈ s, c j * (t j).val E ν := by
  obtain ⟨Ω, _, μ, _, tb, -, key⟩ := sideMean Z V ν
  have meas (u : Term RG V) (e) : Measurable fun g => u.at E (tb g) e := by
    simpa only [Term.at, mean, law_fixSide] using (key G u.β E.σ RG u.p E.answer e fun r => u.φ r.1).1
  have eq (u : Term RG V) : u.val E ν = ∑' e, E.start e * ∫⁻ g, u.at E (tb g) e ∂μ := by
    rw [Term.val, Env.law, avg_bind]
    refine tsum_congr fun e => congrArg _ ?_
    rw [Textbook.avg_map]
    simpa only [Term.at, mean, avg, law_fixSide] using (key G u.β E.σ RG u.p E.answer e fun r => u.φ r.1).2
  simp only [eq]
  simp only [← wsum_mul, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← Finset.mul_sum]
  refine wsum_le fun e _ => ?_
  simp only [← lintegral_const_mul _ (meas _ e)]
  rw [← lintegral_finsetSum _ fun j _ => (meas _ e).const_mul _, ← lintegral_finsetSum _ fun j _ => (meas _ e).const_mul _]
  exact lintegral_mono fun g => h _ e
theorem liftMix2 {E : Env G RG} {a : G → Bool} (hE : Tabled E a) (ν : (z : Z) → PMF (V z)) {ι ι' : Type} (s₀ : Finset ι')
    (t₀ : ι' → Term RG V) (c₀ : ι' → ℝ≥0∞) (s : Finset ι) (t : ι → Term RG V) (c : ι → ℝ≥0∞)
    (h : ∀ E' : Env G RG, Still a E'.answer → ∀ g e, ∑ j ∈ s₀, c₀ j * (t₀ j).at E' g e ≤ ∑ j ∈ s, c j * (t j).at E' g e) :
    ∑ j ∈ s₀, c₀ j * (t₀ j).val E ν ≤ ∑ j ∈ s, c j * (t j).val E ν := by
  obtain ⟨N⟩ := hE
  have one (u : Term RG V) : IsMean fun E => u.val E ν := ⟨_, _, u.φ, fun _ => rfl⟩
  rw [(IsMean.sum s₀ fun j => (one (t₀ j)).mul (c₀ j)).mix N, (IsMean.sum s fun j => (one (t j)).mul (c j)).mix N]
  exact lintegral_mono fun ω => lift2 _ ν s₀ t₀ c₀ s t c (h _ (N.still ω))
variable {I Q α I' Q' α' β : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {E : Env Q' R'}
  {A : Attacker I Q R α} {o c : Q → Bool} {a : Q' → Bool} {k q d n : ℕ}
theorem Fits.lift33 (F : Fits L E A o c a k q d n) (t₀ t : Fin 3 → Term R' L.V) (b₀ b : Fin 3 → ℝ≥0∞)
    (h : ∀ E, Sits L E A o c a k q d n → ∀ g e, ∑ j, b₀ j * (t₀ j).at E g e ≤ ∑ j, b j * (t j).at E g e) :
    ∑ j, b₀ j * (t₀ j).val E L.ν ≤ ∑ j, b j * (t j).val E L.ν :=
  liftMix2 F.tabled L.ν _ t₀ b₀ _ t b fun E hs => h E ⟨F.counts, F.pointwise, hs⟩
end Quantum.Puncture
