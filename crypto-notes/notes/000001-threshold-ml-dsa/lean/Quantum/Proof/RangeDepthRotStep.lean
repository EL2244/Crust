import Quantum.Proof.RangeDepthRotBase
/-! # One step on real and ideal states -/
noncomputable section
namespace Quantum.Deep.Rot
open Classical Matrix Finset
variable {n m O : Type} [Fintype n] [Fintype m] [Fintype O]
theorem on_rot {K : Matrix m m ℂ} {W : m → Prop} (hK : Kᴴ = -K) (hW : ∀ i j, K i j ≠ 0 → W i ∧ W j) (t : ℝ) {v : m → ℂ}
    (hv : On W v) : On W (rot K t *ᵥ v) := (rotNear _ _ K K 1 _ 0 t hK hK hW (fun v _ => by simp [len]) v hv).1
/-- The step for any matrices that meet the facts of Algebra and GenNear. -/
theorem step_core {J J' : Matrix n n ℂ} {K : Matrix m m ℂ} {I : Matrix n m ℂ} {R : O → Matrix n n ℂ} {Q : O → Matrix m m ℂ}
    {W : m → Prop} {g p : ℝ} (hJ : Jᴴ = -J) (hK : Kᴴ = -K) (hW : ∀ i j, K i j ≠ 0 → W i ∧ W j)
    (hg : ∀ v, On W v → len ((J * I - I * K) *ᵥ v) ≤ g * len v) (g0 : 0 ≤ g) (p0 : 0 ≤ p) (comm : Commute J J')
    (cR : ∀ o, Commute (R o) J') (inter : ∀ o, R o * I = I * Q o) (nR : ∀ v, ∑ o, len (R o *ᵥ v) ^ 2 ≤ len v ^ 2)
    (nQ : ∀ v, ∑ o, len (Q o *ᵥ v) ^ 2 ≤ len v ^ 2) (onQ : ∀ o v, On W v → On W (Q o *ᵥ v)) (x : n → ℂ) {ω : m → ℂ}
    (hω : On W ω) :
    √(∑ o, len (rot (J + J') (-p) *ᵥ (R o *ᵥ x) - I *ᵥ (rot K (-p) *ᵥ (Q o *ᵥ (rot K p *ᵥ ω)))) ^ 2) ≤
      len (rot (J + J') (-p) *ᵥ x - I *ᵥ ω) + 2 * p * g * len ω := by
  have near (t v hv) := (rotNear _ _ J K I _ g t hJ hK hW hg v hv).2
  have on₁ := on_rot hK hW p hω
  have l₁ := len_rot hK p ω
  have n₁ := near p ω hω
  rw [abs_of_nonneg p0] at n₁
  generalize rot K p *ᵥ ω = ω₁ at *
  set y := rot (J + J') (-p) *ᵥ x with hy
  have e (o) : rot (J + J') (-p) *ᵥ (R o *ᵥ x) = rot J (-p) *ᵥ (R o *ᵥ (rot J p *ᵥ y)) := by
    rw [hy, rot_sum comm]
    simp only [mulVec_mulVec]
    rw [← mul_assoc (rot J p), rot_cancel, one_mul, (commute_rot (cR o) _).eq, mul_assoc]
  let w := rot J p *ᵥ y - I *ᵥ ω₁
  have lw : len w ≤ len (y - I *ᵥ ω) + p * g * len ω := by
    have : w = rot J p *ᵥ (y - I *ᵥ ω) + (rot J p *ᵥ (I *ᵥ ω) - I *ᵥ ω₁) := by
      simp only [w, mulVec_sub]; abel
    rw [this]; exact (len_add _ _).trans (add_le_add (len_rot hJ _ _).le n₁)
  have d (o) : rot (J + J') (-p) *ᵥ (R o *ᵥ x) - I *ᵥ (rot K (-p) *ᵥ (Q o *ᵥ ω₁)) = rot J (-p) *ᵥ (R o *ᵥ w) +
      (rot J (-p) *ᵥ (I *ᵥ (Q o *ᵥ ω₁)) - I *ᵥ (rot K (-p) *ᵥ (Q o *ᵥ ω₁))) := by
    rw [e, mulVec_mulVec ω₁ I, ← inter, ← mulVec_mulVec ω₁ (R o)]
    simp only [w, mulVec_sub]; abel
  simp only [d]
  refine (root_add _ _).trans ?_
  have h1 : √(∑ o, len (rot J (-p) *ᵥ (R o *ᵥ w)) ^ 2) ≤ len w := by
    simp only [len_rot hJ]; exact Real.sqrt_le_iff.2 ⟨len_nonneg _, nR w⟩
  have h2 : √(∑ o, len (rot J (-p) *ᵥ (I *ᵥ (Q o *ᵥ ω₁)) - I *ᵥ (rot K (-p) *ᵥ (Q o *ᵥ ω₁))) ^ 2) ≤ p * g * len ω := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (mul_nonneg p0 g0) (len_nonneg _), ?_⟩
    calc _ ≤ ∑ o, (p * g) ^ 2 * len (Q o *ᵥ ω₁) ^ 2 := sum_le_sum fun o _ => by
          have h := near (-p) _ (onQ o _ on₁)
          rw [abs_neg, abs_of_nonneg p0] at h
          rw [← mul_pow]; exact pow_le_pow_left₀ (len_nonneg _) h 2
      _ ≤ (p * g) ^ 2 * len ω ^ 2 := by
          rw [← mul_sum, ← l₁]; exact mul_le_mul_of_nonneg_left (nQ ω₁) (sq_nonneg _)
      _ = _ := by ring
  linarith
theorem norm_core {K : Matrix m m ℂ} {Q : O → Matrix m m ℂ} (hK : Kᴴ = -K)
    (nQ : ∀ v, ∑ o, len (Q o *ᵥ v) ^ 2 ≤ len v ^ 2) (p : ℝ) (ω : m → ℂ) :
    ∑ o, len (rot K (-p) *ᵥ (Q o *ᵥ (rot K p *ᵥ ω))) ^ 2 ≤ len ω ^ 2 := by
  simp only [len_rot hK]; exact (nQ _).trans (by rw [len_rot hK])
end Quantum.Deep.Rot

namespace Quantum.Deep
open Classical Matrix Finset Rot
theorem step (hG : GenNear) (hA : Algebra) : Step := by
  intro B C Y U O _ _ _ _ _ _ _ T κ k m s ω hL hT hs hω
  have hW : ∀ i j : Ideal B C Y U, genI T m i j ≠ 0 → Good T m i ∧ Good T m j := fun i j h => by
    by_contra hn
    exact h (if_neg fun h' => hn ⟨h'.1, h'.2.1⟩)
  have hω' : On (Good T m) ω := fun i hi => ⟨(hω i hi).1, le_trans (card_le_card fun c hc => by
    simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact ⟨notMem_empty c, hc.2⟩) (hω i hi).2⟩
  obtain ⟨-, hK, -, -, -, -, -, hloc⟩ := hA B C Y U Unit O (fun _ _ => ()) T m κ
  obtain ⟨-, -, nI, onI⟩ := hloc hL
  refine ⟨fun o => rot (genI T m) (-(Real.pi / 2)) *ᵥ (actI (κ o) *ᵥ (rot (genI T m) (Real.pi / 2) *ᵥ ω)),
    fun o i hi => ?_, norm_core hK nI _ ω, fun A _ a Ψ ha => ?_⟩
  · obtain ⟨h1, h2⟩ := on_rot hK hW _ (onI o _ (on_rot hK hW _ hω')) i hi
    refine ⟨h1, le_trans (card_le_card fun c hc => ?_) ((card_union_le _ (T i.1)).trans (Nat.add_le_add h2 (hT _)))⟩
    simp only [mem_filter, mem_univ, true_and, mem_union] at hc ⊢
    by_cases h : c ∈ T i.1
    · exact .inr h
    · exact .inl ⟨h, hc.2⟩
  obtain ⟨hJ, -, split, comm, inter, hemb, -, hloc⟩ := hA B C Y U A O a T m κ
  obtain ⟨cR, nR, -, -⟩ := hloc hL
  have := step_core (p := Real.pi / 2) hJ hK hW (fun v hv => hG B C Y U A a T k m s v ha hT hs hv) (Real.sqrt_nonneg _)
    (by positivity) comm cR inter nR nI onI (emb Ψ) hω'
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, ← split] at this
  simp only [dist, comp, hemb]
  exact this
end Quantum.Deep
