import LowerBounds.Reject.Masked.Rows.Statement
import LowerBounds.Reject.Masked.Counts.Main
/-! # Many challenges reduce to one: a uniform index in the data -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows
open MeasureTheory Finset
open LowerBounds.Reject.Gauss (Vec)
open LowerBounds.Reject.Masked.Counts (Sets miss Signs)
open scoped ENNReal

namespace Index
variable {T R n M I : ℕ} {D : Type} [MeasurableSpace D]

/-- The data with a uniform index beside them. -/
def spread (μ : Measure D) (I : ℕ) : Measure (D × Fin I) := (I : ℝ≥0∞)⁻¹ • ∑ i : Fin I, μ.map fun d => (d, i)

theorem lintegral_spread (μ : Measure D) (f : D × Fin I → ℝ≥0∞) :
    ∫⁻ p, f p ∂spread μ I = (I : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ d, f (d, i) ∂μ := by
  rw [spread, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  exact congrArg _ (sum_congr rfl fun i _ => (measurableEmbedding_prod_mk_right i).lintegral_map f)

theorem mul_inv (hI : 0 < I) (x : ℝ≥0∞) : I * ((I : ℝ≥0∞)⁻¹ * x) = x := by
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hI.ne') (ENNReal.natCast_ne_top I), one_mul]

theorem prob_spread (μ : Measure D) [IsProbabilityMeasure μ] (hI : 0 < I) : IsProbabilityMeasure (spread μ I) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_spread]
  simp only [lintegral_one, measure_univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hI.ne') (ENNReal.natCast_ne_top I)

theorem measurable_at {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : Fin I → D × X → Y}
    (hf : ∀ i, Measurable (f i)) : Measurable fun p : (D × Fin I) × X => f p.1.2 (p.1.1, p.2) :=
  (measurable_from_prod_countable_left (f := fun q : (D × X) × Fin I => f q.2 q.1) hf).comp
    ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

/-- The model that passes only if the test picks the index. -/
def joined (P₀ : Model T R n M D) (P : Fin I → Model T R n M D) : Model T R n M (D × Fin I) where
  data := spread P₀.data I
  chal p := (P p.2).chal p.1
  width := P₀.width
  spread := P₀.spread
  key := P₀.key
  acc p := (P p.2).acc p.1

variable {P₀ : Model T R n M D} {P : Fin I → Model T R n M D}

theorem hidden_eq (h : Alike P₀ P) (i : Fin I) : (joined P₀ P).hidden = (P i).hidden := by
  simp only [Model.hidden, joined, (h i).2.2.1]

theorem pieces_eq (h : Alike P₀ P) (i : Fin I) : (joined P₀ P).pieces = (P i).pieces := by
  simp only [Model.pieces, joined, (h i).2.1]

theorem passDist_eq (h : Alike P₀ P) (A : Finset (Fin T)) (d : D) (i : Fin I) (E : Fin M → Vec R n)
    (x : Fin T → Vec R n) : (joined P₀ P).passDist A (d, i) E x = (P i).passDist A d E x := by
  rw [Model.passDist, Model.passDist, pieces_eq h i]
  simp only [Model.shown, joined, (h i).2.2.2]

theorem pass_eq (h : Alike P₀ P) : (joined P₀ P).pass = (I : ℝ≥0∞)⁻¹ * ∑ i, (P i).pass := by
  refine (lintegral_spread _ _).trans (congrArg _ (sum_congr rfl fun i _ => ?_))
  rw [Model.pass, (h i).1, hidden_eq h i, pieces_eq h i]
  rfl

theorem simError_eq (h : Alike P₀ P) (A : Finset (Fin T)) (ψ : Fin M → ℝ)
    (G : Fin I → D × (Fin M → Vec R n) × (Fin T → Vec R n) × Vec R n → ℝ) :
    (joined P₀ P).simError A ψ (fun p => G p.1.2 (p.1.1, p.2)) = (I : ℝ≥0∞)⁻¹ * ∑ i, (P i).simError A ψ (G i) := by
  refine (lintegral_spread _ _).trans (congrArg _ (sum_congr rfl fun i _ => ?_))
  rw [Model.simError, (h i).1, hidden_eq h i, pieces_eq h i]
  simp only [passDist_eq h]

theorem joined_ok {τ : ℝ} (hI : 0 < I) (hP : ∀ i, (P i).Ok τ) (h : Alike P₀ P) : (joined P₀ P).Ok τ := by
  have h0 := hP ⟨0, hI⟩
  have : IsProbabilityMeasure P₀.data := (h ⟨0, hI⟩).1 ▸ h0.1
  exact ⟨prob_spread _ hI, fun a b => measurable_from_prod_countable_left fun i => (hP i).2.1 a b,
    measurable_at (f := fun i (q : D × (Fin M → Vec R n) × (Fin T → Vec R n)) => (P i).acc q.1 q.2.1 q.2.2)
      fun i => (hP i).2.2.1,
    fun p => (hP p.2).2.2.2.1 p.1, (h ⟨0, hI⟩).2.1 ▸ h0.2.2.2.2.1, h0.2.2.2.2.2.1, fun p => (hP p.2).2.2.2.2.2.2 p.1⟩

end Index
open Index

theorem pick_holds : Pick := by
  intro T R n M I D ι _ P₀ P miss lack τ ε hI hP h hk
  refine ⟨joined P₀ P, joined_ok hI hP h, rfl, rfl, rfl, fun J => ?_, by rw [pass_eq h, Index.mul_inv hI], rfl,
    fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨G, hG, he⟩ := hk J
  refine ⟨fun p => G p.1.2 (p.1.1, p.2), measurable_at hG, ?_⟩
  rw [simError_eq h, pass_eq h, mul_left_comm]
  exact mul_le_mul_right he _

theorem Index.signs {N T M I : ℕ} {D : Type} [MeasurableSpace D] {a : Fin M → ℝ} {ψ : Sets N (T - 1) → Fin M → ℝ}
    {ρ₁ ρ₂ : ℝ} {S : Sets N T} {P : Fin I → Model T 11 256 M D} (hI : 0 < I) (h : Picks a ψ ρ₁ ρ₂ S P) :
    ∃ Q : Model T 11 256 M (D × Fin I), Signs a ψ ρ₁ ρ₂ S Q ∧ I * Q.pass = ∑ i, (P i).pass := by
  obtain ⟨⟨P₀, h0, h1, h2, h3⟩, h4, h5⟩ := h
  obtain ⟨Q, q1, q2, q3, q4, q5, q6, -⟩ := pick_holds T 11 256 M I D _ P₀ P _ ψ 49 _ hI h4 h0 h5
  exact ⟨Q, ⟨q1, q4.trans h1, q2.trans h2, fun r => by rw [q3, h3], q5⟩, q6⟩

theorem pickCounts_holds : PickCounts := by
  intro M I D _ a ψ ρ₁ ρ₂ ha h1 h2 hh
  rcases Nat.eq_zero_or_pos I with rfl | hI
  · obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 25), #S = 17 := (exists_subset_card_eq (s := univ) (by simp)).imp fun _ h => h.2
    exact ⟨fun _ _ => ⟨⟨S, hS⟩, by simp⟩, fun _ _ _ _ => by simp⟩
  refine ⟨fun P hP => ?_, fun hb S P hP => ?_⟩
  · choose Q hQ he using fun S => Index.signs hI (hP S)
    obtain ⟨S, hS⟩ := Counts.anySharing M _ a ψ ρ₁ ρ₂ Q ha h1 h2 hh hQ
    exact ⟨S, by rw [← he, div_eq_mul_inv, ← one_div]; exact mul_le_mul_right hS _⟩
  · obtain ⟨Q, hQ, he⟩ := Index.signs hI hP
    rw [← he, div_eq_mul_inv, ← one_div]
    exact mul_le_mul_right (Counts.bestSharing M _ a ψ ρ₁ ρ₂ S Q ha hb h1 h2 hh hQ) _

end LowerBounds.Reject.Masked.Rows
