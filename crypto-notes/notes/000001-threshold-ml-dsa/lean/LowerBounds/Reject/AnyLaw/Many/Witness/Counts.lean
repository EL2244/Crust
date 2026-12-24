import LowerBounds.Reject.AnyLaw.Many.Statement
import LowerBounds.Reject.AnyLaw.Covariance.Witness.Controls
/-! # A witness and a control for the counts with many challenges -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Many.Witness
open MeasureTheory Finset
open LowerBounds.Reject.Gauss (Vec hell negacyclic)
open LowerBounds.Reject.AnyLaw.Covariance (Mldsa65 Narrow witness_plain)
open scoped ENNReal NNReal

variable {T J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- The protocol `P` names its own challenge alone, and the others have the shifts of `Q k`. -/
def firstOnly (P : Plain T D (Vec 11 256) (Vec 11 256) Ω Msg) (Q : Fin J → Plain T D (Vec 11 256) (Vec 11 256) Ω Msg) :
    Fin (J + 1) → Plain T D (Vec 11 256) (Vec 11 256) Ω Msg :=
  Fin.cons P fun k => { P with shift := (Q k).shift, verdict := fun _ _ => false }

theorem firstOnly_facts {P : Plain T D (Vec 11 256) (Vec 11 256) Ω Msg}
    {Q : Fin J → Plain T D (Vec 11 256) (Vec 11 256) Ω Msg} {C : Fin (J + 1) → D → Matrix (Fin 256) (Fin 256) ℝ}
    (h1 : P.Ok) (h2 : Mldsa65 P.toParties (C 0)) (h3 : Narrow P.toParties)
    (h4 : ∀ k, (Q k).Ok ∧ Mldsa65 (Q k).toParties (C k.succ)) :
    (∀ k, (firstOnly P Q k).Ok ∧ Mldsa65 (firstOnly P Q k).toParties (C k) ∧ Narrow (firstOnly P Q k).toParties) ∧
      Alike (firstOnly P Q) ∧ P.pass ≤ ∑ k, (firstOnly P Q k).pass := by
  have e : ∀ k, (firstOnly P Q k).vol = P.vol ∧ (firstOnly P Q k).data = P.data ∧ (firstOnly P Q k).key = P.key ∧
      (firstOnly P Q k).coins = P.coins := Fin.cases ⟨rfl, rfl, rfl, rfl⟩ fun _ => ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨Fin.cases ⟨h1, h2, h3⟩ fun k => ⟨⟨⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2.1, (h4 k).1.1.2.2.2.2.1, h1.1.2.2.2.2.2⟩,
    h1.2.1, h1.2.2.1, fun _ => by simp [firstOnly], h1.2.2.2.2⟩, ⟨h2.1, (h4 k).2.2.1, h2.2.2⟩, h3⟩,
    fun k k' => ⟨(e k).1.trans (e k').1.symm, (e k).2.1.trans (e k').2.1.symm, (e k).2.2.1.trans (e k').2.2.1.symm,
      (e k).2.2.2.trans (e k').2.2.2.symm⟩, ?_⟩
  rw [Fin.sum_univ_succ]
  exact le_self_add

/-- **Witness.** For any data and any ML-DSA-65 challenges for one nonce, a plain protocol meets every premise of the counts,
and passes at least once in 250, 15,200 and 1,950,000 attempts. It names the first challenge alone. -/
theorem witness_counts (T N J : ℕ) (hT : (T, N) ∈ [(9, 250), (13, 15200), (17, 1950000)]) (D : Type) [MeasurableSpace D]
    (data : Measure D) [IsProbabilityMeasure data] (c : Fin (J + 1) → D → Fin 256 → ℤ) (hm : ∀ k, Measurable (c k))
    (hc : ∀ k d, IsChallenge (c k d)) :
    ∃ P : Fin (J + 1) → Plain T D (Vec 11 256) (Vec 11 256) ℝ Bool, (P 0).data = data ∧
      (∀ k, (P k).Ok ∧ Mldsa65 (P k).toParties (fun d => negacyclic (c k d)) ∧ Narrow (P k).toParties) ∧ Alike P ∧
      KeyFree P (1 / 2 ^ 64) ∧ 1 / N ≤ ∑ k, (P k).pass := by
  choose Q h0 h1 h2 h3 h4 h5 using fun k => witness_plain T N hT D data (c k) (hm k) (hc k)
  obtain ⟨f1, f2, f3⟩ := firstOnly_facts (Q := fun k => Q k.succ) (C := fun k d => negacyclic (c k d)) (h1 0) (h2 0) (h3 0)
    fun k => ⟨h1 _, h2 _⟩
  refine ⟨firstOnly (Q 0) fun k => Q k.succ, h0 0, f1, f2, fun j => ?_, (h5 0).trans f3⟩
  obtain ⟨S, hS, he⟩ := h4 0 j
  refine ⟨Fin.cons S fun _ _ _ => 0, Fin.cases hS fun _ _ => measurable_const, ?_⟩
  rw [Fin.sum_univ_succ, sum_eq_zero fun k _ => by
    simp [firstOnly, Plain.simError, Parties.density, Plain.chance, Plain.Passes, hell], add_zero]
  exact he.trans (mul_le_mul_right f3 _)

/-- **Control: the proof must be key-free.** For any number of challenges, a protocol meets every other premise of the
counts and always passes. -/
theorem control_shown (T J : ℕ) (hT : 0 < T) (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data]
    (c : Fin (J + 1) → D → Fin 256 → ℤ) (hm : ∀ k, Measurable (c k)) (hc : ∀ k d, IsChallenge (c k d)) :
    ∃ P : Fin (J + 1) → Plain T D (Vec 11 256) (Vec 11 256) Unit Unit,
      (∀ k, (P k).Ok ∧ Mldsa65 (P k).toParties (fun d => negacyclic (c k d)) ∧ Narrow (P k).toParties) ∧ Alike P ∧
      1 ≤ ∑ k, (P k).pass := by
  choose M Q h0 h1 h2 h3 h4 h5 h6 h7 h8 using fun k => Covariance.control_shown T hT D data (c k) (hm k) (hc k)
  obtain ⟨f1, f2, f3⟩ := firstOnly_facts (Q := fun k => Q k.succ) (C := fun k d => negacyclic (c k d)) (h3 0)
    (h0 0 ▸ h4 0) (h0 0 ▸ h5 0) fun k => ⟨h3 _, h0 _ ▸ h4 _⟩
  exact ⟨_, f1, f2, (h8 0).ge.trans f3⟩

end LowerBounds.Reject.AnyLaw.Many.Witness
