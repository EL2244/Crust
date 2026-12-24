import LowerBounds.Reject.AnyLaw.Many.Statement
import LowerBounds.Reject.AnyLaw.Proof.PlainRect
import LowerBounds.Reject.AnyLaw.Proof.PlainPi
import LowerBounds.Reject.AnyLaw.Witness.Local
import LowerBounds.Reject.AnyLaw.Witness.Always
/-! # One party that chooses between two challenges

The key part is 0 or 1, the piece is 0 or 1, and the challenges are `+1` and `-1`. The party names `+1` if piece and key
part sum to 1, and `-1` if they are equal. It always passes, and the pair of name and response is uniform under both key
parts. With one challenge the bound is about 1/2, so the factor 2 is needed. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Many.Witness
open MeasureTheory Real Function Set
open LowerBounds.Reject.AnyLaw.Witness
open scoped ENNReal NNReal

/-- The part of the protocol that names the challenge `+1`. -/
def plus : Plain 1 Unit Bool ℤ Unit Bool := turns 1 1 fun _ => 1

/-- The part that names the challenge `-1`: the same messages, with the other verdict. -/
def minus : Plain 1 Unit Bool ℤ Unit Bool :=
  { plus with shift := fun _ u => if u then -1 else 0, verdict := fun _ tr => decide (tr = [false]) }

theorem minus_ok : minus.Ok :=
  have h := turns_ok (T := 1) (m := 1) (cap := fun _ => 1) fun _ => le_rfl
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, measurable_of_countable _, h.1.2.2.2.2.2⟩, h.2.1, h.2.2.1,
    fun _ => (Set.to_countable _).measurableSet, h.2.2.2.2⟩

theorem passes_minus (x : Fin 1 → (Bool × ℤ) × Unit) (tr : List Bool) :
    minus.Passes () x tr ↔ tr = [false] ∧ inner 1 (plus.response () (x 0).1) ≠ 1 := by
  simp only [Plain.Passes, Plain.reach_iff]
  constructor
  · rintro ⟨h1, -, h3⟩
    obtain rfl : tr = [false] := of_decide_eq_true h3
    obtain ⟨-, j, -, h⟩ := h1
    rw [Subsingleton.elim j 0] at h
    exact ⟨rfl, of_decide_eq_false h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨trivial, 0, rfl, decide_eq_false h⟩, rfl, rfl⟩

theorem pass_sum : plus.pass + minus.pass = 1 := by
  have := fun i => prob_state minus_ok.1 i ()
  have := minus_ok.2.1
  have : IsProbabilityMeasure (minus.play ()) := by unfold Plain.play; infer_instance
  have e : {x | ∃ tr, minus.Passes () x tr} = {x | ∃ tr, plus.Passes () x tr}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, passes_minus, plus, passes_turns, exists_eq_left, Fin.forall_fin_one]
    rfl
  change ∫⁻ d, _ ∂Measure.dirac () + ∫⁻ d, _ ∂Measure.dirac () = _
  rw [lintegral_dirac, lintegral_dirac, e]
  change ∫⁻ _ in _, ((1 : ℝ≥0) : ℝ≥0∞) ∂minus.play () + ∫⁻ _ in _, ((1 : ℝ≥0) : ℝ≥0∞) ∂minus.play () = 1
  rw [lintegral_add_compl _ (Set.to_countable _).measurableSet]
  simp

theorem minus_error (j : Fin 1) : minus.simError j (fun tr p => if tr = [false] ∧ p.2.2 = 0 then 1 / 2 else 0) = 0 := by
  have e : ∀ (x : Fin 1 → (Bool × ℤ) × Unit) tr u z, minus.density j () (minus.chance j () x tr) u z =
      ((if tr = [false] ∧ z = 0 then 1 / 2 else 0 : ℝ≥0) : ℝ) := fun x tr u z => by
    rw [Subsingleton.elim j 0]
    change ((box 1 1 fun _ => 1).piece 0 () (z - minus.shift () u) : ℝ) * ((Measure.dirac ()).real
      {ω | minus.Passes () (update x 0 ((u, z - minus.shift () u), ω)) tr} * ((1 : ℝ≥0) : ℝ)) = _
    simp only [passes_minus, update_self]
    by_cases h1 : tr = [false]
    · by_cases h2 : z = 0
      · subst h2
        cases u <;> norm_num [h1, box, minus, plus, turns, AnyLaw.Witness.inner, Parties.response]
      · by_cases h3 : inner 1 (plus.response () (u, z - minus.shift () u)) = 1
        · simp [h2, h3]
        · have : (box 1 1 fun _ => 1).piece 0 () (z - minus.shift () u) = 0 := by
            cases u <;> simp [box, minus, plus, turns, AnyLaw.Witness.inner, Parties.response] at h3 ⊢ <;> omega
          simp [h2, this]
    · simp [h1]
  simp [Plain.simError, e, hell_self]

theorem minus_kept {δ : ℝ} (h0 : 0 < δ) (h : δ ≤ 1 / 2) :
    (minus.kept fun d z => ∏ j, minus.low δ j d (z j)) = (1 / 2 : ℝ≥0) := by
  have e : ∀ j z, minus.low δ j () z = (if 0 ≤ z ∧ z ≤ 0 then 1 / 2 else 0 : ℝ≥0) := fun j z => by
    have hv : minus.piece j () (z - minus.shift () (decide (0 < z))) = if 0 ≤ z ∧ z ≤ 0 then 1 / 2 else 0 := by
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · simp [box, minus, plus, turns, hz.not_ge, hz.le.not_gt]
      · norm_num [box, minus, plus, turns]
      · simp [box, minus, plus, turns, hz, hz.not_ge]
    rw [← hv]
    refine envelope_eq (AnyLaw.Witness.coin false true (1 / 2)) h0 _ (decide (0 < z)) ((ENNReal.ofReal_le_ofReal h).trans (half _).ge)
      fun u => hv.le.trans ?_
    split_ifs with hz
    · obtain rfl : z = 0 := by omega
      cases u <;> norm_num [box, minus, plus, turns]
    · exact zero_le
  change ∫⁻ d, _ ∂Measure.dirac () = _
  rw [lintegral_dirac]
  change ∫⁻ z : Fin 1 → ℤ, (∏ j, minus.low δ j () (z j)) * ((1 : ℝ≥0) : ℝ≥0∞) ∂Measure.pi (fun _ => Measure.count) = _
  simp only [e, ENNReal.coe_one, mul_one]
  rw [Pi.lintegral_prod_pi (fun _ => Measure.count) (f := fun _ z => ((if 0 ≤ z ∧ z ≤ 0 then 1 / 2 else 0 : ℝ≥0) : ℝ≥0∞))
    fun _ => measurable_of_countable _, Fin.prod_univ_one, count_Icc]
  simp

/-- **Witness: the sum over the challenges is needed.** One protocol with two challenges, in which no transcript names both,
meets every premise with no error. It always passes, while the right side is 1/2 for each challenge. -/
theorem witness_signs (ε δ : ℝ) (h0 : 0 < δ) (h : δ ≤ 1 / 2) :
    ∃ P : Fin 2 → Plain 1 Unit Bool ℤ Unit Bool, (∀ k, (P k).Ok) ∧ Alike P ∧ KeyFree P ε ∧
      (P 0).piece = (P 1).piece ∧ (P 0).next = (P 1).next ∧ (P 0).send = (P 1).send ∧
      (∀ d tr, ¬((P 0).verdict d tr ∧ (P 1).verdict d tr)) ∧ ∑ k, (P k).pass = 1 ∧
      ∀ k, ((P k).kept fun d z => ∏ j, (P k).low δ j d (z j)) = (1 / 2 : ℝ≥0) := by
  refine ⟨![plus, minus], Fin.forall_fin_two.2 ⟨turns_ok fun _ => le_rfl, minus_ok⟩,
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
      Fin.forall_fin_two.2 ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩⟩,
    fun j => ⟨![_, _], fun _ _ => measurable_of_countable _,
      (Fin.sum_univ_two _).trans_le ((add_eq_zero.2 ⟨turns_error j, minus_error j⟩).trans_le zero_le)⟩,
    rfl, rfl, rfl, fun d tr ⟨h1, h2⟩ => ?_, (Fin.sum_univ_two _).trans pass_sum,
    Fin.forall_fin_two.2 ⟨((kept_low h0 h).trans value_one).trans (by norm_num), minus_kept h0 h⟩⟩
  have e1 : tr = List.replicate 1 true := of_decide_eq_true h1
  have e2 : tr = [false] := of_decide_eq_true h2
  simp [e1] at e2

/-- **Control: the proof must be key-free.** At two parties, two challenges, `ε = 2^-64` and `δ = 1/4`, a protocol with no
message that always passes on the first challenge meets every other premise and breaks the bound. -/
theorem control_always :
    ∃ P : Fin 2 → Plain 2 Unit Bool ℤ Unit Bool, (∀ k, (P k).Ok) ∧ Alike P ∧ (2 : ℕ) * gain (1 / 2 ^ 64) (1 / 4) < 1 ∧
      (∑ k, (P k).kept fun d z => ∏ j, (P k).low (1 / 4) j d (z j)) <
        ENNReal.ofReal ((1 - (2 : ℕ) * gain (1 / 2 ^ 64) (1 / 4)) * (1 - gain (1 / 2 ^ 64) (1 / 4)) ^ 2) * ∑ k, (P k).pass := by
  have h1 := gain_le (ε := 1 / 2 ^ 64) (δ := 1 / 4) (a := 1 / 300) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  generalize gain (1 / 2 ^ 64) (1 / 4) = x at h1 ⊢
  norm_num only at h1
  have a1 : (99 / 100 : ℝ) ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hs := silent_ok (T := 2)
  have hk := (kept_low (T := 2) (m := 1) (cap := fun _ => 1) (δ := 1 / 4) (by norm_num) (by norm_num)).trans value_one
  refine ⟨![silent 2, { silent 2 with verdict := fun _ _ => false }],
    Fin.forall_fin_two.2 ⟨hs, hs.1, hs.2.1, hs.2.2.1, fun _ => (Set.to_countable _).measurableSet, hs.2.2.2.2⟩,
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
      Fin.forall_fin_two.2 ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩⟩, by push_cast; linarith, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  refine ((congrArg₂ (· + ·) hk hk).trans (ENNReal.coe_add _ _).symm).trans_lt
    ((lt_of_real ?_).trans_le (mul_le_mul_right (silent_pass.ge.trans le_self_add) _))
  push_cast; nlinarith

end LowerBounds.Reject.AnyLaw.Many.Witness
