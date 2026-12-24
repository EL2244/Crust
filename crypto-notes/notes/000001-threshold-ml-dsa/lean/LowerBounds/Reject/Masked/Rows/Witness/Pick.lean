import LowerBounds.Reject.Masked.Rows.Statement
import LowerBounds.Reject.Masked.Counts.Witness.Controls
/-! # A pick among many challenges: a witness and a control -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Witness
open MeasureTheory Real Finset
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Witness LowerBounds.Reject.Masked.Witness.Even
open LowerBounds.Reject.Gauss (Vec hell negacyclic width65 Hard)
open scoped ENNReal NNReal

namespace Share
variable {T R n M : ℕ} {D ι : Type} [MeasurableSpace D]

theorem hell_scale (c a b : ℝ≥0) :
    ENNReal.ofReal (hell (c * a : ℝ≥0) (c * b : ℝ≥0)) = c * ENNReal.ofReal (hell a b) := by
  rw [← ENNReal.ofReal_coe_nnreal (p := c), ← ENNReal.ofReal_mul c.coe_nonneg, NNReal.coe_mul, NNReal.coe_mul, hell, hell,
    sqrt_mul c.coe_nonneg, sqrt_mul c.coe_nonneg, ← mul_sub, mul_pow, sq_sqrt c.coe_nonneg]

/-- A cut test whose chance never passes `c` is key-free too. -/
theorem capped_cut {S : Model T R n M D} {miss : ι → Finset (Fin T)} {lack : ι → Fin M → ℝ} {v : Fin T → Fin M → ℝ}
    {τ ε : ℝ} (hS : S.Ok τ) (hm : ∀ J, (miss J).Nonempty) (hv : Parts S.key miss lack v) (hε : 0 < ε) {c : ℝ≥0}
    (h0 : 0 < c) (hc1 : c ≤ 1) : ∃ acc : D → (Fin M → Vec R n) → (Fin T → Vec R n) → ℝ≥0, (∀ d E y, acc d E y ≤ c) ∧
      Model.Ok { S with acc := acc } τ ∧ KeyFree { S with acc := acc } miss lack ε ∧ 0 < Model.pass { S with acc := acc } := by
  have := hS.1
  have three : ∀ {F : D × (Fin M → Vec R n) × (Fin T → Vec R n) → ℝ≥0∞}, Measurable F →
      ∫⁻ p, F p ∂S.data.prod (S.hidden.prod S.pieces) = ∫⁻ d, ∫⁻ E, ∫⁻ y, F (d, E, y) ∂S.pieces ∂S.hidden ∂S.data :=
    fun hF => by
      rw [lintegral_prod _ hF.aemeasurable]
      exact lintegral_congr fun d => lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable
  have ht := measurable_tilt hS v
  obtain ⟨g, h1, h2⟩ := exists_level (S.data.prod (S.hidden.prod S.pieces)) ht
    (by rw [three ht.coe_nnreal_ennreal]; simp [tilt_mean hS]) hε
  have hc := ((measurable_const (a := (1 : ℝ≥0))).min (ht.const_mul g)).const_mul c
  let Q : Model T R n M D := { S with acc := fun d E y => c * min 1 (g * tilt S v d E y) }
  have hle : ∀ d E y, Q.acc d E y ≤ c := fun _ _ _ => mul_le_of_le_one_right' (min_le_left _ _)
  have hQ : Q.Ok τ := ⟨hS.1, hS.2.1, hc, fun d E y => (hle d E y).trans hc1, hS.2.2.2.2⟩
  have hp : Q.pass = c * ∫⁻ p, (min 1 (g * tilt S v p.1 p.2.1 p.2.2) : ℝ≥0) ∂S.data.prod (S.hidden.prod S.pieces) := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    simp only [← ENNReal.coe_mul]
    exact (three hc.coe_nnreal_ennreal).symm
  refine ⟨Q.acc, hle, hQ, fun J => ?_, hp ▸ ENNReal.mul_pos (by exact_mod_cast h0.ne') h1.ne'⟩
  obtain ⟨G, hG, h⟩ := near hQ (hm J) hv.1 (hv.2 J) (c * g)
  refine ⟨G, hG, h.trans (le_trans (le_of_eq ?_) ((mul_le_mul_right h2 c).trans_eq ?_))⟩
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    simp only [← hell_scale, mul_assoc]
    exact (three (Gauss.measurable_hell hc.coe_nnreal_real ((ht.const_mul g).const_mul c).coe_nnreal_real)).symm
  · rw [mul_left_comm]; exact congrArg _ hp.symm

end Share

/-- **Witness.** For any data and any `I ≥ 1` families of ML-DSA-65 challenges, each set of 17 among 25 signs on a best
sharing with a test whose chances to pick the challenges sum to at most 1. All premises of both parts of `PickCounts` hold,
and each challenge is picked with a positive chance. -/
theorem witness_pick (I : ℕ) (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data]
    (c : Fin I → D → Fin 256 → ℤ) (hI : 0 < I) (hm : ∀ i, Measurable (c i)) (hc : ∀ i d, IsChallenge (c i d)) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (P : Sets 25 17 → Fin I → Model 17 11 256 M D),
      Sharing a ψ ∧ Best ψ ∧ Hard 1.41 6.3 ∧ ∀ S, Picks a ψ 6.3 1.41 S (P S) ∧ (∀ d E y, ∑ i, (P S i).acc d E y ≤ 1) ∧
        ∀ i, (P S i).data = data ∧ (∀ d, (P S i).chal d = negacyclic (c i d)) ∧ 0 < (P S i).pass := by
  obtain ⟨M, a, ψ, ha, hb⟩ := exists_best 25 17 (by norm_num) (by norm_num)
  choose v hv using parts_of_best 25 17 M (by norm_num) a ψ ha hb
  have hI' : (1 : ℝ≥0) ≤ I := by exact_mod_cast hI
  have h0 : (0 : ℝ≥0) < I := zero_lt_one.trans_le hI'
  choose acc h1 h2 h3 h4 using fun S i => Share.capped_cut (ε := 1 / 2 ^ 64) (idle_ok (T := 17) data (hm i) (hc i) a 6.3 1.41)
    (miss_nonempty (by norm_num) S) (hv S) (by positivity) (inv_pos.2 h0) (inv_le_one_of_one_le₀ hI')
  refine ⟨M, a, ψ, fun S i => { idle 17 data (c i) a 6.3 1.41 with acc := acc S i }, ha, hb, Gauss.hard_vertex, fun S =>
    ⟨⟨⟨idle 17 data (c ⟨0, hI⟩) a 6.3 1.41, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => rfl⟩, h2 S, fun J => ?_⟩,
      fun d E y => (sum_le_sum fun i _ => h1 S i d E y).trans (by simp [h0.ne']), fun i => ⟨rfl, fun _ => rfl, h4 S i⟩⟩⟩
  choose G hG he using fun i => h3 S i J
  exact ⟨G, hG, (sum_le_sum fun i _ => he i).trans_eq (mul_sum _ _ _).symm⟩

/-- **Control: the proof must be key-free.** With two challenges, on a best sharing with a hard pair, a test meets all
other premises of both parts of `PickCounts` and always passes, which is more than 2/27. -/
theorem control_pick (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data]
    (c : Fin 2 → D → Fin 256 → ℤ) (hm : ∀ i, Measurable (c i)) (hc : ∀ i d, IsChallenge (c i d)) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (P₀ : Model 17 11 256 M D)
      (P : Fin 2 → Model 17 11 256 M D), Sharing a ψ ∧ Best ψ ∧ Hard 1.41 6.3 ∧ Alike P₀ P ∧ P₀.key = a ∧
        P₀.width = width65 ∧ (∀ r, P₀.spread r = if r.val < 5 then 6.3 else 1.41) ∧ (∀ i, (P i).Ok 49) ∧
        (∀ d E y, ∑ i, (P i).acc d E y ≤ 1) ∧ ∑ i, (P i).pass = 1 := by
  obtain ⟨M, a, ψ, ha, hb⟩ := exists_best 25 17 (by norm_num) (by norm_num)
  have h0 := Controls.always_ok data (hm 0) (hc 0) a 6.3 1.41
  refine ⟨M, a, ψ, idle 17 data (c 1) a 6.3 1.41, ![Controls.always data (c 0) a 6.3 1.41, idle 17 data (c 1) a 6.3 1.41],
    ha, hb, Gauss.hard_vertex, Fin.forall_fin_two.2 ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => rfl,
    Fin.forall_fin_two.2 ⟨h0, idle_ok data (hm 1) (hc 1) a 6.3 1.41⟩, fun d E y => by simp [Controls.always, idle], ?_⟩
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, pass_one h0 fun _ _ _ => rfl]
  simp [Model.pass, idle]

end LowerBounds.Reject.Masked.Rows.Witness
