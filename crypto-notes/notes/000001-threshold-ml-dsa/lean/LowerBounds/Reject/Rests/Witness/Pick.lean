import LowerBounds.Reject.Rests.Witness.Sixty
import LowerBounds.Reject.Masked.Rows.Witness.Pick
import LowerBounds.Reject.Masked.Counts.Witness.Controls
/-! # A pick among many challenges on latents: a witness and a control -/
noncomputable section
namespace LowerBounds.Reject.Rests.Witness
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Witness LowerBounds.Reject.Masked.Counts
open LowerBounds.Reject.Masked.Rows (Picks Alike)
open LowerBounds.Reject.Gauss (Vec negacyclic width65 Hard)
open scoped NNReal ENNReal

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

/-- A cut whose chance is scaled by `c` is key-free too. -/
theorem capped {ι : Type} {S : Model T R n M D} {miss : ι → Finset (Fin T)} {lack : ι → Fin M → ℝ} {v : Fin T → Fin M → ℝ}
    {τ ε : ℝ} (hS : S.Ok τ) (hm : ∀ J, (miss J).Nonempty) (hv : Parts S.key miss lack v) (hε : 0 < ε) {c : ℝ≥0}
    (h0 : 0 < c) (hc1 : c ≤ 1) : ∃ g : ℝ≥0, Model.Ok { S with acc := fun d E y => c * (cutTest S v g).acc d E y } τ ∧
      Masked.KeyFree { S with acc := fun d E y => c * (cutTest S v g).acc d E y } miss lack ε ∧
      0 < Model.pass { S with acc := fun d E y => c * (cutTest S v g).acc d E y } := by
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
  have hQ : Q.Ok τ := ⟨hS.1, hS.2.1, hc, fun d E y => (mul_le_of_le_one_right' (min_le_left _ _)).trans hc1, hS.2.2.2.2⟩
  have hp : Q.pass = c * ∫⁻ p, (min 1 (g * tilt S v p.1 p.2.1 p.2.2) : ℝ≥0) ∂S.data.prod (S.hidden.prod S.pieces) := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    simp only [← ENNReal.coe_mul]
    exact (three hc.coe_nnreal_ennreal).symm
  refine ⟨g, hQ, fun J => ?_, lt_of_lt_of_eq (ENNReal.mul_pos (by exact_mod_cast h0.ne') h1.ne') hp.symm⟩
  obtain ⟨G, hG, h⟩ := near hQ (hm J) hv.1 (hv.2 J) (c * g)
  refine ⟨G, hG, h.trans (le_trans (le_of_eq ?_) ((mul_le_mul_right h2 c).trans_eq ?_))⟩
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    simp only [← Rows.Witness.Share.hell_scale, mul_assoc]
    exact (three (Gauss.measurable_hell hc.coe_nnreal_real ((ht.const_mul g).const_mul c).coe_nnreal_real)).symm
  · rw [mul_left_comm]; exact congrArg _ hp.symm

/-- **Witness for many challenges.** For any data and any `I ≥ 1` families of ML-DSA-65 challenges, the replicated sharing meets every
premise of `PickSixty`. The chances to pick the challenges sum to at most 1, and each is picked with a positive chance. -/
theorem witness_pick (I : ℕ) (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data]
    (c : Fin I → D → Fin 256 → ℤ) (hI : 0 < I) (hm : ∀ i, Measurable (c i)) (hc : ∀ i d, IsChallenge (c i d)) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (P : Sets 25 17 → Fin I → Model 17 11 256 M D)
      (v : Sets 25 17 → Fin 17 → Fin M → ℝ), Sharing a ψ ∧ Hard 1.41 6.3 ∧
      ∀ S, (Picks a ψ 6.3 1.41 S (P S) ∧ Held ψ S (v S) ∧ factor (v S) ≤ 2 ^ 40 ∧ ∀ i, Reads (P S i) (v S) .latent) ∧
        (∀ d E y, ∑ i, (P S i).acc d E y ≤ 1) ∧
        ∀ i, (P S i).data = data ∧ (∀ d, (P S i).chal d = negacyclic (c i d)) ∧ 0 < (P S i).pass := by
  have hI' : (1 : ℝ≥0) ≤ I := by exact_mod_cast hI
  have h0 : (0 : ℝ≥0) < I := zero_lt_one.trans_le hI'
  have hS := fun i => Even.idle_ok (T := 17) data (hm i) (hc i) (fun _ : Fin (Fintype.card (Sets 25 (17 - 1))) => 1) 6.3 1.41
  choose g h2 h3 h4 using fun S i => capped (ε := 1 / 2 ^ 64) (hS i) (Even.miss_nonempty (by norm_num) S) (split_parts S)
    (by positivity) (inv_pos.2 h0) (inv_le_one_of_one_le₀ hI')
  refine ⟨_, _, _, fun S i => { Even.idle 17 data (c i) (fun _ => 1) 6.3 1.41 with acc := fun d E y => (I : ℝ≥0)⁻¹ *
    (cutTest (Even.idle 17 data (c i) (fun _ => 1) 6.3 1.41) (split S) (g S i)).acc d E y }, split, Even.sharing_unit,
    Gauss.hard_vertex, fun S => ⟨⟨⟨⟨Even.idle 17 data (c ⟨0, hI⟩) (fun _ => 1) 6.3 1.41, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl,
      fun _ => rfl⟩, h2 S, fun J => ?_⟩, split_held S, split_factor S, fun i => ?_⟩, fun d E y => (sum_le_sum fun i _ =>
        mul_le_of_le_one_right' (min_le_left _ _)).trans (by simp [h0.ne']), fun i => ⟨rfl, fun _ => rfl, h4 S i⟩⟩⟩
  · choose G hG he using fun i => h3 S i J
    exact ⟨G, hG, (sum_le_sum fun i _ => he i).trans_eq (mul_sum _ _ _).symm⟩
  · obtain ⟨r1, r2, r3⟩ := reads_both (hS i) (fun _ => rfl) (split S) (g S i) .latent
    exact ⟨r1, r2, fun d E y y' h => congrArg ((I : ℝ≥0)⁻¹ * ·) (r3 d E y y' h)⟩

/-- **Control: the proof must be key-free.** With two challenges, a test meets all other premises of `PickSixty` at every set and
always passes, which is more than 2/60. -/
theorem control_pick (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data]
    (c : Fin 2 → D → Fin 256 → ℤ) (hm : ∀ i, Measurable (c i)) (hc : ∀ i d, IsChallenge (c i d)) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (P₀ : Model 17 11 256 M D) (P : Fin 2 → Model 17 11 256 M D)
      (v : Sets 25 17 → Fin 17 → Fin M → ℝ), Sharing a ψ ∧ Hard 1.41 6.3 ∧ Alike P₀ P ∧ P₀.key = a ∧ P₀.width = width65 ∧
        (∀ r, P₀.spread r = if r.val < 5 then 6.3 else 1.41) ∧ (∀ i, (P i).Ok 49) ∧
        (∀ S, Held ψ S (v S) ∧ factor (v S) ≤ 2 ^ 40 ∧ ∀ i, Reads (P i) (v S) .latent) ∧
        (∀ d E y, ∑ i, (P i).acc d E y ≤ 1) ∧ ∑ i, (P i).pass = 1 := by
  have h0 := Controls.always_ok data (hm 0) (hc 0) (fun _ : Fin (Fintype.card (Sets 25 (17 - 1))) => 1) 6.3 1.41
  refine ⟨_, _, _, Even.idle 17 data (c 1) (fun _ => 1) 6.3 1.41, ![Controls.always data (c 0) (fun _ => 1) 6.3 1.41,
    Even.idle 17 data (c 1) (fun _ => 1) 6.3 1.41], split, Even.sharing_unit, Gauss.hard_vertex,
    Fin.forall_fin_two.2 ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => rfl,
    Fin.forall_fin_two.2 ⟨h0, Even.idle_ok data (hm 1) (hc 1) _ 6.3 1.41⟩, fun S => ⟨split_held S, split_factor S,
      Fin.forall_fin_two.2 ⟨reads_blind (c := c 0) (fun _ => rfl) (fun _ _ _ _ => rfl) _ _,
        reads_blind (c := c 1) (fun _ => rfl) (fun _ _ _ _ => rfl) _ _⟩⟩, fun d E y => by simp [Controls.always, Even.idle], ?_⟩
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, pass_one h0 fun _ _ _ => rfl]
  simp [Model.pass, Even.idle]

end LowerBounds.Reject.Rests.Witness
