import LowerBounds.Reject.AnyLaw.Shares.Witness.Cut
import LowerBounds.Reject.AnyLaw.Covariance.Witness.Controls
/-! # The premises of the counts can be met, and three of them cannot be dropped -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Witness
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State negacyclic width65 Hard)
open LowerBounds.Reject.AnyLaw.Covariance (ChallengeOk blocks width65_pos challengeOk_negacyclic)
open LowerBounds.Reject.Talk (cutKeep)
open scoped ENNReal NNReal InnerProductSpace

/-- The unit vector of signer `j`. -/
def unit {T : ℕ} (j : Fin T) : Space T := EuclideanSpace.single j 1

theorem inner_unit {T : ℕ} (i j : Fin T) : ⟪unit i, unit j⟫_ℝ = if i = j then 1 else 0 := by
  simp [unit, EuclideanSpace.inner_single_left]

theorem norm_unit {T : ℕ} (j : Fin T) : ‖unit j‖ = 1 := by simp [unit]

theorem unit_ne {T : ℕ} (i j : Fin T) (h : i ≠ j) : ⟪unit i, unit j⟫_ℝ = 0 := by rw [inner_unit, if_neg h]

theorem gap_unit {T R n : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω] {P : Protocol T R n T D Ω Msg}
    (hT : T ≤ 17) (h : P.lack = unit) : P.Gap (1 / 10 ^ 5) := by
  have : (T : ℝ) ≤ 17 := by exact_mod_cast hT
  exact gap_of_dual (k := unit) (fun i j => by rw [h, inner_unit]) (by norm_num) (by simp [norm_unit]; linarith)

theorem hard_one {a : ℝ} (h : a = 1) : 0 < a ∧ Hard (a * 1.41) (a * 6.3) := by
  rw [h, one_mul, one_mul]; exact ⟨one_pos, Gauss.hard_vertex⟩

theorem cut_units {T : ℕ} {D : Type} [MeasurableSpace D] {data : Measure D} [IsProbabilityMeasure data]
    {c : D → Fin 256 → ℤ} (hT : 0 < T) (hT' : T ≤ 17) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) {g μ : ℝ} {s N : ℕ}
    (hg : 0 ≤ g) (hs : 0 < s) (hμ0 : 0 ≤ μ)
    (hμ : ∀ d j, ∫⁻ x, ENNReal.ofReal
      ((Gauss.equal65 T (PMF.pure ()) (fun _ => c d) 6.3 1.41 fun _ _ => 0).ratio j () x ^ (s + 1))
      ∂(Gauss.equal65 T (PMF.pure ()) (fun _ => c d) 6.3 1.41 fun _ _ => 0).stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (2.7182818283 * s) ^ 2 ≤ 1 / 2 ^ 64 * (g - T * (g ^ (s + 1) * μ))) (hN : 0 < N)
    (hp : 1 / (N : ℝ) ≤ g ^ (T - 1) * (g - T * (g ^ (s + 1) * μ))) :
    ∃ P : Protocol T 11 256 T D ℝ Bool, P.data = data ∧ (∀ d, P.chal d = negacyclic (c d)) ∧ P.part = unit ∧ P.Ok ∧
      (∀ d, ChallengeOk 49 (P.chal d)) ∧ P.spread = blocks 6.3 1.41 ∧
      (∀ j, 0 < P.reach j ∧ Hard (P.reach j * 1.41) (P.reach j * 6.3)) ∧ Narrow P ∧ P.Gap (1 / 10 ^ 5) ∧
      P.KeyFree (1 / 2 ^ 64) ∧ 1 / N ≤ P.pass := by
  obtain ⟨h1, h2, h3⟩ := cut_shared (S := setting T data c width65 fun _ => blocks 6.3 1.41) (ρ := blocks 6.3 1.41)
    (k := unit) (ω := unit) (ok_setting hm) (pieces_setting hT width65_pos) hT (fun j r => by rw [norm_unit, one_mul]; rfl)
    norm_unit unit_ne hg hs (by norm_num) hμ0 (fun j d => hμ d j) (Gauss.error_le hs (by positivity) he)
  exact ⟨_, rfl, fun _ => rfl, rfl, h1, fun d => challengeOk_negacyclic (hc d), rfl,
    fun j => hard_one ((inner_unit j j).trans (if_pos rfl)), narrow_setting hT, gap_unit hT' rfl, h2,
    (Gauss.one_div_le_ofReal hN hp).trans h3⟩

/-- **Witness on independent parts.** For any distribution of ML-DSA-65 challenges, the local cut spoken in turn meets
every premise of the counts 52, 950 and 27,000, and passes at least once in 250, 15,200 and 1,950,000 attempts. -/
theorem witness_independent (T N : ℕ) (hT : (T, N) ∈ [(9, 250), (13, 15200), (17, 1950000)]) (D : Type)
    [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Protocol T 11 256 T D ℝ Bool, P.data = data ∧ (∀ d, P.chal d = negacyclic (c d)) ∧ P.part = unit ∧ P.Ok ∧
      (∀ d, ChallengeOk 49 (P.chal d)) ∧ P.spread = blocks 6.3 1.41 ∧
      (∀ j, 0 < P.reach j ∧ Hard (P.reach j * 1.41) (P.reach j * 6.3)) ∧ Narrow P ∧ P.Gap (1 / 10 ^ 5) ∧
      P.KeyFree (1 / 2 ^ 64) ∧ 1 / N ≤ P.pass := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hT
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine cut_units (g := 0.5429) (s := 86) ?_ ?_ hm hc ?_ ?_ ?_ (fun d j => Gauss.moment_equal ?_ (fun _ => hc d) 86
      (y₁ := 0.5826) (y₂ := 0.4645) (X₁ := 4.102) (X₂ := 7.412) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j ()) ?_ ?_ ?_ <;> norm_num
  · refine cut_units (g := 0.477) (s := 72) ?_ ?_ hm hc ?_ ?_ ?_ (fun d j => Gauss.moment_equal ?_ (fun _ => hc d) 72
      (y₁ := 0.5765) (y₂ := 0.4566) (X₁ := 4.216) (X₂ := 7.752) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j ()) ?_ ?_ ?_ <;> norm_num
  · refine cut_units (g := 0.4267) (s := 63) ?_ ?_ hm hc ?_ ?_ ?_ (fun d j => Gauss.moment_equal ?_ (fun _ => hc d) 63
      (y₁ := 0.5751) (y₂ := 0.4549) (X₁ := 4.243) (X₂ := 7.828) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j ()) ?_ ?_ ?_ <;> norm_num

theorem short {T : ℕ} (hT : 0 < T) (hT' : T ≤ 17) {x σ a : ℝ} (hσ : 0 < σ) (h : x * 17 ≤ a * σ ^ 2) (hx : 0 ≤ x) :
    x / (1 / T * σ ^ 2) ≤ a := by
  have t0 : (0 : ℝ) < T := by exact_mod_cast hT
  have t1 : (T : ℝ) ≤ 17 := by exact_mod_cast hT'
  rw [one_div_mul_eq_div, div_div_eq_mul_div, div_le_iff₀ (pow_pos hσ 2)]
  exact (mul_le_mul_of_nonneg_left t1 hx).trans h

theorem always_units {T : ℕ} {D : Type} [MeasurableSpace D] {data : Measure D} [IsProbabilityMeasure data]
    {c : D → Fin 256 → ℤ} (hT : 0 < T) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) {σ ρ : Fin 11 → ℝ}
    (hσ : ∀ r, 0 < σ r) :
    let P := turns (setting T data c σ fun _ => ρ) ρ unit unit fun _ _ _ => 1
    P.Ok ∧ P.pass = 1 ∧ ((∀ r, ρ r ^ 2 / (1 / T * σ r ^ 2) ≤ 1 / 2 ^ 90) → P.KeyFree (1 / 2 ^ 64)) :=
  have hp := pieces_setting (data := data) (c := c) (ϱ := fun _ => ρ) hT hσ
  ⟨ok_turns (ok_setting hm) hp (fun _ => measurable_const) norm_unit unit_ne, pass_always (ok_setting hm) hp, fun h =>
    keyFree_always (ok_setting hm) hp (fun j r => by rw [norm_unit, one_mul]; rfl) unit_ne (by norm_num) fun j d =>
      (moment_setting hT hσ hc (fun _ => h) (y := 1 - 1 / 2 ^ 77) (X := 1 + 1 / 2 ^ 70) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) j d).trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩

/-- **Control: the proof must be key-free.** A protocol meets every other premise of the counts and always passes. -/
theorem control_shown (T : ℕ) (hT : 0 < T) (hT' : T ≤ 17) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Protocol T 11 256 T D ℝ Bool, P.data = data ∧ P.Ok ∧ (∀ d, ChallengeOk 49 (P.chal d)) ∧
      P.spread = blocks 6.3 1.41 ∧ (∀ j, 0 < P.reach j ∧ Hard (P.reach j * 1.41) (P.reach j * 6.3)) ∧ Narrow P ∧
      P.Gap (1 / 10 ^ 5) ∧ P.pass = 1 := by
  obtain ⟨h1, h2, -⟩ := always_units (data := data) hT hm hc (ρ := blocks 6.3 1.41) width65_pos
  exact ⟨_, rfl, h1, fun d => challengeOk_negacyclic (hc d), rfl, fun j => hard_one ((inner_unit j j).trans (if_pos rfl)),
    narrow_setting hT, gap_unit hT' rfl, h2⟩

/-- **Control: the parts must be hard.** With deviations `2^-50`, a protocol meets every other premise and always passes. -/
theorem control_narrow (T : ℕ) (hT : 0 < T) (hT' : T ≤ 17) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Protocol T 11 256 T D ℝ Bool, P.data = data ∧ P.Ok ∧ (∀ d, ChallengeOk 49 (P.chal d)) ∧
      P.spread = blocks (1 / 2 ^ 50) (1 / 2 ^ 50) ∧ (∀ j, P.reach j = 1) ∧ Narrow P ∧ P.Gap (1 / 10 ^ 5) ∧
      P.KeyFree (1 / 2 ^ 64) ∧ P.pass = 1 := by
  obtain ⟨h1, h2, h3⟩ := always_units (data := data) hT hm hc (ρ := blocks (1 / 2 ^ 50) (1 / 2 ^ 50)) width65_pos
  exact ⟨_, rfl, h1, fun d => challengeOk_negacyclic (hc d), rfl, fun j => (inner_unit j j).trans (if_pos rfl),
    narrow_setting hT, gap_unit hT' rfl, h3 fun r => short hT hT' (width65_pos r)
      (by unfold blocks width65; split_ifs <;> norm_num) (sq_nonneg _), h2⟩

/-- **Control: the covariances must be bounded.** With pieces of a nonce of width `2^50`, a protocol meets every other
premise and always passes. -/
theorem control_wide (T : ℕ) (hT : 0 < T) (hT' : T ≤ 17) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Protocol T 11 256 T D ℝ Bool, P.data = data ∧ P.Ok ∧ (∀ d, ChallengeOk 49 (P.chal d)) ∧
      P.spread = blocks 6.3 1.41 ∧ (∀ j, 0 < P.reach j ∧ Hard (P.reach j * 1.41) (P.reach j * 6.3)) ∧
      P.Gap (1 / 10 ^ 5) ∧ P.KeyFree (1 / 2 ^ 64) ∧ P.pass = 1 := by
  obtain ⟨h1, h2, h3⟩ := always_units (data := data) hT hm hc (ρ := blocks 6.3 1.41) (σ := fun _ => 2 ^ 50)
    fun _ => by norm_num
  exact ⟨_, rfl, h1, fun d => challengeOk_negacyclic (hc d), rfl, fun j => hard_one ((inner_unit j j).trans (if_pos rfl)),
    gap_unit hT' rfl, h3 fun r => short hT hT' (by norm_num) (by unfold blocks; split_ifs <;> norm_num) (sq_nonneg _), h2⟩

end LowerBounds.Reject.AnyLaw.Shares.Witness
