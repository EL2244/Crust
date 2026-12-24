import Pingo.Robust.Proof.Design.Loop
import Pingo.Scores.Proof.Rotations

/-! # The mean lack and the tail at a challenge for each cheater -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open MeasureTheory Finset Classical JointTest JointTest.Proof Coin Pingo.Relation
open Scores (Exact Rotations free tops bottoms shift worst lackMean tailMean rowZ rowTail)
open Scores.Proof (pair high low' preserving_pair measurable_sum_high measurable_sum_low' mean_tops mean_bottoms unif_pi
  preserving_restrict lintegral_toMeasure provable_mem le_worst tuned_of row_facts lack_le deltaPlus_le deltaMinus_le
  ofReal_split worst_ne_top exception_le factor_le upper_le norm_unit)
open Common
open scoped ENNReal RealInnerProductSpace

section
variable {J T : Type} [Fintype J] [MeasurableSpace T] {τ : Measure T} {rot : T → Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257}

/-- Shells and cosines of the cheaters are independent and free, at a challenge for each. -/
theorem preserving_pairs (h : Exact T τ rot) (r : Row) (c : J → Fin 256 → ℤ) (x : J → Early) :
    MeasurePreserving (fun (t : J → T × ℤ) j => pair rot r (c j) (x j) (t j)) (Measure.pi fun _ => τ.prod shift.toMeasure)
      (Measure.pi fun _ => free) :=
  haveI := h.1
  measurePreserving_pi _ _ fun j => preserving_pair h r (c j) (x j)

theorem lintegral_free (h : Exact T τ rot) (r : Row) (c : J → Fin 256 → ℤ) (x : J → Early) {k : ℝ} {ν : J → Measure (T × ℤ)}
    [∀ j, IsProbabilityMeasure (ν j)] (hν : ∀ j, ν j ≤ ENNReal.ofReal k • τ.prod shift.toMeasure) (F G : ℤ → ℝ≥0∞) :
    ∫⁻ t, F (∑ j, high r (pair rot r (c j) (x j) (t j))) + G (∑ j, low' r (pair rot r (c j) (x j) (t j))) ∂Measure.pi ν ≤
      .ofReal k ^ Fintype.card J * (mean (tops J r) F + mean (bottoms J r) G) := by
  have := h.1
  refine (lintegral_mono' (Scores.Proof.pi_le hν) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul, mean_tops, mean_bottoms,
    ← lintegral_add_left (measurable_sum_high r F),
    ← (preserving_pairs h r c x).lintegral_comp ((measurable_sum_high r F).fun_add (measurable_sum_low' r G))]
end

variable {Γ : Family} {C : Finset (Party Γ)} {A : Team Γ} {e : Party Γ → Option Early} {c : Party Γ → Challenge}

theorem mean_le_free {k x : ℝ} (hr : Tuned Γ.row) (R : Rotations Γ.tw k x) {F G : ℤ → ℝ≥0∞} (hF : Monotone F) (hG : Antitone G)
    {Φ : (Party Γ → Γ.tw.W) → ℝ≥0∞} {K : ℝ≥0∞} (h0 : ∀ ω, ¬ Able C A e ω c → Φ ω = 0)
    (h1 : ∀ ω, Able C A e ω c → Φ ω ≤ F (roof C A e ω c) + G (ground C A e ω c)) (hK : ∀ ω, Φ ω ≤ K) :
    mean (unif _) Φ ≤ .ofReal k ^ #(A.1 ∩ C) * (mean (tops ↥(A.1 ∩ C) Γ.row) F + mean (bottoms ↥(A.1 ∩ C) Γ.row) G) +
      #(A.1 ∩ C) * (.ofReal x * K) := by
  obtain ⟨T, _, τ, rot, p, ex, _, snd, le, bad⟩ := R.behind
  set S := toMeasurable p {y | ¬ Γ.tw.void y.2 ∧ ¬ Near near (Γ.tw.matrix y.2) (rot y.1)}
  have mS : MeasurableSet S := measurableSet_toMeasurable _ _
  have ms : Measurable (Prod.map id Γ.tw.shift : T × Γ.tw.W → T × ℤ) := measurable_id.prodMap Measurable.of_discrete
  have := (Measure.isProbabilityMeasure_map_iff (μ := p) ms.aemeasurable).2 inferInstance
  let x' : ↥(A.1 ∩ C) → Early := fun j => (e j).getD ⟨0, 0⟩
  let c' : ↥(A.1 ∩ C) → Challenge := fun j => c j
  let H : (↥(A.1 ∩ C) → T × ℤ) → ℝ≥0∞ := fun t => F (∑ j, high Γ.row (pair rot Γ.row (c' j) (x' j) (t j))) +
    G (∑ j, low' Γ.row (pair rot Γ.row (c' j) (x' j) (t j)))
  have mH : Measurable H := ((measurable_sum_high Γ.row F).fun_add (measurable_sum_low' Γ.row G)).comp
    (preserving_pairs ex Γ.row c' x').measurable
  have p1 : MeasurePreserving (fun (y : Party Γ → T × Γ.tw.W) j => (y j).2) (Measure.pi fun _ => p) (unif _).toMeasure :=
    unif_pi (ι := Party Γ) (W := Γ.tw.W) ▸ measurePreserving_pi _ _ fun _ => ⟨measurable_snd, snd⟩
  have p2 := (measurePreserving_pi (fun _ : ↥(A.1 ∩ C) => p) _ fun _ => ⟨ms, rfl⟩).comp (preserving_restrict p (A.1 ∩ C))
  rw [← lintegral_toMeasure, ← p1.lintegral_comp Measurable.of_discrete]
  calc _ ≤ ∫⁻ y, H (fun j => Prod.map id Γ.tw.shift (y j)) + ∑ j ∈ A.1 ∩ C, S.indicator (fun _ => K) (y j)
        ∂Measure.pi fun _ : Party Γ => p := by
        refine lintegral_mono fun y => ?_
        by_cases b : ∃ j ∈ A.1 ∩ C, y j ∈ S
        · obtain ⟨j, hj, b⟩ := b
          exact (hK _).trans (le_add_left ((Set.indicator_of_mem b fun _ => K).ge.trans
            (single_le_sum (f := fun j => S.indicator (fun _ => K) (y j)) (fun _ _ => zero_le) hj)))
        by_cases o : Able C A e (fun j => (y j).2) c
        swap; · rw [h0 _ o]; exact zero_le
        have near : ∀ j ∈ A.1 ∩ C, ¬ Γ.tw.void (y j).2 → Near near (Γ.tw.matrix (y j).2) (rot (y j).1) := fun j hj v => by
          by_contra n; exact b ⟨j, hj, subset_toMeasurable _ _ ⟨v, n⟩⟩
        refine (h1 _ o).trans (le_add_right (add_le_add (hF ?_) (hG ?_)))
        · rw [roof, ← sum_coe_sort (A.1 ∩ C)]
          exact sum_le_sum fun j _ => (provable_mem hr (near j j.2) (ends_provable hr o j.2).1).2
        · rw [ground, ← sum_coe_sort (A.1 ∩ C)]
          exact sum_le_sum fun (j : ↥(A.1 ∩ C)) _ => (provable_mem hr (near j j.2) (ends_provable hr o j.2).2).1
    _ ≤ _ := by
        rw [lintegral_add_left (f := fun y : Party Γ → T × Γ.tw.W => H fun j => Prod.map id Γ.tw.shift (y j))
          (mH.comp p2.measurable), lintegral_finsetSum _ (f := fun j (y : Party Γ → T × Γ.tw.W) => S.indicator (fun _ => K) (y j))
          fun j _ => (measurable_const.indicator mS).comp (measurable_pi_apply j)]
        refine add_le_add ((p2.lintegral_comp mH).trans_le ((lintegral_free ex _ c' x' (fun _ => le) F G).trans_eq
          (by rw [Fintype.card_coe]))) ?_
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun j _ => ?_
        rw [(measurePreserving_eval (fun _ : Party Γ => p) j).lintegral_comp (measurable_const.indicator mS),
          lintegral_indicator_const mS, measure_toMeasurable, mul_comm]
        exact mul_le_mul_left bad _

theorem top_le {k x : ℝ} (hr : Tuned Γ.row) (R : Rotations Γ.tw k x) {ω : Party Γ → Γ.tw.W} (o : Able C A e ω c) :
    roof C A e ω c * delta ≤ #(A.1 ∩ C) * 4.1 := by
  rw [roof, Int.cast_sum, sum_mul, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  have a := (provable_mem (rot := Γ.tw.turn) hr (R.own (ω j)) (ends_provable hr o hj).1).2
  refine (mul_le_mul_of_nonneg_right (Int.cast_le.2 a) delta_pos.le).trans (upper_le hr _ ?_)
  refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans_eq ?_)
  rw [LinearIsometryEquiv.norm_map, norm_unit, norm_unit, one_mul]

theorem fromRotations : FromRotations := by
  intro Γ C hr hC R
  have tu := tuned_of hr
  obtain ⟨-, -, -, -, f8⟩ := row_facts _ hr
  have ep := Coin.Proof.eps_pos
  have k0 : (0 : ℝ) ≤ 1 + 2 ^ (-21.5 : ℝ) := by positivity
  have n : ∀ A : Team Γ, #(A.1 ∩ C) ≤ Γ.row.f := fun A => (card_le_card inter_subset_right).trans hC
  have fac : ∀ A : Team Γ, ENNReal.ofReal (1 + eps) * .ofReal (1 + 2 ^ (-21.5 : ℝ)) ^ #(A.1 ∩ C) ≤ .ofReal (1 + 1 / 10 ^ 5) :=
    fun A => by
      rw [← ENNReal.ofReal_pow k0, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (factor_le (by have := n A; omega))
  constructor <;> intro A e c _
  · have b : ∀ ω, Able C A e ω c → ∑' v, lackAt C A e ω c v ≤ .ofReal (1 + eps) * Γ.row.deltaPlus (honest C A) (roof C A e ω c) +
        .ofReal (1 + eps) * Γ.row.deltaMinus (honest C A) (ground C A e ω c) := fun ω o => by
      simp only [lackAt, if_pos o, ← mul_add]; exact lack_le _ _ le_rfl le_rfl
    have z : ∀ ω, ¬ Able C A e ω c → ∑' v, lackAt C A e ω c v = 0 := fun ω o => by simp only [lackAt, if_neg o, tsum_zero]
    refine (mean_le_free tu R (K := .ofReal ((1 + eps) * (Real.exp 33 + 1)))
      (fun _ _ h => mul_le_mul_right ((Coin.Proof.lack _ _).2.1 h) _) (fun _ _ h => mul_le_mul_right ((Coin.Proof.lack _ _).2.2 h) _)
      z b fun ω => ?_).trans ?_
    · by_cases o : Able C A e ω c
      swap; · rw [z ω o]; exact zero_le
      refine (b ω o).trans ?_
      rw [← mul_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one, ENNReal.ofReal_one]
      refine mul_le_mul_right (add_le_add (deltaPlus_le _ _ _ ((top_le tu R o).trans ?_)) (deltaMinus_le _ _ _)) _
      have : (#(A.1 ∩ C) : ℝ) ≤ 8 := by exact_mod_cast (n A).trans f8
      linarith
    · rw [mean_mul, mean_mul, ← mul_add, ← mul_assoc, mul_comm _ (ENNReal.ofReal (1 + eps)), rowZ,
        show ∀ a b : ℝ, 1 + a + b - 1 = a + b from fun a b => by ring, ofReal_split (worst_ne_top hr) (by positivity)]
      refine add_le_add (mul_le_mul' (fac A) (le_worst hr hC A).1) ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (exception_le ((n A).trans f8))
  · have d := delta_pos
    refine (mean_le_free tu R (K := 1) (F := fun m => mean (honest C A) fun n => ind (7.3 < (n + m : ℤ) * delta))
      (G := fun m => mean (honest C A) fun n => ind ((n + m : ℤ) * delta < -7.3))
      (fun a b h => mean_ind_mono _ fun n _ l => l.trans_le (by gcongr))
      (fun a b h => mean_ind_mono _ fun n _ l => lt_of_le_of_lt (by gcongr) l)
      (fun ω o => (mean_ind_eq_zero _ _).2 fun _ _ h => o h.1) (fun ω o => ?_) fun ω => mean_ind_le_one _ _).trans ?_
    · refine (mean_ind_mono _ fun n _ h => ?_).trans (mean_ind_or_le _ _ _)
      have le := ground_le_roof tu o
      have le' : ((n + ground C A e ω c : ℤ) : ℝ) * delta ≤ (n + roof C A e ω c : ℤ) * delta := by gcongr
      by_contra no
      push Not at no
      refine h.2 ⟨?_, ?_⟩ <;> rw [Int.cast_abs, ← abs_of_pos d, ← abs_mul, abs_le] <;> constructor <;> linarith [no.1, no.2]
    · have fin : worst Γ.row tailMean ≠ ⊤ := ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ => (ENNReal.add_ne_top.2
        ⟨mean_ne_top _ fun _ => mean_ind_le_one _ _, mean_ne_top _ fun _ => mean_ind_le_one _ _⟩).lt_top).ne
      rw [rowTail, ofReal_split fin (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_one]
      refine add_le_add (mul_le_mul' (le_trans (le_mul_of_one_le_left' ?_) (fac A)) (le_worst hr hC A).2)
        (mul_le_mul_left (Nat.cast_le.2 (n A)) _)
      exact ENNReal.one_le_ofReal.2 (by linarith)

end Pingo.Robust.Proof.Design
