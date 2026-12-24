import LowerBounds.Reject.AnyLaw.Shares.Statement
import LowerBounds.Reject.AnyLaw.Shares.Proof.CountsLines
import LowerBounds.Reject.AnyLaw.Covariance.Main
/-! # The counts on dependent shares, and the least eigenvalue -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec Hard)
open LowerBounds.Reject.AnyLaw.Covariance
open scoped ENNReal NNReal InnerProductSpace

namespace Counts
variable {T R n M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

theorem measurable_mul (C : Matrix (Fin n) (Fin n) ℝ) : Measurable (mul (R := R) C) := by
  unfold mul; fun_prop

theorem measurable_low {P : Protocol T R n M D Ω Msg} (hP : P.Ok) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (j : Fin T) (d : D) :
    Measurable (P.low δ j d) := by
  have : IsProbabilityMeasure (keyDist n fun r => P.reach j * P.spread r) := by unfold keyDist; infer_instance
  exact (reached _ _ (keyDist n fun r => P.reach j * P.spread r) (fun z u => P.piece j d (z - mul (P.chal d) u)) δ
    (((hP.1.1.2.2.2.1 j).1.comp measurable_prodMk_left).comp
      (measurable_fst.sub ((measurable_mul _).comp measurable_snd))) h0 h1).2

theorem measurable_rest (P : Protocol T R n M D Ω Msg) (d : D) (E : Material R n M) (x : Space M) :
    Measurable fun E' => mul (P.chal d) (P.along (P.redraw E E') x) := by
  refine (measurable_mul _).comp (measurable_pi_iff.2 fun rk => ?_)
  unfold Protocol.along Protocol.redraw
  fun_prop

/-- A mixture of translates is measurable and keeps the mass of the envelope. -/
theorem blurred_mass {P : Protocol T R n M D Ω Msg} (hP : P.Ok) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (j : Fin T) (d : D)
    (E : Material R n M) : Measurable (P.blurred δ j d E) ∧ ∫⁻ z, P.blurred δ j d E z = ∫⁻ z, P.low δ j d z := by
  have : IsProbabilityMeasure (material R n M) := by unfold material; infer_instance
  have hm : Measurable fun p : Vec R n × Material R n M =>
      P.low δ j d (p.1 - mul (P.chal d) (P.along (P.redraw E p.2) (P.part j - P.reach j • P.lack j))) :=
    (measurable_low hP h0 h1 j d).comp (measurable_fst.sub ((measurable_rest P d E _).comp measurable_snd))
  refine ⟨hm.lintegral_prod_right', ?_⟩
  unfold Protocol.blurred
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [lintegral_sub_right_eq_self]
  simp

/-- The same pieces with independent key parts, one along each `ω_j`. -/
def alone (P : Protocol T R n M D Ω Msg) : Parties T D (Vec R n) (Vec R n) where
  vol := volume
  data := P.data
  key j := keyDist n fun r => P.reach j * P.spread r
  shift d := mul (P.chal d)
  piece := P.piece
  keep := P.keep
  cap := P.cap

/-- The numbers at one size: a bound `x` on what the error gains at the cut 7.65, and a line. -/
def Enough (T N : ℕ) : Prop :=
  ∃ x a b ω : ℝ, gain (T * (1 / 2 ^ 64)) (tail 7.65) ≤ x ∧ x < 1 ∧ 0 < a ∧ 0 ≤ b ∧ 0 ≤ ω ∧ AllGood 7.65 a b ω ∧
    weight₁ ω + weight₂ ω + T * (1 / 10 ^ 6) ≤ T ∧ 0 < N ∧
    N * (((1 + 1 / 10 ^ 4) / (1 - 1 / 10 ^ 4)) ^ (2 * T) / (1 - x) ^ T * (a + b) ^ T) ≤
      1 - (1 + T * (T + 1) / (1 / 10 ^ 4) ^ 2) * (T * (1 / 2 ^ 64) / (1 / 10 ^ 5)) - T * x / (1 - 1 / 10 ^ 4) ^ 2

theorem gain_many {T : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : T ≤ t ^ 2) : gain (T * (1 / 2 ^ 64)) (tail 7.65) ≤ t * 0.00233 := by
  have h1 := (gain_tail_le (1 / 2 ^ 64) (K := 7.65) (by norm_num)).trans Gauss.gain_low
  have h2 : √(T : ℝ) ≤ t := sqrt_le_iff.2 ⟨ht, h⟩
  have h3 : 0 ≤ gain (1 / 2 ^ 64) (tail 7.65) := by unfold gain; positivity
  calc gain (T * (1 / 2 ^ 64)) (tail 7.65) = √T * gain (1 / 2 ^ 64) (tail 7.65) := by
        rw [gain, gain, sqrt_mul (Nat.cast_nonneg T), mul_assoc]
    _ ≤ _ := mul_le_mul h2 h1 h3 ht

theorem enough {T N : ℕ} (h : (T, N) ∈ [(9, 52), (13, 950), (17, 27000)]) : Enough T N := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, _, _, gain_many (t := 3) (by norm_num) (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num,
      allGood_nine, by unfold weight₁ weight₂; norm_num, by norm_num, by norm_num⟩
  · exact ⟨_, _, _, _, gain_many (t := 3.6056) (by norm_num) (by norm_num), by norm_num, by norm_num, by norm_num,
      by norm_num, allGood_thirteen, by unfold weight₁ weight₂; norm_num, by norm_num, by norm_num⟩
  · exact ⟨_, _, _, _, gain_many (t := 4.1232) (by norm_num) (by norm_num), by norm_num, by norm_num, by norm_num,
      by norm_num, allGood_seventeen, by unfold weight₁ weight₂; norm_num, by norm_num, by norm_num⟩

end Counts
open Counts

theorem attempts_of (h : LowerBound) : Attempts := by
  intro T N M D Ω Msg _ _ _ P ρ₁ ρ₂ hTN hP hC p1 p2 hρ hard hN hG hk
  obtain ⟨x, a, b, ω, hx, hx1, ha, hb, hω, G, hw, hN0, hc⟩ := enough hTN
  have main := h T 11 256 M D Ω Msg P _ (tail 7.65) (1 / 10 ^ 4) _ hP (by norm_num) hk (tail_pos _) (tail_le_one _)
    (by norm_num) (by norm_num) (by norm_num) hG
  have hx' : 0 < 1 - x := sub_pos.2 hx1
  have hT := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg T)
  refine le_one_div_of hN0 (by positivity) hc
    (sub_le_sub_left (div_le_div_of_nonneg_right hT (by positivity)) _) (main.trans ?_)
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hx'.le (by linarith) T))) ?_
  have : IsProbabilityMeasure (material 11 256 M) := by unfold material; infer_instance
  have : IsProbabilityMeasure P.talk.data := hP.1.1.2.1
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((a + b) ^ T)) fun E => ?_).trans (by simp)
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((a + b) ^ T)) fun d => ?_).trans (by simp)
  obtain ⟨α₁, α₂, q0, q1, q2, hS⟩ := Covariance.Narrow.shares (P := alone P) hN (hC d) d
  refine (lintegral_mono fun z =>
    mul_le_of_le_one_right' (ENNReal.coe_le_one_iff.2 (hP.1.1.2.2.2.2.2.2.2.2 d _))).trans ?_
  have hm := fun j => blurred_mass hP (tail_pos 7.65) (tail_le_one 7.65) j d E
  refine (lintegral_prod_entries volume (fun j => P.blurred (tail 7.65) j d E) fun j => (hm j).1).trans_le ?_
  refine (prod_le_prod' fun j _ => (hm j).2.trans_le ?_).trans (prod_shares_le ha hb hw q0 q1 q2)
  have e : (fun r => P.reach j * P.spread r) = blocks (P.reach j * ρ₁) (P.reach j * ρ₂) := by
    funext r; rw [hρ]; unfold blocks; split_ifs <;> rfl
  simp only [Protocol.low, e]
  exact party_le onePiece (by norm_num) hω G (hC d) ((hP.1.1.2.2.2.1 j).1.comp measurable_prodMk_left)
    ((hP.1.1.2.2.2.1 j).2 d) (mul_pos (hard j).1 p1) (mul_pos (hard j).1 p2) (hard j).2 (q0 j).1 (q0 j).2 (hS j)

theorem gapFromParts_holds : GapFromParts := by
  intro T R n M D Ω Msg _ _ P hP hr c
  have dual : ∀ j, ⟪P.part j, ∑ i, c i • P.lack i⟫_ℝ = c j * P.reach j := fun j => by
    rw [inner_sum, sum_eq_single j (fun i _ hi => ?_) (by simp), real_inner_smul_right, Protocol.reach]
    rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal (hP.2.2 j).1 ((hP.2.2 i).2.2 j hi.symm), mul_zero]
  have one : ∀ j, c j ^ 2 ≤ ‖P.part j‖ ^ 2 / P.reach j ^ 2 * ‖∑ i, c i • P.lack i‖ ^ 2 := fun j => by
    have h2 : 0 < P.reach j ^ 2 := by have := hr j; positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h2, ← mul_pow, ← dual j, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have all := sum_le_sum fun j (_ : j ∈ univ) => one j
  rw [← sum_mul] at all
  have h0 : 0 ≤ ∑ j, ‖P.part j‖ ^ 2 / P.reach j ^ 2 := sum_nonneg fun j _ => by positivity
  rcases h0.eq_or_lt with e | e
  · rw [← e]; simp
  · rwa [one_div, inv_mul_le_iff₀ e]

end LowerBounds.Reject.AnyLaw.Shares
