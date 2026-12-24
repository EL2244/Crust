import LowerBounds.Reject.Talk.Calls.Proof.Views
import LowerBounds.Reject.Talk.Calls.Proof.Class
/-! # The bound with calls at fixed data -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]

namespace Calls
variable {P : Calls T R n J D Ω Msg C Γ}

/-- The error of the simulation at one view and one challenge. -/
def errorOf (P : Calls T R n J D Ω Msg C Γ) (j : Fin T)
    (G : Log T Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ) (d : D) (v : Log T Msg) (k : Fin J) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (P.density j (P.chal d k) (P.chance j d x v k) u z) (G v k (d, x, z)))
    ∂volume ∂P.gauss.keyDist j ∂P.play

theorem sum_errorOf_le (j : Fin T) (G : Log T Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ) (d : D) :
    ∑' v, ∑ k, P.errorOf j G d v k ≤ P.errorAt j (P.chance j) G d := by
  unfold errorOf Setting.errorAt
  refine (ENNReal.tsum_le_tsum fun v => sum_lintegral_le _ _ _).trans
    ((tsum_lintegral_le _ _).trans (lintegral_mono fun x => ?_))
  exact (ENNReal.tsum_le_tsum fun v => sum_lintegral_le _ _ _).trans (tsum_lintegral_le _ _)

/-- The bound for the passes with one challenge whose views lie in one class `Q`, along which `I` is apart. -/
theorem class_at [Countable Msg] [Countable C] (hP : P.Ok) (h : P.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ}
    (hτ : 0 < τ) (hc : P.ChallengesOk τ) (hw : Weights n τ w) (hs : ∀ j r, 0 < w r → P.spread j r ≠ 0) (hK : 0 < K)
    (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η) {G : Fin T → Log T Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ}
    (hG : ∀ j v k, Measurable (G j v k)) (d : D) (I : Finset (Fin T)) (k : Fin J) (Q : Log T Msg → Prop)
    [DecidablePred Q] (hQ : ∀ S l, Q (see S l) ↔ Q l) (hA : ∀ l, Q l → P.Apart d l I) :
    ∑' v, ∫⁻ x, (if Q v then P.tapes {γ | P.Shows d Iᶜ v k x γ} else 0) ∂P.play ≤
      ∏ j ∈ I, ENNReal.ofReal ((1 + η) * P.gauss.kept j τ K κ w) +
        ∑ j ∈ I, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) *
          ∑' v, if Q v then P.errorOf j (G j) d v k else 0 := by
  classical
  have := prob_tapes hP
  have := Setting.prob_play hP.1
  have hm : ∀ (S : Finset (Fin T)) v, Measurable fun x => if Q v then P.tapes {γ | P.Shows d S v k x γ} else 0 :=
    fun S v => by
      split_ifs
      exacts [measurable_tapes hP d S v k, measurable_const]
  have h1 : ∀ (S : Finset (Fin T)) x, ∑' v, (if Q v then P.tapes {γ | P.Shows d S v k x γ} else 0) ≤ 1 :=
    fun S x => le_trans (ENNReal.tsum_le_tsum fun v => by split_ifs <;> simp) (tsum_tapes_le hP d S k x)
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [prod_empty, sum_empty, add_zero]
    exact (tsum_lintegral_le _ _).trans ((lintegral_mono (h1 _)).trans (by simp))
  refine (P.toSetting.class_le hP.1 h hτ (P.chal d k) (hc d k).1 (hc d k).2 hw hs hK hκ hκ2 hη I (hm Iᶜ) (h1 Iᶜ)
    (fun v x₀ => ?_) (t := fun j v x => if Q v then P.tapes {γ | P.Shows d {j}ᶜ v k x γ} else 0)
    (fun j v => hm _ v) (fun j v x => ?_) (fun _ => see Iᶜ) (fun j hj a x => ?_)
    (G := fun j v p => if Q v then G j v k (d, p.1, p.2) else 0) fun j v => ?_).trans (le_of_eq ?_)
  · by_cases hv : Q v
    · simpa only [if_pos hv] using factor hP hI (hA v hv) k x₀
    · obtain ⟨a, ha⟩ := hI
      exact ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ => zero_le_one, fun x => by
        rw [if_neg hv, prod_eq_zero ha rfl]⟩
  · split_ifs
    exacts [prob_le_one, zero_le_one]
  · by_cases ha : Q a
    · rw [if_pos ha, tapes_eq_tsum hP d (S' := {j}ᶜ) (compl_subset_compl.2 (singleton_subset_iff.2 hj))]
      refine tsum_congr fun v => ?_
      by_cases e : see Iᶜ v = a
      · rw [if_pos e, if_pos e, if_pos ((hQ Iᶜ v).1 (e ▸ ha))]
      · rw [if_neg e, if_neg e]
    · rw [if_neg ha]
      refine (ENNReal.tsum_eq_zero.2 fun v => ?_).symm
      by_cases e : see Iᶜ v = a
      · rw [if_pos e, if_neg fun hv => ha (e ▸ (hQ Iᶜ v).2 hv)]
      · rw [if_neg e]
  · split_ifs
    exacts [(hG j v k).comp measurable_prodMk_left, measurable_const]
  · congr 1
    refine sum_congr rfl fun j _ => congrArg _ (tsum_congr fun v => ?_)
    by_cases hv : Q v
    · simp only [if_pos hv, chance_eq hP, errorOf]
    · simp [if_neg hv, Setting.density, hell]

/-- At fixed data, the chance of a pass is at most `N J` times the bound for one set, plus the errors. -/
theorem pass_at [Countable Msg] [Countable C] (hP : P.Ok) (h : P.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ}
    (hτ : 0 < τ) (hc : P.ChallengesOk τ) (hw : Weights n τ w) (hs : ∀ j r, 0 < w r → P.spread j r ≠ 0) (hK : 0 < K)
    (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η) {G : Fin T → Log T Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ}
    (hG : ∀ j v k, Measurable (G j v k)) (d : D) {N : ℕ} {I : Fin N → Finset (Fin T)} {B : Finset (Fin T)}
    (hB : ∀ a, I a ⊆ B) (hI : ∀ x γ l k, P.Passes d x γ l k → ∃ a, P.Apart d l (I a)) {b : ℝ≥0∞}
    (hb : ∀ a, ∏ j ∈ I a, ENNReal.ofReal ((1 + η) * P.gauss.kept j τ K κ w) ≤ b) :
    P.play.prod P.tapes {p | ∃ l k, P.Passes d p.1 p.2 l k} ≤ N * J * b +
      ∑ j ∈ B, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * P.errorAt j (P.chance j) (G j) d := by
  classical
  have := prob_tapes hP
  set lam := ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2)
  let f : (Finset (Fin T) → Prop) → Option (Fin N) := fun A => if hA : ∃ a, A (I a) then some hA.choose else none
  let cls : Log T Msg → Option (Fin N) := fun v => f (P.Apart d v)
  have hsee : ∀ S l, cls (see S l) = cls l := fun S l => congrArg f (apart_see S d l)
  have hcls : ∀ a l, cls l = some a → P.Apart d l (I a) := fun a l e => by
    simp only [cls, f] at e
    split_ifs at e with hA
    obtain rfl := Option.some.inj e
    exact hA.choose_spec
  have hsub : {p : (Fin T → Hold R n Ω) × (C → Γ) | ∃ l k, P.Passes d p.1 p.2 l k} ⊆
      ⋃ a, ⋃ k, ⋃ v, if cls v = some a then {p | P.Shows d (I a)ᶜ v k p.1 p.2} else ∅ := by
    rintro p ⟨l, k, hl⟩
    have hA := hI _ _ _ _ hl
    have e : cls l = some hA.choose := dif_pos hA
    simp only [Set.mem_iUnion, Set.mem_ite_empty_right]
    exact ⟨hA.choose, k, see _ l, (hsee _ l).trans e, l, hl, rfl⟩
  have hone : ∀ a k v, P.play.prod P.tapes (if cls v = some a then {p | P.Shows d (I a)ᶜ v k p.1 p.2} else ∅) =
      ∫⁻ x, (if cls v = some a then P.tapes {γ | P.Shows d (I a)ᶜ v k x γ} else 0) ∂P.play := fun a k v => by
    split_ifs
    · exact Measure.prod_apply ((measurableSet_shows hP (I a)ᶜ v k).preimage (measurable_prodMk_left (x := d)))
    · simp
  calc P.play.prod P.tapes {p | ∃ l k, P.Passes d p.1 p.2 l k}
      ≤ ∑ a, ∑ k, ∑' v, ∫⁻ x, (if cls v = some a then P.tapes {γ | P.Shows d (I a)ᶜ v k x γ} else 0) ∂P.play := by
        refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans (sum_le_sum fun a _ => ?_))
        refine (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun k _ => ?_)
        exact (measure_iUnion_le _).trans_eq (tsum_congr (hone a k))
    _ ≤ ∑ a, ∑ k, (b + ∑ j ∈ B, lam * ∑' v, if cls v = some a then P.errorOf j (G j) d v k else 0) := by
        refine sum_le_sum fun a _ => sum_le_sum fun k _ => ?_
        refine (class_at hP h hτ hc hw hs hK hκ hκ2 hη hG d (I a) k (fun v => cls v = some a)
          (fun S l => by rw [hsee]) (hcls a)).trans (add_le_add (hb a) ?_)
        exact sum_le_sum_of_subset (hB a)
    _ = N * J * b + ∑ j ∈ B, lam * ∑ k, ∑ a, ∑' v, if cls v = some a then P.errorOf j (G j) d v k else 0 := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, mul_assoc]
        congr 1
        rw [sum_comm]
        simp_rw [sum_comm (s := (univ : Finset (Fin N))) (t := B)]
        exact sum_comm
    _ ≤ _ := by
        refine add_le_add_right (sum_le_sum fun j _ => mul_le_mul_right (le_trans ?_ (sum_errorOf_le j (G j) d)) _) _
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine sum_le_sum fun k _ => ?_
        rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine ENNReal.tsum_le_tsum fun v => ?_
        cases cls v with
        | none => simp
        | some a => simp

end Calls
end LowerBounds.Reject.Talk
