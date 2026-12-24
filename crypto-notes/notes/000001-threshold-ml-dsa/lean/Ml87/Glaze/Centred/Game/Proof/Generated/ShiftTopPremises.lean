import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftPlan
import Ml87.Glaze.Centred.Game.Proof.Premises.Top
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftTopPremises` at the constants of ML-DSA-87.
/-! # The premises of the core, from the rests of hidden parties alone -/
noncomputable section
namespace Glaze.Game.Generated.Join
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Prem
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {n : Numbers} {U : PieceSet Γ.ρ} {d : Deal Γ.ρ} {k : KeyOnly.Key}

/-- The matrix smooths, the rests of hidden members pass the check of the proof, and the key is that of the deal. -/
def Fine (U : PieceSet Γ.ρ) (d : Deal Γ.ρ) (k : KeyOnly.Key) : Prop :=
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2 ∧ (∀ A : Team Γ, ∀ i ∈ A.set \ U.1, let x := Γ.Δ.rest d A.set i
    Short (Γ.Δ.shape A.order.row x) ∧ ((Γ.row A.order.row).checked x (Γ.Δ.shape A.order.row x)).Passes 60 54.9 0.0159925) ∧ k.2 = d.secret
theorem signer_of (fit : Fitting Γ n) (g : Fine U d k) (A : Team Γ) {i} (hi : i ∈ A.set \ U.1) {c} (f : Fit c) :
    Signer k.1.2 (Γ.row A.order.row).B (signerAt d A i c) := signer (fit.sized _) g.1 (g.2.1 A i hi).2 f
theorem pair_apply (fit : Fitting Γ n) (g : Fine U d k) (A : Team Γ) {i} (hi : i ∈ A.set \ U.1) {c} (f : Fit c) (w : Twist Γ.R) (y : Coef) (s : ℤ) :
    ((Γ.test U n.Z).draw d k A i w >>= fun x => (Γ.test U n.Z).score d k A i x.1 c >>= fun s => pure (x.2, s.1)) (parts y, s) =
      massOf k.1.2 (signerAt d A i c) (spherical shells) y s := by
  rw [draw_score, ← drawn_pair (signer_of fit g A hi f).honest w]
  simp only [Prem.drawn, ← PMF.monad_map_eq_map, map_bind, map_pure]
theorem joint_mass (fit : Fitting Γ n) (g : Fine U d k) (A : Team Γ) (tw) (c : (Γ.test U n.Z).crew A → Chal) (f : ∀ i, Fit (c i))
    (y : (Γ.test U n.Z).crew A → Coef) (v : ℤ) (b : Bool) :
    (Γ.test U n.Z).joint d k A tw c (fun i => parts (y i), v, b) =
      ∑' e, (Γ.row A.order.row).coin (e, b) * sumMass (fun i : (Γ.test U n.Z).crew A => massOf k.1.2 (signerAt d A i (c i)) (spherical shells) (y i)) (v - e) := by
  refine (joint_apply ..).trans (tsum_congr fun e => ?_)
  congr 2; funext i s
  exact pair_apply fit g A i.2 (f i) (tw i) (y i) s
theorem coset_le (fit : Fitting Γ n) (g : Fine U d k) (A : Team Γ) {i} (hi : i ∈ A.set \ U.1) {c} (f : Fit c) (t) (s : ℤ) :
    (∑' y, if image k.1.2 (parts y) = t then massOf k.1.2 (signerAt d A i c) (spherical shells) y s else 0) ≤
      (.ofReal Numbers.es * inside t) * freeMass (Γ.row A.order.row).B shells s := by
  haveI := shells_prob
  rw [mul_assoc, ← (signer_of fit g A hi f).len]; exact (massOf_coset (signer_of fit g A hi f).honest shells t s).1
theorem flat (fit : Fitting Γ n) (g : Fine U d k) (A : Team Γ) {i} (hi : i ∈ A.set \ U.1) (w : Twist Γ.R) :
    RatioLe (.ofReal Numbers.es) (((Γ.test U n.Z).draw d k A i w).map (image k.1.2 ·.2)) inside := by
  intro t
  obtain ⟨c, f⟩ := exists_fit
  haveI := shells_prob
  have e : ((Γ.test U n.Z).draw d k A i w).map (image k.1.2 ·.2) = PMF.map (image k.1.2 ·.1)
      ((Γ.test U n.Z).draw d k A i w >>= fun x => (Γ.test U n.Z).score d k A i x.1 c >>= fun s => pure (x.2, s.1)) := by
    generalize (Γ.test U n.Z).draw d k A i w = p
    exact ext_mean fun φ => by simp only [mean_map, mean_bind', mean_pure', mean_const]
  rw [e, PMF.map_apply, ENNReal.tsum_prod', ENNReal.tsum_comm, ← mul_one (_ * inside t),
    ← ((freeScore (Γ.row A.order.row) shells).map (·.1)).tsum_coe, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [freeScore_fst, tsum_pair]
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) (coset_le fit g A hi f t s)
  rw [← pair_apply fit g A hi f w y s]
  by_cases e : image k.1.2 (parts y) = t
  · rw [if_pos e, if_pos e.symm]
  · rw [if_neg e, if_neg (Ne.symm e)]
theorem shown (fit : Fitting Γ n) (g : Fine U d k) (A : Team Γ) (tw) (c : (Γ.test U n.Z).crew A → Chal) (f : ∀ i, Fit (c i)) (w) (v) :
    ((Γ.test U n.Z).joint d k A tw c).map (fun x => (fun i => image k.1.2 (x.1 i), x.2)) (w, v) ≤
      .ofReal Numbers.es ^ #((Γ.test U n.Z).crew A) * (∏ i, inside (w i)) * (Γ.test U n.Z).total A v := by
  rw [PMF.map_apply, ENNReal.tsum_prod', tsum_pairs]
  have e (y : (Γ.test U n.Z).crew A → Coef) : (∑' b : ℤ × Bool, if (w, v) = (fun i => image k.1.2 (parts (y i)), b) then
      (Γ.test U n.Z).joint d k A tw c (fun i => parts (y i), b) else 0) = ∑' e, (Γ.row A.order.row).coin (e, v.2) * onImages k.1.2 w (fun y =>
        sumMass (fun i : (Γ.test U n.Z).crew A => massOf k.1.2 (signerAt d A i (c i)) (spherical shells) (y i)) (v.1 - e)) y := by
    rw [tsum_eq_single v fun b hb => if_neg fun e => hb (Prod.ext_iff.1 e).2.symm]
    unfold onImages
    by_cases a : ∀ i, image k.1.2 (parts (y i)) = w i
    · rw [if_pos (by rw [funext a])]; simp only [if_pos a]; exact joint_mass fit g A tw c f y v.1 v.2
    · rw [if_neg fun e => a fun i => (congrFun (Prod.ext_iff.1 e).1 i).symm]; simp only [if_neg a, mul_zero, tsum_zero]
  refine le_of_eq_of_le (tsum_congr fun y => ?_) (le_of_eq_of_le (tsum_congr e) ?_)
  · exact tsum_congr fun b => by congr
  rw [ENNReal.tsum_comm, ← Fintype.card_coe ((Γ.test U n.Z).crew A)]
  show _ ≤ _ * total (Γ.row A.order.row) #(A.set \ U.1) (v.1, v.2)
  rw [← Fintype.card_coe (A.set \ U.1), total_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun e => ?_
  rw [ENNReal.tsum_mul_left, mul_left_comm]
  refine mul_le_mul_right ((tsum_onImages' w (fun (i : (Γ.test U n.Z).crew A) y => massOf k.1.2 (signerAt d A i (c i))
    (spherical shells) y) (fun i s => coset_le fit g A i.2 (f i) _ s) _).trans_eq ?_) _
  rw [prod_mul_distrib, prod_const, card_univ]
theorem release (fit : Fitting Γ n) (g : Fine U d k) (A : Team Γ) (tw) (c : Chal) (f : Fit c) :
    ∃ Ξ : ((Γ.test U n.Z).crew A → Pair) → ℤ → ℝ≥0∞,
    (∀ w v, mean ((Γ.test U n.Z).onCosets d k A c w) (Ξ · v ^ n.α) ≤ .ofReal (exp (n.α * n.price Γ.ρ.m))) ∧
    ∀ y v, let w i := image k.1.2 (y i)
      (Γ.test U n.Z).joint d k A tw (fun _ => c) (y, v, true) ≤ .ofReal Numbers.es ^ #((Γ.test U n.Z).crew A) *
        (∏ i, inside (w i)) * (Γ.test U n.Z).top A v * (Γ.test U n.Z).onCosets d k A c w y * Ξ y v := by
  have r := rowFacts (fit.sized A.order.row)
  obtain ⟨c1, c2, -⟩ := crew_card (U := U) fit.sized A
  haveI : Nonempty ((Γ.test U n.Z).crew A) := (card_pos.1 c1).to_subtype
  have s (i : (Γ.test U n.Z).crew A) := signer_of fit g A i.2 f
  obtain ⟨Ξ, h1, h2⟩ := release_mass s r.B (m := Γ.ρ.m) ((Fintype.card_coe _).trans_le c2) (r.m.trans (by norm_num))
    ⟨fit.order.1, fit.order.2.1⟩
  have q (w) (y : (Γ.test U n.Z).crew A → Coef) : (Γ.test U n.Z).onCosets d k A c w (fun i => parts (y i)) =
      ∏ i : (Γ.test U n.Z).crew A, onCoset (images k.1.2) (signerAt d A i c) (w i) (y i) :=
    (indep_apply ..).trans (prod_congr rfl fun i _ => coset_apply (fit.sized _) (w i) (y i))
  refine ⟨fun y v => Ξ (fun i => (partsEquiv ℤ).symm (y i)) v, fun w v => le_trans (le_of_eq ?_) (h1 w v), fun y v => ?_⟩
  · unfold mean
    rw [tsum_pairs]
    refine tsum_congr fun y => ?_
    rw [q, indep_apply]
    exact congrArg (fun z => _ * Ξ z v ^ n.α) (funext fun i => (partsEquiv ℤ).symm_apply_apply (y i))
  · obtain ⟨y, rfl⟩ := (Equiv.piCongrRight fun _ : (Γ.test U n.Z).crew A => partsEquiv ℤ).surjective y
    have e : (fun i => (partsEquiv ℤ).symm (parts (y i))) = y := funext fun i => (partsEquiv ℤ).symm_apply_apply (y i)
    show (Γ.test U n.Z).joint d k A tw (fun _ => c) (fun i => parts (y i), v, true) ≤ _ * (∏ i, inside (image k.1.2 (parts (y i)))) *
      terms Set.univ (uncut (Γ.row A.order.row) #(A.set \ U.1)) v * (Γ.test U n.Z).onCosets d k A c _ (fun i => parts (y i)) *
      Ξ (fun i => (partsEquiv ℤ).symm (parts (y i))) v
    rw [joint_mass fit g A tw _ (fun _ => f), coin_terms, q, e, ← Fintype.card_coe ((Γ.test U n.Z).crew A), uncut_eq]
    exact (terms_subset (Set.subset_univ _) _ v).trans (h2 y v)
theorem failing (fit : Fitting Γ n) (g : Fine U d k) (A : Team Γ) : ∃ φ : Twist Γ.R → Chal → ℝ≥0∞, ∀ c, Fit c →
    (∀ w x, (Γ.test U n.Z).failing d k A ((Γ.test U n.Z).watched A) w c x ≤ .ofReal Numbers.es * inside x * φ w c) ∧
    mean (tossed Γ.ρ Γ.R) (fun ω => φ ((Γ.test U n.Z).twist A ω) c) ≤ .ofReal n.fail := by
  have hi := lead_mem (U := U) fit.sized A
  have p := g.2.1 A _ hi
  refine ⟨failGiven (Γ.row A.order.row) (Γ.Δ.shape A.order.row (restOf d A (lead U A.set A.named))), fun c f => ⟨fun w x => ?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (drawn_fail (signer_of fit g A hi f).honest w x)
    rw [Test.failing, draw_score n.Z A _ w c fun d s => (image k.1.2 d.2, s.2), ← mean_ind_eq]
    simp only [Prem.drawn, mean_bind', mean_pure']
    refine mean_congr _ fun p _ => mean_congr _ fun r _ => mean_congr _ fun s _ => ind_congr ?_
    simp only [Prod.mk.injEq, decide_eq_true_eq]
  · refine ((mean_indep_at _ _ fun w => failGiven (Γ.row A.order.row) _ w c).trans (failure_eq ..).symm).trans_le ?_
    exact (fit.chances _).fail _ c p.1 f (room (fit.sized _) p.2 f)
theorem premises {heavy} (fit : Fitting Γ n) (cover : ∀ t, Covers (ρ := Γ.row t) n.Z (heavy t)) :
    Test.Meets { Γ.test U n.Z with tilted := Γ.tiltedBy U n.Z heavy } (Fine U) (n.figures Γ.ρ.m) ∧
    (∀ d k, Fine U d k → ∀ A, ∃ φ : Twist Γ.R → Chal → ℝ≥0∞, ∀ c, Fit c →
      (∀ w x, (Γ.test U n.Z).failing d k A ((Γ.test U n.Z).watched A) w c x ≤ .ofReal Numbers.es * inside x * φ w c) ∧
      mean (tossed Γ.ρ Γ.R) (fun ω => φ ((Γ.test U n.Z).twist A ω) c) ≤ .ofReal n.fail) := by
  have r (t) := rowFacts (fit.sized t)
  refine ⟨⟨⟨one_le_es, (fit.chances 0).ranges.1, by have := fit.order.1; show 1 < n.α; linarith,
      one_le_exp (mul_nonneg (by have := fit.order.1; linarith) (price_nonneg fit.order.1 _)), (fit.chances 0).ranges.2.1,
      by show (0 : ℝ) ≤ 2⁻¹ ^ 110; positivity, by show (2⁻¹ : ℝ) ^ 110 ≤ _; norm_num,
      fun A => by have := (r A.order.row).dev.1; show 2 ≤ (Γ.row A.order.row).dev.1; linarith, fun A => by have := (r A.order.row).dev.2; show 2 ≤ (Γ.row A.order.row).dev.2; linarith,
      fun A => (r A.order.row).zero.1⟩,
    fun A => ⟨card_pos.1 (crew_card fit.sized A).1, (crew_card fit.sized A).2.1⟩,
    fun d k g A => g.2.2 ▸ sums fit.sized n.Z d A, fun d k g A => even (fit.sized A.order.row) g.1,
    fun d k g A i hi w => flat fit g A hi w, fun d k g A tw c f => shown fit g A tw c f,
    fun d k g A tw c f => release fit g A tw c f, fun A e c f => ?_, fun A e c f ω v => ?_⟩, fun d k g A => failing fit g A⟩
  · obtain ⟨-, b, s⟩ := crew_card (U := U) fit.sized A
    exact (fit.chances _).tail _ _ e c (crew_fewest fit.sized A) b s f
  · obtain ⟨-, b, s⟩ := crew_card (U := U) fit.sized A
    exact tilt (ρ := Γ.row A.order.row) _ e c (fit.chances 0).ranges.1 _ _ (cover A.order.row _ _ e c (crew_fewest fit.sized A) b s f) ω v

end Glaze.Game.Generated.Join
