import Ml87.Glaze.Centred.Game.Proof.Premises.Release
import Ml87.Glaze.Centred.Game.Proof.Premises.Tilt
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
-- A copy of `Glaze.Centred.Game.Proof.Premises.Top` at the constants of ML-DSA-87.
/-! # Glaze meets the premises of the core -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {n : Numbers} {U : PieceSet Γ.ρ} {d : Deal Γ.ρ} {k : KeyOnly.Key}

theorem one_le_es : 1 ≤ Numbers.es := by
  unfold Numbers.es smoothFactor
  rw [le_div_iff₀ (by norm_num)]; norm_num
/-- The rest and `κ` of a member. -/
abbrev restOf (d : Deal Γ.ρ) (A : Team Γ) (i : Party Γ.ρ) : Pair := Γ.Δ.rest d A.set i
abbrev signerAt (d : Deal Γ.ρ) (A : Team Γ) (i : Party Γ.ρ) (c : Chal) := partyAt (Γ.row A.order.row) (restOf d A i) (Γ.Δ.shape A.order.row (restOf d A i)) c
theorem signer_of (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) {i} (hi : i ∈ A.set) {c} (f : Fit c) :
    Signer k.1.2 (Γ.row A.order.row).B (signerAt d A i c) := signer (fit.sized _) g.1 (fit.dealer.check d g.2.1 _ _ A.served.1 A.served.2 i hi).2 f
/-- Draw and score of the test are the draws of one attempt. -/
theorem draw_score (Z : ℝ) (A : Team Γ) (i : Party Γ.ρ) (w : Twist Γ.R) (c : Chal) {β : Type}
    (f : (Γ.test U Z).Latent × Pair → ℤ × Bool → β) :
    ((Γ.test U Z).draw d k A i w >>= fun x => (Γ.test U Z).score d k A i x.1 c >>= fun s => pure (f x s)) =
    (do let x := restOf d A i; let p ← listed (Γ.Δ.shape A.order.row x); let r ← committed (Γ.row A.order.row) k.1.2 x p w
        let s ← scored (Γ.row A.order.row) x p.1.κ r.1.2 c
        pure (f ((p.1, w, r.1), r.2) (s, decide ¬ p.1.Proves (Γ.row A.order.row) w c r.1.1 s))) := by
  simp only [bind_assoc, pure_bind]
  refine congrArg _ (funext fun p => congrArg _ (funext fun r => ?_))
  exact PMF.bind_map ..
theorem pair_apply (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) {i} (hi : i ∈ A.set) {c} (f : Fit c) (w : Twist Γ.R) (y : Coef) (s : ℤ) :
    ((Γ.test U n.Z).draw d k A i w >>= fun x => (Γ.test U n.Z).score d k A i x.1 c >>= fun s => pure (x.2, s.1)) (parts y, s) =
      massOf k.1.2 (signerAt d A i c) (spherical shells) y s := by
  rw [draw_score, ← drawn_pair (signer_of fit g A hi f).honest w]
  simp only [drawn, ← PMF.monad_map_eq_map, map_bind, map_pure]
theorem joint_mass (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) (tw) (c : (Γ.test U n.Z).crew A → Chal) (f : ∀ i, Fit (c i))
    (y : (Γ.test U n.Z).crew A → Coef) (v : ℤ) (b : Bool) :
    (Γ.test U n.Z).joint d k A tw c (fun i => parts (y i), v, b) =
      ∑' e, (Γ.row A.order.row).coin (e, b) * sumMass (fun i : (Γ.test U n.Z).crew A => massOf k.1.2 (signerAt d A i (c i)) (spherical shells) (y i)) (v - e) := by
  refine (joint_apply ..).trans (tsum_congr fun e => ?_)
  congr 2; funext i s
  exact pair_apply fit g A (mem_sdiff.1 i.2).1 (f i) (tw i) (y i) s

theorem tsum_pairs {ι : Type} (f : (ι → Pair) → ℝ≥0∞) : ∑' y, f y = ∑' y : ι → Coef, f fun i => parts (y i) :=
  ((Equiv.piCongrRight fun _ : ι => partsEquiv ℤ).tsum_eq f).symm
theorem tsum_pair (f : Pair → ℝ≥0∞) : ∑' y, f y = ∑' y : Coef, f (parts y) := ((partsEquiv ℤ).tsum_eq f).symm
theorem coset_le (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) {i} (hi : i ∈ A.set) {c} (f : Fit c) (t) (s : ℤ) :
    (∑' y, if image k.1.2 (parts y) = t then massOf k.1.2 (signerAt d A i c) (spherical shells) y s else 0) ≤
      (.ofReal Numbers.es * inside t) * freeMass (Γ.row A.order.row).B shells s := by
  haveI := shells_prob
  rw [mul_assoc, ← (signer_of fit g A hi f).len]; exact (massOf_coset (signer_of fit g A hi f).honest shells t s).1
theorem flat (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) {i} (hi : i ∈ A.set) (w : Twist Γ.R) :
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
theorem tsum_onImages' {ι : Type} [Fintype ι] {A : Mat} (w : ι → Common.Vec 8 Fq) (f : ι → Coef → ℤ → ℝ≥0∞) {g : ι → ℤ → ℝ≥0∞}
    {c : ι → ℝ≥0∞} (h : ∀ i n, (∑' y, if image A (parts y) = w i then f i y n else 0) ≤ c i * g i n) (v : ℤ) :
    ∑' y, onImages A w (fun y => sumMass (fun i => f i (y i)) v) y ≤ (∏ i, c i) * sumMass g v := by
  refine le_trans (le_of_eq ?_) (sumMass_le h v)
  rw [← tsum_sumMass (fun i y n => if image A (parts y) = w i then f i y n else 0)]
  refine tsum_congr fun y => ?_
  unfold onImages; split_ifs with a
  · simp only [a, if_true]
  · obtain ⟨i, hi⟩ := not_forall.1 a
    symm; simp only [sumMass, ENNReal.tsum_eq_zero, ite_eq_right_iff]
    exact fun n _ => prod_eq_zero (mem_univ i) (if_neg hi)
theorem shown (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) (tw) (c : (Γ.test U n.Z).crew A → Chal) (f : ∀ i, Fit (c i)) (w) (v) :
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
    (spherical shells) y) (fun i s => coset_le fit g A (mem_sdiff.1 i.2).1 (f i) _ s) _).trans_eq ?_) _
  rw [prod_mul_distrib, prod_const, card_univ]
theorem release (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) (tw) (c : Chal) (f : Fit c) :
    ∃ Ξ : ((Γ.test U n.Z).crew A → Pair) → ℤ → ℝ≥0∞,
    (∀ w v, mean ((Γ.test U n.Z).onCosets d k A c w) (Ξ · v ^ n.α) ≤ .ofReal (exp (n.α * n.price Γ.ρ.m))) ∧
    ∀ y v, let w i := image k.1.2 (y i)
      (Γ.test U n.Z).joint d k A tw (fun _ => c) (y, v, true) ≤ .ofReal Numbers.es ^ #((Γ.test U n.Z).crew A) *
        (∏ i, inside (w i)) * (Γ.test U n.Z).top A v * (Γ.test U n.Z).onCosets d k A c w y * Ξ y v := by
  have r := rowFacts (fit.sized A.order.row)
  obtain ⟨c1, c2, -⟩ := crew_card (U := U) fit.sized A
  haveI : Nonempty ((Γ.test U n.Z).crew A) := (card_pos.1 c1).to_subtype
  have s (i : (Γ.test U n.Z).crew A) := signer_of fit g A (mem_sdiff.1 i.2).1 f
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
theorem mean_indep_at {ι β : Type} [Fintype ι] (p : PMF β) (i : ι) (φ : β → ℝ≥0∞) :
    mean (indep fun _ : ι => p) (fun ω => φ (ω i)) = mean p φ := by
  rw [indep, mean_map, mean_each_update _ (Fintype.equivFin ι i)]
  simp only [Function.comp_apply, Function.update_self, mean_const]
theorem failing (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) : ∃ φ : Twist Γ.R → Chal → ℝ≥0∞, ∀ c, Fit c →
    (∀ w x, (Γ.test U n.Z).failing d k A ((Γ.test U n.Z).watched A) w c x ≤ .ofReal Numbers.es * inside x * φ w c) ∧
    mean (tossed Γ.ρ Γ.R) (fun ω => φ ((Γ.test U n.Z).twist A ω) c) ≤ .ofReal n.fail := by
  have hi := (mem_sdiff.1 (lead_mem (U := U) fit.sized A)).1
  have p := fit.dealer.check d g.2.1 _ _ A.served.1 A.served.2 _ hi
  refine ⟨failGiven (Γ.row A.order.row) (Γ.Δ.shape A.order.row (restOf d A (lead U A.set A.named))), fun c f => ⟨fun w x => ?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (drawn_fail (signer_of fit g A hi f).honest w x)
    rw [Test.failing, draw_score n.Z A _ w c fun d s => (image k.1.2 d.2, s.2), ← mean_ind_eq]
    simp only [drawn, mean_bind', mean_pure']
    refine mean_congr _ fun p _ => mean_congr _ fun r _ => mean_congr _ fun s _ => ind_congr ?_
    simp only [Prod.mk.injEq, decide_eq_true_eq]
  · refine ((mean_indep_at _ _ fun w => failGiven (Γ.row A.order.row) _ w c).trans (failure_eq ..).symm).trans_le ?_
    exact (fit.chances _).fail _ c p.1 f (room (fit.sized _) p.2 f)

theorem price_nonneg (h : 2 ≤ n.α) (m : ℕ) : 0 ≤ n.price m := by
  unfold Numbers.price releasePrice; positivity
theorem premises : Premises := by
  intro Γ n U heavy fit cover
  have r (t) := rowFacts (fit.sized t)
  refine ⟨⟨⟨one_le_es, (fit.chances 0).ranges.1, by have := fit.order.1; show 1 < n.α; linarith,
      one_le_exp (mul_nonneg (by have := fit.order.1; linarith) (price_nonneg fit.order.1 _)), (fit.chances 0).ranges.2.1,
      by show (0 : ℝ) ≤ 2⁻¹ ^ 110; positivity, by show (2⁻¹ : ℝ) ^ 110 ≤ _; norm_num,
      fun A => by have := (r A.order.row).dev.1; show 2 ≤ (Γ.row A.order.row).dev.1; linarith, fun A => by have := (r A.order.row).dev.2; show 2 ≤ (Γ.row A.order.row).dev.2; linarith,
      fun A => (r A.order.row).zero.1⟩,
    fun A => ⟨card_pos.1 (crew_card fit.sized A).1, (crew_card fit.sized A).2.1⟩,
    fun d k g A => g.2.2 ▸ sums fit.sized n.Z d A, fun d k g A => even (fit.sized A.order.row) g.1,
    fun d k g A i hi w => flat (U := U) fit g A (mem_sdiff.1 hi).1 w, fun d k g A tw c f => shown (U := U) fit g A tw c f,
    fun d k g A tw c f => release (U := U) fit g A tw c f, fun A e c f => ?_, fun A e c f ω v => ?_⟩, fun d k g A => failing fit g A⟩
  · obtain ⟨-, b, s⟩ := crew_card (U := U) fit.sized A
    exact (fit.chances _).tail _ _ e c (crew_fewest fit.sized A) b s f
  · obtain ⟨-, b, s⟩ := crew_card (U := U) fit.sized A
    exact tilt (ρ := Γ.row A.order.row) _ e c (fit.chances 0).ranges.1 _ _ (cover A.order.row _ _ e c (crew_fewest fit.sized A) b s f) ω v

end Glaze.Game.Prem
