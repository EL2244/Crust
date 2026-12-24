import Ml87.Glaze.Centred.Game.Proof.Premises.Top
import Ml87.Glaze.Groups.Proof.Premises.Crew
import Ml87.Glaze.Groups.Proof.Premises.Near
import Ml87.Glaze.Groups.Proof.Ripple.Masses
-- A copy of `Ml87.Glaze.Joined.Proof.Premises.Main` for keys on small groups.
/-! # The joined form meets the premises of the core -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open MeasureTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal
namespace Prem
variable {Γ : Setting} {n : Numbers} {U : PieceSet Γ.ρ} {d : Deal Γ.ρ} {k : KeyOnly.Key}

/-- The rest and `κ` of a member. -/
abbrev restOf (d : Deal Γ.ρ) (A : Team Γ) (i : Party Γ.ρ) : Pair := Γ.Δ.rest d A.set i
abbrev shapeOf (d : Deal Γ.ρ) (A : Team Γ) (i : Party Γ.ρ) := Γ.Δ.shape A.order.row (restOf d A i)
abbrev signerAt (d : Deal Γ.ρ) (A : Team Γ) (i : Party Γ.ρ) (c : Chal) := Rip.partyAt A.order.line (restOf d A i) (shapeOf d A i) c
theorem passes (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) {i} (hi : i ∈ A.set) : A.order.line.Passes (restOf d A i) (shapeOf d A i) :=
  fit.dealer.check d g.2.1 _ _ A.served.1 A.served.2 i hi
theorem signer_of (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) {i} (hi : i ∈ A.set) {c} (f : Fit c) :
    Rip.Signer A.order.line k.1.2 (signerAt d A i c) := Rip.signer (fit.lines.2 _) g.1 (passes fit g A hi) f
/-- Draw and score of the test are the draws of one attempt. -/
theorem draw_score (Z : ℝ) (A : Team Γ) (i : Party Γ.ρ) (w : Twist Γ.R) (c : Chal) {β : Type}
    (f : Pair → ℤ × Bool → β) :
    ((Γ.test U Z).draw d k A i w >>= fun x => (Γ.test U Z).score d k A i x.1 c >>= fun s => pure (f x.2 s)) =
    (Rip.drawn A.order.line k.1.2 (restOf d A i) (shapeOf d A i) w c).map fun y => f y.2.2.1 (y.2.2.2, decide ¬ y.1.Proves A.order.line w c y.2.1 y.2.2.2) := by
  simp only [Rip.drawn, ← PMF.monad_map_eq_map, map_bind, map_pure, bind_assoc, pure_bind, bind_map_left]
theorem pair_eq (Z : ℝ) (A : Team Γ) (i : Party Γ.ρ) (w : Twist Γ.R) (c : Chal) :
    ((Γ.test U Z).draw d k A i w >>= fun x => (Γ.test U Z).score d k A i x.1 c >>= fun s => pure (x.2, s.1)) =
      attempt A.order.line k.1.2 (restOf d A i) (shapeOf d A i) w c := by
  rw [draw_score Z A i w c fun y s => (y, s.1), Rip.attempt_eq]
theorem joint_mass (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) (tw) (c : (Γ.test U n.Z).crew A → Chal) (f : ∀ i, Fit (c i))
    (y : (Γ.test U n.Z).crew A → Coef) (v : ℤ) (b : Bool) :
    (Γ.test U n.Z).joint d k A tw c (fun i => parts (y i), v, b) = ∑' e, A.order.line.coin (e, b) *
      sumMass (fun i : (Γ.test U n.Z).crew A => Rip.massOf A.order.line.t k.1.2 (signerAt d A i (c i)) (spherical shells) (y i)) (v - e) := by
  refine (joint_apply ..).trans (tsum_congr fun e => ?_)
  congr 2; funext i s
  exact (congrArg (fun p : PMF _ => p _) (pair_eq ..)).trans (Rip.attempt_apply (signer_of fit g A (mem_sdiff.1 i.2).1 (f i)) ..)
theorem coset_le (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) {i} (hi : i ∈ A.set) {c} (f : Fit c) (t) (s : ℤ) :
    (∑' y, if image k.1.2 (parts y) = t then Rip.massOf A.order.line.t k.1.2 (signerAt d A i c) (spherical shells) y s else 0) ≤
      (.ofReal es * inside t) * Rip.freeMass A.order.line shells s := by
  haveI := shells_prob
  rw [mul_assoc]; exact (Rip.massOf_coset (fit.lines.2 _) (signer_of fit g A hi f) shells t s).1
theorem flat (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) {i} (hi : i ∈ A.set) (w : Twist Γ.R) :
    RatioLe (.ofReal es) (((Γ.test U n.Z).draw d k A i w).map (image k.1.2 ·.2)) inside := by
  intro t
  obtain ⟨c, f⟩ := exists_fit
  haveI := shells_prob
  have e : ((Γ.test U n.Z).draw d k A i w).map (image k.1.2 ·.2) = PMF.map (image k.1.2 ·.1)
      ((Γ.test U n.Z).draw d k A i w >>= fun x => (Γ.test U n.Z).score d k A i x.1 c >>= fun s => pure (x.2, s.1)) := by
    generalize (Γ.test U n.Z).draw d k A i w = p
    exact ext_mean fun φ => by simp only [mean_map, mean_bind', mean_pure', mean_const]
  rw [e, pair_eq, PMF.map_apply, ENNReal.tsum_prod', ENNReal.tsum_comm, ← mul_one (_ * inside t),
    ← ((freeScore A.order.line shells).map (·.1)).tsum_coe, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [Rip.freeScore_fst, tsum_pair]
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) (coset_le fit g A hi f t s)
  rw [← Rip.attempt_apply (signer_of fit g A hi f) w y s]
  by_cases e : image k.1.2 (parts y) = t
  · rw [if_pos e, if_pos e.symm]
  · rw [if_neg e, if_neg (Ne.symm e)]
theorem shown (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) (tw) (c : (Γ.test U n.Z).crew A → Chal) (f : ∀ i, Fit (c i)) (w) (v) :
    ((Γ.test U n.Z).joint d k A tw c).map (fun x => (fun i => image k.1.2 (x.1 i), x.2)) (w, v) ≤
      .ofReal es ^ #((Γ.test U n.Z).crew A) * (∏ i, inside (w i)) * (Γ.test U n.Z).total A v := by
  rw [PMF.map_apply, ENNReal.tsum_prod', tsum_pairs]
  have e (y : (Γ.test U n.Z).crew A → Coef) : (∑' b : ℤ × Bool, if (w, v) = (fun i => image k.1.2 (parts (y i)), b) then
      (Γ.test U n.Z).joint d k A tw c (fun i => parts (y i), b) else 0) = ∑' e, A.order.line.coin (e, v.2) * onImages k.1.2 w (fun y =>
        sumMass (fun i : (Γ.test U n.Z).crew A => Rip.massOf A.order.line.t k.1.2 (signerAt d A i (c i)) (spherical shells) (y i)) (v.1 - e)) y := by
    rw [tsum_eq_single v fun b hb => if_neg fun e => hb (Prod.ext_iff.1 e).2.symm]
    unfold onImages
    by_cases a : ∀ i, image k.1.2 (parts (y i)) = w i
    · rw [if_pos (by rw [funext a])]; simp only [if_pos a]; exact joint_mass fit g A tw c f y v.1 v.2
    · rw [if_neg fun e => a fun i => (congrFun (Prod.ext_iff.1 e).1 i).symm]; simp only [if_neg a, mul_zero, tsum_zero]
  refine le_of_eq_of_le (tsum_congr fun y => ?_) (le_of_eq_of_le (tsum_congr e) ?_)
  · exact tsum_congr fun b => by congr
  rw [ENNReal.tsum_comm, ← Fintype.card_coe ((Γ.test U n.Z).crew A)]
  show _ ≤ _ * total A.order.line #(A.set \ U.1) (v.1, v.2)
  rw [← Fintype.card_coe (A.set \ U.1), Rip.total_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun e => ?_
  rw [ENNReal.tsum_mul_left, mul_left_comm]
  refine mul_le_mul_right ((tsum_onImages' w (fun (i : (Γ.test U n.Z).crew A) y => Rip.massOf A.order.line.t k.1.2 (signerAt d A i (c i))
    (spherical shells) y) (fun i s => coset_le fit g A (mem_sdiff.1 i.2).1 (f i) _ s) _).trans_eq ?_) _
  rw [prod_mul_distrib, prod_const, card_univ]
theorem release (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) (tw) (c : Chal) (f : Fit c) :
    ∃ (Ξ : ((Γ.test U n.Z).crew A → Pair) → ℤ → ℝ≥0∞) (B : ((Γ.test U n.Z).crew A → Pair) → Prop),
    (∀ w v, mean ((Γ.test U n.Z).onCosets d k A c w) (Ξ · v ^ n.α) ≤ .ofReal (exp (n.α * price n.α Γ.ρ.m))) ∧
    (∀ y v, ¬ B y → let w i := image k.1.2 (y i)
      (Γ.test U n.Z).joint d k A tw (fun _ => c) (y, v, true) ≤ .ofReal es ^ #((Γ.test U n.Z).crew A) *
        (∏ i, inside (w i)) * (Γ.test U n.Z).top A v * (Γ.test U n.Z).onCosets d k A c w y * Ξ y v) ∧
    ∀ w : (Γ.test U n.Z).crew A → Common.Vec 8 Fq, mean ((Γ.test U n.Z).joint d k A tw fun _ => c) (fun x => ind (B x.1 ∧ ∀ i, image k.1.2 (x.1 i) = w i)) ≤
      .ofReal es ^ #((Γ.test U n.Z).crew A) * (∏ i, inside (w i)) * .ofReal n.rare := by
  have s := crew (U := U) fit.lines A
  have e : (Γ.test U n.Z).joint d k A tw (fun _ => c) = jointly A.order.line k.1.2 (fun i : (Γ.test U n.Z).crew A => restOf d A i) (fun i => shapeOf d A i) tw c :=
    congrArg (fun p => indep p >>= _) (funext fun i => pair_eq ..)
  have := (fit.chances A.order.row).2 Γ.R ((Γ.test U n.Z).crew A) k.1.2 (fun i => restOf d A i) (fun i => shapeOf d A i) tw c n.α g.1
    (fun i => passes fit g A (mem_sdiff.1 i.2).1) (s.1.trans_eq (Fintype.card_coe _).symm) ((Fintype.card_coe _).trans_le s.2.1) f fit.order.1 fit.order.2.1
  rw [Fintype.card_coe] at this
  rw [e]
  exact this
theorem failing (fit : Γ.Fits n) (g : Good Γ d k) (A : Team Γ) : ∃ φ : Twist Γ.R → Chal → ℝ≥0∞, ∀ c, Fit c →
    (∀ w x, (Γ.test U n.Z).failing d k A ((Γ.test U n.Z).watched A) w c x ≤ .ofReal es * inside x * φ w c) ∧
    ∀ a < A.order.K, mean (spun (Party Γ.ρ) Γ.R A.order.K) (fun ω => φ ((Γ.test U n.Z).twist A ω a) c) ≤ .ofReal n.fail := by
  have hi := (mem_sdiff.1 (lead_in (U := U) fit.lines A.served.1 A.named)).1
  have p := passes fit g A hi
  refine ⟨Rip.failGiven A.order.line (shapeOf d A (lead U A.set A.named)), fun c f => ⟨fun w x => ?_, fun a ha => ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (Rip.drawn_fail (signer_of fit g A hi f) w x)
    rw [Test.failing, draw_score n.Z A _ w c fun y s => (image k.1.2 y, s.2), ← mean_ind_eq, mean_map]
    refine mean_congr _ fun p _ => ind_congr ?_
    simp only [Prod.mk.injEq, decide_eq_true_eq]
  · refine ((spun_at ha fun t => Rip.failGiven A.order.line _ (t (lead U A.set A.named)) c).trans
      ((mean_indep_at _ _ fun w => Rip.failGiven A.order.line _ w c).trans (Rip.failure_eq ..).symm)).trans_le ?_
    exact (fit.chances _).1.fail _ c p.1 f (Rip.room (fit.lines.2 _) p f)
end Prem
open Prem

theorem premises : Premises := by
  intro Γ n U heavy fit cover
  have r (t) := Rip.lineFacts (fit.lines.2 t)
  have a := fit.order.1
  have K (A : Team Γ) : 0 < A.order.K := (by norm_num : 0 < 2).trans_le (lines_sizes _ (fit.lines.2 _)).2.2.2.2.2.1
  refine ⟨⟨⟨one_le_es, (fit.chances 0).1.ranges.1, by show 1 < n.α; linarith, one_le_exp (by unfold price; positivity), (fit.chances 0).1.ranges.2.1, fit.order.2.2.1,
      by show (0 : ℝ) ≤ 2⁻¹ ^ 110; positivity, by show (2⁻¹ : ℝ) ^ 110 ≤ _; norm_num,
      fun A => le_trans (by norm_num) (r A.order.row).dev.1, fun A => le_trans (by norm_num) (r A.order.row).dev.2, fun A => (r A.order.row).zero.1⟩,
    fun A => ⟨card_pos.1 (Prem.set_card fit.lines A.served.1).1, (Prem.set_card fit.lines A.served.1).2.1⟩, K,
    fun d k g A => g.2.2 ▸ Prem.sums fit.lines n.Z d A, fun d k g A => Rip.even (fit.lines.2 A.order.row) g.1,
    fun d k g A i hi w => Prem.flat (U := U) fit g A (mem_sdiff.1 hi).1 w, fun d k g A tw c f => Prem.shown (U := U) fit g A tw c f,
    fun d k g A tw c f => Prem.release (U := U) fit g A tw c f, fun A e a c ha f => ?_, fun A e c f ω v => ?_⟩, fun d k g A => Prem.failing fit g A⟩
  · have := (fit.chances _).1.tail _ _ (e a) c (crew (U := U) fit.lines A) f
    rw [← spun_at (K := A.order.K) ha] at this
    exact this
  · refine Prem.tilt (L := A.order.line) (fun k c => heavy A.order.row (A.set ∩ U.1) (e k) c #(A.set \ U.1)) c (fit.chances 0).1.ranges.1 (K A) (A.set ∩ U.1) e
      #(A.set \ U.1) (fun a x hx y => ?_) ω v
    obtain ⟨spill, l, small⟩ := (cover A.order.row).2 _ _ (e a) x (crew fit.lines A) (f a x hx)
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.tsum_eq_zero] at small
    exact (l y).trans_eq (by rw [small, add_zero])
theorem nearby : Nearby := Prem.nearby
theorem meets : Meets := fun Γ n U fit cover => (premises Γ n U Γ.heavy fit cover).1
theorem exactCovers : ExactCovers := Prem.exactCovers

end Glaze.Game.Joined
