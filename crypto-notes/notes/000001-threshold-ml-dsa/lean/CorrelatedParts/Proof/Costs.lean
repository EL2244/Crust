import CorrelatedParts.Proof.Tests
import RoomLocal.Tables.Proof.Costs
/-! # The cost of an accept bit and of a release -/
noncomputable section
namespace CorrelatedParts.Proof
open Classical Common Common.Gauss Real MeasureTheory
open Finset hiding image
open scoped ENNReal Matrix
open AllLive (Filter shift εs V₀)
open AllLive.Proof (Ix stacked ix times times_ix stacked_ix stacked_surjective gauss_ix coset_ix map_ix eq_wP eq_coin εs_le onCoset rate_pos sharpSum shift_add cR_ix)
open MomentMatching (wP DG SR acc lawP lawQ pr cR nsq ipS NearS score γ1)
open RoomLocal (ς rounded)
open RoomLocal.Proof (measurable_round mean_rounded)
open RoomLocal.Tables.Proof (renyi_ix)
variable {r : Row}

def sides (r : Row) : Ix → ℝ := AllLive.Proof.widths r.live
def reserve (r : Row) : ℝ := AllLive.Proof.reserve r.live
/-- The real vector `v / D`. -/
def onScale (v : Pair) : Ix → ℝ := fun k => ix v k / 2 ^ 10
def rough (r : Row) (v : Pair) (z : Ix → ℤ) (ξ : ℝ) : ℝ := r.score (ix.symm z) v (round (ς * ξ) / ς)
theorem cR_over (c : Rime.Challenge) (x : Pair) : cR (times c) (onScale x) = onScale (shift c x) := by
  have : onScale x = ((2 : ℝ) ^ 10)⁻¹ • fun k => (ix x k : ℝ) := funext fun k => div_eq_inv_mul ..
  rw [this, cR, Matrix.mulVec_smul, ← cR, cR_ix]; exact funext fun k => (div_eq_inv_mul ..).symm
section
variable (h : r.Sized)
include h
theorem sides_pos (k : Ix) : 0 < sides r k := AllLive.Proof.widths_pos (r := r.live) h.1 k
theorem nonce_ne_zero (x : Pair) : r.nonce x ≠ 0 := by
  rw [show r.nonce = AllLive.Proof.nonceLaw r.live from rfl]; exact AllLive.Proof.nonce_ne_zero h.1 x
theorem nonce_ix : r.nonce.map ix = DG (sides r) 0 := AllLive.Proof.nonce_ix (r := r.live) h.1
theorem reserve_sq : reserve r ^ 2 = V₀ / r.V := AllLive.Proof.reserve_sq (r := r.live) h.1
theorem reserve_pos : 0 < reserve r := AllLive.Proof.reserve_pos (r := r.live) h.1
theorem reserve_lt : reserve r < 1 := AllLive.Proof.reserve_lt (r := r.live) h.1
theorem good_widths {A : Mat} (g : Good A) : MomentMatching.Good (stacked A) (fun k => reserve r / √2 * sides r k) εs :=
  AllLive.Proof.good_widths (r := r.live) h.1 ((good_iff A).1 g)
theorem ipS_over (y v : Pair) : ipS (sides r) (fun k => (ix y k : ℝ)) (onScale v) = r.inner y v / 2 ^ 10 := by
  rw [inner_eq h, ← show _ = (_ / (32 * r.V) : ℝ) from AllLive.Proof.ipS_ix (r := r.live) h.1 y v, ipS, ipS, sum_div]
  exact sum_congr rfl fun _ _ => by simp only [onScale, sides]; ring
theorem nsq_over (v : Pair) : nsq (sides r) (onScale v) = r.inner v v / (2 ^ 10) ^ 2 := by
  rw [inner_eq h, ← show _ = (_ / (32 * r.V) : ℝ) from AllLive.Proof.nsq_ix (r := r.live) h.1 v, nsq, nsq, sum_div]
  exact sum_congr rfl fun _ _ => by simp only [onScale, sides]; ring
theorem near_rough (v : Pair) : NearS (sides r) (onScale v) r.live.B (1 / 2 ^ 57) (rough r v) := by
  refine ⟨fun z => (measurable_from_top (f := fun pad : ℤ => r.score (ix.symm z) v (pad / ς))).comp measurable_round, fun z ξ => ?_⟩
  obtain ⟨y, rfl⟩ := ix.surjective z
  rw [score, ipS_over h, nsq_over h, rough, AddEquiv.symm_apply_apply]
  exact score_near h y v ξ
end
/-- The accept bit of the nonce `y`. -/
def flag (r : Row) (v y : Pair) : PMF Bool := rounded.bind fun pad => (unif _).map (r.accept y v pad)
theorem tested_eq (A : Mat) (c : Rime.Challenge) (x : Pair) (w : Vec 6 Fq) :
    tested r A c x w = (onCoset A r.nonce w).bind fun y => (flag r (shift c x) y).map (y, ·) := by
  simp only [tested, flag, PMF.map_bind, PMF.map_comp]; rfl

variable {g : ℕ} {a : ℝ} (F : Figures r g a) (h : r.Sized) {A : Mat} {x : Pair} {o : Out}
theorem short' (h : r.Sized) (hx : r.Check x) (hc : Filter (sampleInBall o)) :
    nsq (sides r) (onScale (shift (sampleInBall o) x)) ≤ (1 - reserve r ^ 2) * r.live.B ^ 2 := by
  rw [nsq_over h, reserve_sq h]; exact short h hx hc
include h
theorem flag_true (hx : r.Check x) (hc : Filter (sampleInBall o)) (y : Pair) :
    flag r (shift (sampleInBall o) x) y true = .ofReal (acc F.ψ (rough r (shift (sampleInBall o) x)) (ix y)) := by
  have s := short' h hx hc
  rw [nsq_over h] at s
  have e (pad : ℤ) := rule h y (shift (sampleInBall o) x) pad (s.trans (by nlinarith [sq_nonneg (reserve r), sq_nonneg r.live.B]))
  have m : Measurable fun ξ => F.ψ.ψ (rough r (shift (sampleInBall o) x) (ix y) ξ) := F.ψ.meas.comp ((near_rough h _).1 _)
  rw [flag, PMF.bind_apply]
  simp only [e, ← F.rule]
  rw [mean_rounded, acc, ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound m.aestronglyMeasurable 1 (.of_forall fun ξ => by rw [Real.norm_of_nonneg (F.ψ.mem _).1]; exact (F.ψ.mem _).2))
    (.of_forall fun ξ => (F.ψ.mem _).1)]
  rfl
theorem bit_true (hx : r.Check x) (hc : Filter (sampleInBall o)) (w : Vec 6 Fq) : (onCoset A r.nonce w).bind (flag r (shift (sampleInBall o) x)) true =
    ∑' z, MomentMatching.cond (DG (sides r) 0) (fun z => stacked A z = w) z * .ofReal (acc F.ψ (rough r (shift (sampleInBall o) x)) z) := by
  rw [← nonce_ix h, ← coset_ix (nonce_ne_zero h), tsum_map_mul, PMF.bind_apply]
  simp only [flag_true F h hx hc]
theorem after_ix (hA : Good A) (hx : r.Check x) (hc : Filter (sampleInBall o)) (w : Vec 6 Fq) : ∃ k : ℝ≥0∞, ∀ z,
    ((given (tested r A (sampleInBall o) x w) (·.2 = true)).map (·.1)).map ix z =
      k * if stacked A z = w then DG (sides r) 0 z * .ofReal (acc F.ψ (rough r (shift (sampleInBall o) x)) z) else 0 := by
  have B0 := B_pos h
  have ne := rate_pos _ _ _ _ _ _ _ F.ψ F.E _ w (stacked_surjective A) (sides_pos h) (reserve_pos h) εs_le.1 εs_le.2
    (good_widths h hA) B0 (F.rule ▸ F.rate.1) F.band (short' h hx hc) (near_rough h _)
  rw [← bit_true F h hx hc] at ne
  rw [tested_eq]
  set c := sampleInBall o
  set p := onCoset A r.nonce w
  set J := p.bind fun y => (flag r (shift c x) y).map (y, ·)
  have pair (y : Pair) (b : Bool) : J (y, b) = p y * flag r (shift c x) y b := by
    rw [PMF.bind_apply, tsum_eq_single y fun y' e => by simp [PMF.map_apply, e.symm]]
    cases b <;> simp [PMF.map_apply]
  have pos : J.toOuterMeasure {u | u.2 = true} ≠ 0 := by
    by_contra z
    refine ne ?_
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
    intro y; by_contra n
    exact (event_ne_zero_iff (E := {u : Pair × Bool | u.2 = true})).2 ⟨(y, true), rfl, by rwa [PMF.mem_support_iff, pair]⟩ z
  obtain ⟨y₀, hy₀⟩ := image_surjective A w
  refine ⟨(J.toOuterMeasure {u | u.2 = true})⁻¹ * (r.nonce.toOuterMeasure {y | image A y = w})⁻¹, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := ix.surjective z
  rw [map_ix, AddEquiv.symm_apply_apply, PMF.map_apply,
    tsum_eq_single (y, true) fun u e => by
      split_ifs with e'
      · rw [given_apply (test := fun u : Pair × Bool => u.2 = true) pos, if_neg fun t => e (Prod.ext e'.symm t), zero_mul]
      · rfl,
    if_pos rfl, given_apply (test := fun u : Pair × Bool => u.2 = true) pos, if_pos rfl, pair, flag_true F h hx hc,
    ← nonce_ix h, map_ix, AddEquiv.symm_apply_apply, stacked_ix]
  simp only [p, onCoset]
  rw [given_apply (test := fun y => image A y = w) (event_ne_zero_iff.2 ⟨y₀, hy₀, nonce_ne_zero h y₀⟩)]
  split_ifs <;> ring
omit h

theorem costs : Costs := by
  intro r g a F A o h ha hA hc c
  have B0 := B_pos h
  refine ⟨fun x w hx => ?_, fun x w s o' two hx so => ?_⟩
  · have := MomentMatching.Proof.oneFlag_holds _ _ (stacked A) (sides r) _ (reserve r) εs r.live.B _ a F.ψ F.E (rough r (shift c x)) w
      (stacked_surjective A) (sides_pos h) (reserve_pos h) (reserve_lt h) εs_le.1 εs_le.2 (good_widths h hA) B0 ha
      (F.rule ▸ F.rate.1) (F.rule ▸ F.rate.2) F.band (short' h hx hc) (near_rough h _)
    rw [← bit_true F h hx hc, ← eq_coin, show pr F.ψ.ψ = r.live.p by rw [F.rule]; rfl] at this
    rw [renyi_ix a (by linarith) (.refl _), tested_eq]
    simp only [Equiv.coe_refl, PMF.map_id, PMF.map_bind, PMF.map_comp, Function.comp_def, show ∀ p : PMF Bool, p.map (fun b => b) = p from PMF.map_id]
    exact this
  let θ (j : Fin g) := rough r (shift c (x j))
  have real : (released r A c x w s).map ix = lawP (stacked A) (sides r) F.ψ θ w (times c *ᵥ ix s) := by
    choose k hk using fun j => after_ix F h hA (hx j) hc (w j)
    set P := fun j => given (tested r A c (x j) (w j)) (·.2 = true)
    have law : (Subgaussian.pi fun j => ((P j).map (·.1)).map ix).map (fun z => ∑ j, z j + times c *ᵥ ix s) =
        lawP (stacked A) (sides r) F.ψ θ w (times c *ᵥ ix s) := by
      refine eq_wP (k := ∏ j, k j) fun Z => ?_
      rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      simp only [Subgaussian.pi_apply, P, c, hk, prod_mul_distrib, prod_ite_zero, mem_univ, forall_const, eq_comm (a := Z)]
      by_cases e : ∑ j, z j + times (sampleInBall o) *ᵥ ix s = Z <;> by_cases e' : ∀ j, stacked A (z j) = w j <;>
        simp only [e, e', θ, c, if_true, if_false, true_and, false_and, mul_zero, implies_true]
    simp only [PMF.map_comp] at law
    rw [← law, Subgaussian.pi_map P fun _ => ix ∘ Prod.fst, Subgaussian.pi_eq_each, PMF.map_comp, released, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    simp only [Function.comp, times_ix, map_add, map_sum]
  have g0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have v := V_pos h
  have w₁ : 0 < √(g * (32 * r.V) : ℝ) := by positivity
  have w₂ : 0 < √(g * r.V : ℝ) := by positivity
  have ideal : (target r A c g o' (∑ i, w i + scale c (image A s))).map ix =
      lawQ (stacked A) (sides r) (Fintype.card (Fin g)) (cR (times c) (onScale o')) (∑ j, w j + stacked A (times c *ᵥ ix s)) := by
    set T := Ladder.gaussAt √(g * (32 * r.V)) √(g * r.V) (fun j => -(shift c o').1 j / 2 ^ 10, fun j => -(shift c o').2 j / 2 ^ 10)
    have hT : T = indep₂ (fun j => gauss √(g * (32 * r.V)) (-(shift c o').1 j / 2 ^ 10)) fun j => gauss √(g * r.V) (-(shift c o').2 j / 2 ^ 10) := rfl
    have e : T.map ix = DG (fun k => √(Fintype.card (Fin g) : ℝ) * sides r k) (-cR (times c) (onScale o')) := by
      rw [hT, gauss_ix w₁ w₂, cR_over, Fintype.card_fin]
      generalize shift c o' = z
      congr 1 <;> funext k <;> cases k
      exacts [sqrt_mul g0.le _, sqrt_mul g0.le _, neg_div ((2 : ℝ) ^ 10) (z.1 _), neg_div ((2 : ℝ) ^ 10) (z.2 _)]
    have nz (y : Pair) : T y ≠ 0 := by
      rw [hT, indep₂_apply]
      exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (gauss_pos w₁.ne' _ _).ne') (prod_ne_zero_iff.2 fun _ _ => (gauss_pos w₂.ne' _ _).ne')
    rw [lawQ, ← e, ← coset_ix nz, times_ix, stacked_ix, shift, image_scale]
    rfl
  have main := sharpSum _ _ (Fin g) (stacked A) (sides r) (reserve r) εs r.live.B _ a F.ψ F.E F.X (times c)
    (fun j => onScale (x j)) (ix s) (onScale o') θ w (stacked_surjective A) (sides_pos h) (reserve_pos h)
    (reserve_lt h) εs_le.1 εs_le.2 (good_widths h hA) B0 ha (by rwa [Fintype.card_fin]) (F.rule ▸ F.rate.1) F.band
    (by rw [reserve_sq h, Fintype.card_fin]; exact F.main) (by rw [Fintype.card_fin]; exact F.tails)
    (fun j => by rw [cR_over]; exact short' h (hx j) hc)
    (by
      funext k
      have := congrFun (congrArg ix so) k
      rw [map_sum, map_add, map_nsmul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at this
      simp only [Finset.sum_apply, onScale, ← sum_div]
      rw [← Int.cast_sum, this]; push_cast; field_simp; ring)
    (fun j => by rw [cR_over]; exact near_rough h _)
  rw [renyi_ix a (by linarith) ix.toEquiv, show ⇑ix.toEquiv = ix from rfl, real, ideal]
  refine main.trans_eq ?_
  rw [reserve_sq h, Fintype.card_fin]; rfl
end CorrelatedParts.Proof
