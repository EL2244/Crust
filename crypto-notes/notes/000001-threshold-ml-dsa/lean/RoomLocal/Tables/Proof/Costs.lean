import RoomLocal.Tables.Statement
import RoomLocal.Proof.Smooth
import RoomLocal.Proof.Tests
import AllLive.Proof.Facts.Cost
/-! # The cost of an accept bit and of a release -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Classical Common Common.Gauss Real MeasureTheory RoomLocal.Proof
open Finset hiding image
open scoped ENNReal Matrix
open AllLive (Filter shift εs)
open AllLive.Proof (Ix stacked ix times times_ix stacked_ix stacked_surjective gauss_ix coset_ix map_ix eq_wP eq_coin εs_le onCoset rate_pos sharpSum shift_add cR_ix)
open MomentMatching (wP DG SR acc lawP lawQ pr cR nsq ipS NearS score γ1)
variable {t : Test} {D : ℕ}

theorem renyi_ix (a : ℝ) (ha : 1 ≤ a) {α β : Type} (e : α ≃ β) (p q : PMF α) : renyi a p q = SR a (p.map e) (q.map e) := by
  rw [renyi, SR, ← e.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [Subgaussian.map_equiv_apply, Subgaussian.map_equiv_apply, e.symm_apply_apply, div_eq_mul_inv, ← ENNReal.rpow_neg, neg_sub]
def widths (t : Test) : Ix → ℝ := Sum.elim (fun _ => √(5 * t.V)) fun _ => √(4 * t.V)
def reserve (t : Test) : ℝ := √(V₀ / t.V)
/-- The real vector `v / D`. -/
def onScale (D : ℕ) (v : Pair) : Ix → ℝ := fun k => ix v k / D
def rough (t : Test) (D : ℕ) (v : Pair) (z : Ix → ℤ) (ξ : ℝ) : ℝ := t.score D (ix.symm z) v (round (ς * ξ) / ς)
theorem cR_over (c : Rime.Challenge) (x : Pair) : cR (times c) (onScale D x) = onScale D (shift c x) := by
  have : onScale D x = (D : ℝ)⁻¹ • fun k => (ix x k : ℝ) := funext fun k => div_eq_inv_mul ..
  rw [this, cR, Matrix.mulVec_smul, ← cR, cR_ix]; exact funext fun k => (div_eq_inv_mul ..).symm
section
variable (h : V₀ < t.V)
include h
theorem V_pos : (0 : ℝ) < t.V := by exact_mod_cast (Nat.zero_le _).trans_lt h
theorem widths_pos (k : Ix) : 0 < widths t k := by
  have := V_pos h; cases k <;> simp only [widths, Sum.elim_inl, Sum.elim_inr] <;> positivity
theorem nonce_ne_zero (x : Pair) : t.nonce x ≠ 0 := by
  rw [show t.nonce = indep₂ (fun _ => gauss √(5 * t.V) 0) fun _ => gauss √(4 * t.V) 0 from rfl, indep₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (gauss_pos (widths_pos h (.inl 0)).ne' _ _).ne')
    (prod_ne_zero_iff.2 fun _ _ => (gauss_pos (widths_pos h (.inr 0)).ne' _ _).ne')
theorem nonce_ix : t.nonce.map ix = DG (widths t) 0 :=
  (gauss_ix (widths_pos h (.inl 0)) (widths_pos h (.inr 0)) 0 0).trans (by congr 1; funext i; cases i <;> rfl)
theorem reserve_sq : reserve t ^ 2 = V₀ / t.V := sq_sqrt (by have := V_pos h; positivity)
theorem reserve_pos : 0 < reserve t := sqrt_pos.2 (div_pos (by norm_num [V₀]) (V_pos h))
theorem reserve_lt : reserve t < 1 := (sqrt_lt' one_pos).2 (by rw [one_pow]; exact (div_lt_one (V_pos h)).2 (by exact_mod_cast h))
theorem good_widths {A : Mat} (g : Good A) : MomentMatching.Good (stacked A) (fun k => reserve t / √2 * widths t k) εs := by
  have v := V_pos h
  have e (a b : ℝ) (ha : 0 ≤ a) (hb : b = a * V₀ / 2) : reserve t / √2 * √(a * t.V) = √b := by
    rw [reserve, ← sqrt_div (by positivity), ← sqrt_mul (by positivity), hb]; congr 1; field_simp
  have : (fun k => reserve t / √2 * widths t k) = floors := by
    funext k; cases k
    exacts [e 5 _ (by norm_num) rfl, e 4 _ (by norm_num) (by ring)]
  rw [this]; exact (good_iff A).1 g
theorem ipS_over (y v : Pair) : ipS (widths t) (fun k => (ix y k : ℝ)) (onScale D v) = inner t.V y v / D := by
  have := V_pos h
  simp only [ipS, widths, onScale, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sq_sqrt (show (0 : ℝ) ≤ 5 * t.V by positivity),
    sq_sqrt (show (0 : ℝ) ≤ 4 * t.V by positivity), RoomLocal.inner, add_div, sum_div]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => by show (y.1 _ : ℝ) * (v.1 _ / _) / _ = _; ring) (sum_congr rfl fun _ _ => by show (y.2 _ : ℝ) * (v.2 _ / _) / _ = _; ring)
theorem nsq_over (v : Pair) : nsq (widths t) (onScale D v) = inner t.V v v / D ^ 2 := by
  have := V_pos h
  simp only [nsq, widths, onScale, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, div_pow, sq_sqrt (show (0 : ℝ) ≤ 5 * t.V by positivity),
    sq_sqrt (show (0 : ℝ) ≤ 4 * t.V by positivity), RoomLocal.inner, add_div, sum_div]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => by show (v.1 _ : ℝ) ^ 2 / _ / _ = _; ring) (sum_congr rfl fun _ _ => by show (v.2 _ : ℝ) ^ 2 / _ / _ = _; ring)
theorem near_rough (hb : 0 < t.bnd) (v : Pair) : NearS (widths t) (onScale D v) t.B (1 / 2 ^ 57) (rough t D v) := by
  refine ⟨fun z => (measurable_from_top (f := fun pad : ℤ => t.score D (ix.symm z) v (pad / ς))).comp measurable_round, fun z ξ => ?_⟩
  obtain ⟨y, rfl⟩ := ix.surjective z
  rw [score, ipS_over h, nsq_over h, rough, AddEquiv.symm_apply_apply]
  exact score_near t D y v ξ hb
end
/-- The accept bit of the nonce `y`. -/
def flag (t : Test) (D : ℕ) (v y : Pair) : PMF Bool := rounded.bind fun pad => (unif _).map (t.accept D y v pad)
theorem tested_eq (A : Mat) (c : Rime.Challenge) (x : Pair) (w : Vec 6 Fq) :
    tested t D A c x w = (onCoset A t.nonce w).bind fun y => (flag t D (shift c x) y).map (y, ·) := by
  simp only [tested, flag, PMF.map_bind, PMF.map_comp]; rfl

variable {g : ℕ} {a : ℝ} (F : Figures t g a) (h : V₀ < t.V) (hb : 0 < t.bnd) (hm : 0 < t.m) (hD : 0 < D) {A : Mat} {x : Pair} {o : Out}
theorem short (h : V₀ < t.V) (hD : 0 < D) (hx : t.KeyCheck D x) (hc : Filter (sampleInBall o)) :
    nsq (widths t) (onScale D (shift (sampleInBall o) x)) ≤ (1 - reserve t ^ 2) * t.B ^ 2 := by
  rw [nsq_over h, reserve_sq h]; exact shortShift t D x o (by omega) hD hx hc
include h hb hm hD
theorem flag_true (hx : t.KeyCheck D x) (hc : Filter (sampleInBall o)) (y : Pair) :
    flag t D (shift (sampleInBall o) x) y true = .ofReal (acc F.ψ (rough t D (shift (sampleInBall o) x)) (ix y)) := by
  have s := short h hD hx hc
  rw [nsq_over h] at s
  have e (pad : ℤ) := ruleOnIntegers t D y (shift (sampleInBall o) x) pad (by omega) hb hm hD (s.trans (by nlinarith [sq_nonneg (reserve t), sq_nonneg t.B]))
  have m : Measurable fun ξ => F.ψ.ψ (rough t D (shift (sampleInBall o) x) (ix y) ξ) := F.ψ.meas.comp ((near_rough h hb _).1 _)
  rw [flag, PMF.bind_apply]
  simp only [e, ← F.rule]
  rw [mean_rounded, acc, ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound m.aestronglyMeasurable 1 (.of_forall fun ξ => by rw [Real.norm_of_nonneg (F.ψ.mem _).1]; exact (F.ψ.mem _).2))
    (.of_forall fun ξ => (F.ψ.mem _).1)]
  rfl
theorem bit_true (hx : t.KeyCheck D x) (hc : Filter (sampleInBall o)) (w : Vec 6 Fq) : (onCoset A t.nonce w).bind (flag t D (shift (sampleInBall o) x)) true =
    ∑' z, MomentMatching.cond (DG (widths t) 0) (fun z => stacked A z = w) z * .ofReal (acc F.ψ (rough t D (shift (sampleInBall o) x)) z) := by
  rw [← nonce_ix h, ← coset_ix (nonce_ne_zero h), tsum_map_mul, PMF.bind_apply]
  simp only [flag_true F h hb hm hD hx hc]
theorem after_ix (hA : Good A) (hx : t.KeyCheck D x) (hc : Filter (sampleInBall o)) (w : Vec 6 Fq) : ∃ k : ℝ≥0∞, ∀ z,
    ((given (tested t D A (sampleInBall o) x w) (·.2 = true)).map (·.1)).map ix z =
      k * if stacked A z = w then DG (widths t) 0 z * .ofReal (acc F.ψ (rough t D (shift (sampleInBall o) x)) z) else 0 := by
  have B0 : 0 < t.B := div_pos (by exact_mod_cast hb) (by norm_num)
  have ne := rate_pos _ _ _ _ _ _ _ F.ψ F.E _ w (stacked_surjective A) (widths_pos h) (reserve_pos h) εs_le.1 εs_le.2
    (good_widths h hA) B0 (F.rule ▸ F.rate.1) F.band (short h hD hx hc) (near_rough h hb _)
  rw [← bit_true F h hb hm hD hx hc] at ne
  rw [tested_eq]
  set c := sampleInBall o
  set p := onCoset A t.nonce w
  set J := p.bind fun y => (flag t D (shift c x) y).map (y, ·)
  have pair (y : Pair) (b : Bool) : J (y, b) = p y * flag t D (shift c x) y b := by
    rw [PMF.bind_apply, tsum_eq_single y fun y' e => by simp [PMF.map_apply, e.symm]]
    cases b <;> simp [PMF.map_apply]
  have pos : J.toOuterMeasure {u | u.2 = true} ≠ 0 := by
    by_contra z
    refine ne ?_
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
    intro y; by_contra n
    exact (event_ne_zero_iff (E := {u : Pair × Bool | u.2 = true})).2 ⟨(y, true), rfl, by rwa [PMF.mem_support_iff, pair]⟩ z
  obtain ⟨y₀, hy₀⟩ := image_surjective A w
  refine ⟨(J.toOuterMeasure {u | u.2 = true})⁻¹ * (t.nonce.toOuterMeasure {y | image A y = w})⁻¹, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := ix.surjective z
  rw [map_ix, AddEquiv.symm_apply_apply, PMF.map_apply,
    tsum_eq_single (y, true) fun u e => by
      split_ifs with e'
      · rw [given_apply (test := fun u : Pair × Bool => u.2 = true) pos, if_neg fun t => e (Prod.ext e'.symm t), zero_mul]
      · rfl,
    if_pos rfl, given_apply (test := fun u : Pair × Bool => u.2 = true) pos, if_pos rfl, pair, flag_true F h hb hm hD hx hc,
    ← nonce_ix h, map_ix, AddEquiv.symm_apply_apply, stacked_ix]
  simp only [p, onCoset]
  rw [given_apply (test := fun y => image A y = w) (event_ne_zero_iff.2 ⟨y₀, hy₀, nonce_ne_zero h y₀⟩)]
  split_ifs <;> ring
omit h hb hm hD

theorem costs : Costs := by
  intro t g D a F A o h hb hm hD ha hA hc c
  have B0 : 0 < t.B := div_pos (by exact_mod_cast hb) (by norm_num)
  refine ⟨fun x w hx => ?_, fun x w s o' two hx so => ?_⟩
  · have := MomentMatching.Proof.oneFlag_holds _ _ (stacked A) (widths t) _ (reserve t) εs t.B _ a F.ψ F.E (rough t D (shift c x)) w
      (stacked_surjective A) (widths_pos h) (reserve_pos h) (reserve_lt h) εs_le.1 εs_le.2 (good_widths h hA) B0 ha
      (F.rule ▸ F.rate.1) (F.rule ▸ F.rate.2) F.band (short h hD hx hc) (near_rough h hb _)
    rw [← bit_true F h hb hm hD hx hc, ← eq_coin, show pr F.ψ.ψ = t.p by rw [F.rule]; rfl] at this
    rw [renyi_ix a (by linarith) (.refl _), tested_eq]
    simp only [Equiv.coe_refl, PMF.map_id, PMF.map_bind, PMF.map_comp, Function.comp_def, show ∀ p : PMF Bool, p.map (fun b => b) = p from PMF.map_id]
    exact this
  let θ (j : Fin g) := rough t D (shift c (x j))
  have real : (released t D A c x w s).map ix = lawP (stacked A) (widths t) F.ψ θ w (times c *ᵥ ix s) := by
    choose k hk using fun j => after_ix F h hb hm hD hA (hx j) hc (w j)
    set P := fun j => given (tested t D A c (x j) (w j)) (·.2 = true)
    have law : (Subgaussian.pi fun j => ((P j).map (·.1)).map ix).map (fun z => ∑ j, z j + times c *ᵥ ix s) =
        lawP (stacked A) (widths t) F.ψ θ w (times c *ᵥ ix s) := by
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
  have w₁ : 0 < √(g * (5 * t.V) : ℝ) := by positivity
  have w₂ : 0 < √(g * (4 * t.V) : ℝ) := by positivity
  have ideal : (target t D A c g o' (∑ i, w i + scale c (image A s))).map ix =
      lawQ (stacked A) (widths t) (Fintype.card (Fin g)) (cR (times c) (onScale D o')) (∑ j, w j + stacked A (times c *ᵥ ix s)) := by
    set T := Ladder.gaussAt √(g * (5 * t.V)) √(g * (4 * t.V)) (fun j => -(shift c o').1 j / D, fun j => -(shift c o').2 j / D)
    have hT : T = indep₂ (fun j => gauss √(g * (5 * t.V)) (-(shift c o').1 j / D)) fun j => gauss √(g * (4 * t.V)) (-(shift c o').2 j / D) := rfl
    have e : T.map ix = DG (fun k => √(Fintype.card (Fin g) : ℝ) * widths t k) (-cR (times c) (onScale D o')) := by
      rw [hT, gauss_ix w₁ w₂, cR_over, Fintype.card_fin]
      generalize shift c o' = z
      congr 1 <;> funext k <;> cases k
      exacts [sqrt_mul g0.le _, sqrt_mul g0.le _, neg_div (D : ℝ) (z.1 _), neg_div (D : ℝ) (z.2 _)]
    have nz (y : Pair) : T y ≠ 0 := by
      rw [hT, indep₂_apply]
      exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (gauss_pos w₁.ne' _ _).ne') (prod_ne_zero_iff.2 fun _ _ => (gauss_pos w₂.ne' _ _).ne')
    rw [lawQ, ← e, ← coset_ix nz, times_ix, stacked_ix, shift, image_scale]
    rfl
  have D0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have main := sharpSum _ _ (Fin g) (stacked A) (widths t) (reserve t) εs t.B _ a F.ψ F.E F.X (times c)
    (fun j => onScale D (x j)) (ix s) (onScale D o') θ w (stacked_surjective A) (widths_pos h) (reserve_pos h)
    (reserve_lt h) εs_le.1 εs_le.2 (good_widths h hA) B0 ha (by rwa [Fintype.card_fin]) (F.rule ▸ F.rate.1) F.band
    (by rw [reserve_sq h, Fintype.card_fin]; exact F.main) (by rw [Fintype.card_fin]; exact F.tails)
    (fun j => by rw [cR_over]; exact short h hD (hx j) hc)
    (by
      funext k
      have := congrFun (congrArg ix so) k
      rw [map_sum, map_add, map_nsmul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at this
      simp only [Finset.sum_apply, onScale, ← sum_div]
      rw [← Int.cast_sum, this]; push_cast; field_simp)
    (fun j => by rw [cR_over]; exact near_rough h hb _)
  rw [renyi_ix a (by linarith) ix.toEquiv, show ⇑ix.toEquiv = ix from rfl, real, ideal]
  refine main.trans_eq ?_
  rw [reserve_sq h, Fintype.card_fin]; rfl
end RoomLocal.Tables.Proof
