import AllLive.Proof.Facts.Bridge
import AllLive.Proof.Facts.RatePos
import AllLive.Proof.Facts.SharpSum
import Common.Hops.Proof.Renyi
/-! # The cost of an accept bit and of a released sum -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Real
open Finset hiding image
open scoped ENNReal Matrix
open MomentMatching (wP DG SR acc lawP lawQ pr cR)
open Rime (Challenge)
variable {α β : Type} {r : Row}

theorem εs_le : 0 ≤ εs ∧ εs ≤ 1 / 100 := by unfold εs; norm_num
theorem moment_eq_SR (a : ℝ) (p q : PMF α) : moment a p q 1 = SR a p q := by simp [moment, SR]
theorem moment_map {a : ℝ} (ha : 1 < a) (p q : PMF α) (f : α → β) : moment a (p.map f) (q.map f) 1 ≤ moment a p q 1 := by
  obtain ⟨chain, same, -⟩ := Common.Hop.Moment.renyi a ha
  refine (chain α β p q (fun x => .pure (f x)) (fun x => .pure (f x)) 1).trans_eq (congrArg _ (funext fun x => ?_))
  rw [same, avg_pure]; rfl
theorem eq_coin (b : PMF Bool) : b = MomentMatching.coin (b true) := by
  have t : b true + b false = 1 := by simpa [tsum_fintype] using b.tsum_coe
  have l := min_eq_left (b.coe_le_one true)
  ext x; cases x
  · simp only [MomentMatching.coin, PMF.ofFintype_apply, l, Bool.false_eq_true, if_false]
    rw [← t, ENNReal.add_sub_cancel_left (b.apply_ne_top _)]
  · simp only [MomentMatching.coin, PMF.ofFintype_apply, l, if_true]
theorem one_add_le {x : ℝ} (h : 0 ≤ x) : 1 + ENNReal.ofReal x ≤ .ofReal (exp x) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h]
  exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp x])

variable {g : ℕ} {a : ℝ} (F : Figures r g a) (h : r.Ok) {A : Mat} {x : Pair} {c : Challenge} (hx : r.Passes x) (hc : Picked c)
include h hx hc
/-- The chance of an accept bit on a coset, on the stacked index. -/
theorem bit_true (w : Vec 6 Fq) : (onCoset A (nonceLaw r) w).bind (flagLaw r x c) true =
    ∑' z, MomentMatching.cond (DG (widths r) 0) (fun z => stacked A z = w) z * .ofReal (acc F.ψ (rough r (shift c x)) z) := by
  rw [← nonce_ix h.width.1, ← coset_ix (nonce_ne_zero h.width.1), tsum_map_mul, PMF.bind_apply]
  simp only [flag_true h F.rule hx hc]
include F in
theorem bit_ne_zero (hA : Good A) (w : Vec 6 Fq) : (onCoset A (nonceLaw r) w).bind (flagLaw r x c) true ≠ 0 := by
  have v := h.width.1
  rw [bit_true F h hx hc]
  exact rate_pos _ _ _ _ _ _ _ F.ψ F.E _ w (stacked_surjective A) (widths_pos v) (reserve_pos v) εs_le.1 εs_le.2
    (good_widths v hA) (B_pos h) (F.rule ▸ F.rate.1) F.band (nsq_ix v _ ▸ short_ix h hx hc) (near_rough h _)
/-- A nonce given its image and its accept bit, on the stacked index. -/
theorem after_ix (hA : Good A) (w : Vec 6 Fq) : ∃ k : ℝ≥0∞, ∀ z,
    (after (onCoset A (nonceLaw r) w) (flagLaw r x c)).map ix z =
      k * if stacked A z = w then DG (widths r) 0 z * .ofReal (acc F.ψ (rough r (shift c x)) z) else 0 := by
  set p := onCoset A (nonceLaw r) w
  set J := p.bind fun y => (flagLaw r x c y).map (y, ·)
  have pair (y : Pair) (b : Bool) : J (y, b) = p y * flagLaw r x c y b := by
    rw [PMF.bind_apply, tsum_eq_single y fun y' e => by simp [PMF.map_apply, e.symm]]
    cases b <;> simp [PMF.map_apply]
  have pos : J.toOuterMeasure {u | u.2 = true} ≠ 0 := by
    by_contra z
    refine bit_ne_zero F h hx hc hA w ?_
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
    intro y; by_contra n
    exact (event_ne_zero_iff (E := {u : Pair × Bool | u.2 = true})).2 ⟨(y, true), rfl, by rwa [PMF.mem_support_iff, pair]⟩ z
  obtain ⟨y₀, hy₀⟩ := image_surjective A w
  refine ⟨(J.toOuterMeasure {u | u.2 = true})⁻¹ * ((nonceLaw r).toOuterMeasure {y | image A y = w})⁻¹, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := ix.surjective z
  rw [map_ix, AddEquiv.symm_apply_apply, after, PMF.map_apply,
    tsum_eq_single (y, true) fun u e => by
      split_ifs with e'
      · rw [given_apply (test := fun u : Pair × Bool => u.2 = true) pos, if_neg fun t => e (Prod.ext e'.symm t), zero_mul]
      · rfl,
    if_pos rfl, given_apply (test := fun u : Pair × Bool => u.2 = true) pos, if_pos rfl, pair, flag_true h F.rule hx hc,
    ← nonce_ix h.width.1, map_ix, AddEquiv.symm_apply_apply, stacked_ix]
  simp only [p, onCoset]
  rw [given_apply (test := fun y => image A y = w) (event_ne_zero_iff.2 ⟨y₀, hy₀, nonce_ne_zero h.width.1 y₀⟩)]
  split_ifs <;> ring
omit h hx hc

theorem bitCost : BitCost := by
  intro r g a F A x c w h ha hA hx hc b
  have v := h.width.1
  have nn : 0 ≤ F.bit := by
    have : 0 < 1 / r.p - 1 := sub_pos.2 (one_lt_one_div F.rate.1 F.rate.2)
    unfold Figures.bit MomentMatching.fF; positivity
  refine ⟨?_, bit_ne_zero F h hx hc hA w, nn⟩
  have := MomentMatching.Proof.oneFlag_holds _ _ (stacked A) (widths r) _ (reserve r) εs r.B εθ a F.ψ F.E (rough r (shift c x)) w
    (stacked_surjective A) (widths_pos v) (reserve_pos v) (reserve_lt v) εs_le.1 εs_le.2 (good_widths v hA) (B_pos h) ha
    (F.rule ▸ F.rate.1) (F.rule ▸ F.rate.2) F.band (nsq_ix v _ ▸ short_ix h hx hc) (near_rough h _)
  rw [← bit_true F h hx hc, ← eq_coin, show pr F.ψ.ψ = r.p by rw [F.rule]; rfl] at this
  rw [moment_eq_SR]
  exact this.trans (one_add_le nn)

/-- Draws at the places outside `C`, with 0 at `C`, read at the places outside `C`. -/
theorem each_outside {n : ℕ} (C : Finset (Fin n)) [Zero α] (P : Fin n → PMF α) :
    (each n fun j => if j ∈ C then pure 0 else P j).map (fun y (j : ↥Cᶜ) => y j) = Subgaussian.pi fun j : ↥Cᶜ => P j := by
  ext z
  let y₀ : Fin n → α := fun j => if h : j ∈ Cᶜ then z ⟨j, h⟩ else 0
  have back : z = fun j : ↥Cᶜ => y₀ j := funext fun j => by simp only [y₀, dif_pos j.2]
  rw [PMF.map_apply, tsum_eq_single y₀ fun y e => ?_, if_pos back, each_apply, Subgaussian.pi_apply,
    ← prod_mul_prod_compl C, prod_eq_one fun j hj => ?_, one_mul, ← prod_coe_sort]
  · exact prod_congr rfl fun j _ => by rw [if_neg (mem_compl.1 j.2)]; exact congrArg _ (dif_pos j.2)
  · rw [if_pos hj, show y₀ j = 0 from dif_neg (by simpa using hj)]; exact PMF.pure_apply_self _
  · split_ifs with e'
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 e
      have : j ∈ C := by
        by_contra n
        exact hj (by simp only [y₀, dif_pos (mem_compl.2 n), e'])
      rw [each_apply]
      refine prod_eq_zero (mem_univ j) ?_
      rw [if_pos this]
      exact PMF.pure_apply_of_ne _ _ fun e'' => hj (e''.trans (show y₀ j = 0 from dif_neg (by simpa using this)).symm)
    · rfl

theorem sumCost : SumCost := by
  intro r C S a F A c x w h ha two hA hx hc dis
  have v := h.width.1
  set s := ∑ j ∈ S, x j
  set o := ∑ j ∈ Cᶜ \ S, x j
  have sub : S ⊆ Cᶜ := fun j hj => mem_compl.2 (disjoint_left.1 dis hj)
  have so : ∑ j ∈ Cᶜ, x j = s + o := by rw [add_comm, sum_sdiff sub]
  have card : Fintype.card ↥Cᶜ = #Cᶜ := Fintype.card_coe _
  let φ (z : Ix → ℤ) : Vec 5 Fq := modq (ix.symm z + shift c o).1
  let θ (j : ↥Cᶜ) := rough r (shift c (x j))
  have real : realSum r C A c x w = (lawP (stacked A) (widths r) F.ψ θ (fun j => w j) (times c *ᵥ ix s)).map φ := by
    choose k hk using fun j : ↥Cᶜ => after_ix F h (hx j (mem_compl.1 j.2)) hc hA (w j)
    set P := fun j => after (onCoset A (nonceLaw r) (w j)) (flagLaw r (x j) c)
    have law : (Subgaussian.pi fun j : ↥Cᶜ => (P j).map ix).map (fun z => ∑ j, z j + times c *ᵥ ix s) =
        lawP (stacked A) (widths r) F.ψ θ (fun j => w j) (times c *ᵥ ix s) := by
      refine eq_wP (k := ∏ j, k j) fun Z => ?_
      rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      simp only [Subgaussian.pi_apply, P, hk, prod_mul_distrib, prod_ite_zero, mem_univ, forall_const, eq_comm (a := Z)]
      by_cases e : ∑ j, z j + times c *ᵥ ix s = Z <;> by_cases e' : ∀ j : ↥Cᶜ, stacked A (z j) = w j <;>
        simp only [e, e', θ, if_true, if_false, true_and, false_and, mul_zero, implies_true]
    rw [← law, Subgaussian.pi_map (fun j : ↥Cᶜ => P j) fun _ => ix, ← each_outside, PMF.map_comp, PMF.map_comp, PMF.map_comp, realSum]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    simp only [Function.comp, φ, times_ix, ← map_sum, ← map_add, AddEquiv.symm_apply_apply]
    rw [sum_coe_sort Cᶜ y, add_assoc, ← shift_add, ← so, shift_sum, ← sum_add_distrib, Prod.fst_sum, modq_sum]
  have g0 : (0 : ℝ) < #Cᶜ := by exact_mod_cast (by omega : 0 < #Cᶜ)
  have w₁ : 0 < √(#Cᶜ * (32 * r.V) : ℝ) := by have := V_pos v; positivity
  have w₂ : 0 < √(#Cᶜ * r.V : ℝ) := by have := V_pos v; positivity
  have ideal : idealSum r C A c w (image A s) o = (lawQ (stacked A) (widths r) (Fintype.card ↥Cᶜ) (cR (times c) fun k => ix o k)
      (∑ j : ↥Cᶜ, w j + stacked A (times c *ᵥ ix s))).map φ := by
    have t : (Inner.target r #Cᶜ c o).map ix =
        DG (fun k => √(Fintype.card ↥Cᶜ : ℝ) * widths r k) (-cR (times c) fun k => ix o k) := by
      rw [Inner.target, gauss_ix w₁ w₂, cR_ix, card]
      congr 1 <;> funext k <;> cases k
      · exact Real.sqrt_mul g0.le _
      · exact Real.sqrt_mul g0.le _
      · rfl
      · rfl
    have nz (y : Pair) : Inner.target r #Cᶜ c o y ≠ 0 := by
      rw [Inner.target, Gauss.indep₂_apply]
      exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos w₁.ne' _ _).ne')
        (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos w₂.ne' _ _).ne')
    rw [lawQ, ← t, ← coset_ix nz, PMF.map_comp, times_ix, stacked_ix, sum_coe_sort Cᶜ w, shift, image_scale]
    rfl
  have main := sharpSum _ _ ↥Cᶜ (stacked A) (widths r) (reserve r) εs r.B εθ a F.ψ F.E F.X (times c)
    (fun j k => ix (x j) k) (ix s) (fun k => ix o k) θ (fun j => w j) (stacked_surjective A) (widths_pos v) (reserve_pos v)
    (reserve_lt v) εs_le.1 εs_le.2 (good_widths v hA) (B_pos h) ha (card ▸ two) (F.rule ▸ F.rate.1) F.band
    (by rw [reserve_sq v, card]; exact F.main) (by rw [card]; exact F.tails)
    (fun j => by rw [cR_ix, nsq_ix v]; exact short_ix h (hx j (mem_compl.1 j.2)) hc)
    (by
      funext k
      have := congrFun (congrArg ix so) k
      rw [map_sum, map_add, ← sum_coe_sort, Finset.sum_apply, Pi.add_apply] at this
      rw [Finset.sum_apply]; exact_mod_cast this)
    (fun j => by rw [cR_ix]; exact near_rough h _)
  rw [real, ideal]
  refine (moment_map (by linarith) _ _ φ).trans ((moment_eq_SR ..).trans_le (main.trans ?_))
  rw [reserve_sq v, card]
  refine le_trans (le_of_eq ?_) (one_add_le (x := F.release) ENNReal.toReal_nonneg)
  rw [Figures.release, ENNReal.ofReal_toReal F.finite]; rfl
end AllLive.Proof
