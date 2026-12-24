import Refine.RimeWider.Core.Proof.Rule
/-! # An accept bit and a released sum, from the checks of a table -/
noncomputable section
namespace Refine.RampCore.Proof
open Classical Common Common.Gauss Real MeasureTheory
open Finset hiding image
open Refine.RimeWider (Row nine KeyCheck Accepts)
open scoped ENNReal Matrix
open AllLive (Filter shift wt εs V₀)
open AllLive.Proof (Ix stacked ix times times_ix stacked_ix stacked_surjective gauss_ix coset_ix map_ix eq_wP eq_coin εs_le onCoset rate_pos sharpSum
  cR_ix widths reserve widths_pos nonce_ne_zero nonce_ix reserve_sq reserve_pos reserve_lt good_widths ipS_ix nsq_ix nonceLaw)
open AllLive.Witness (rule)
open MomentMatching (wP DG SR acc lawP lawQ pr cR nsq ipS NearS γ1)
open RoomLocal (ς rounded)
open RoomLocal.Proof (measurable_round mean_rounded)
open RoomLocal.Tables.Proof (renyi_ix Base env tailOk S1)
open CorrelatedParts (Good)
open CorrelatedParts.Tables (Fit mainOk whole)

/-- The real vector `v / D`. -/
def onScale (D : ℕ) (v : Pair) : Ix → ℝ := fun k => ix v k / D
def rough (ρ : Row) (B : ℝ) (v : Pair) (z : Ix → ℤ) (ξ : ℝ) : ℝ := score ρ B (ix.symm z) v (round (ς * ξ) / ς)
theorem cR_over (D : ℕ) (c : Rime.Challenge) (x : Pair) : cR (times c) (onScale D x) = onScale D (shift c x) := by
  have : onScale D x = (D : ℝ)⁻¹ • fun k => (ix x k : ℝ) := funext fun k => div_eq_inv_mul ..
  rw [this, cR, Matrix.mulVec_smul, ← cR, cR_ix]; exact funext fun k => (div_eq_inv_mul ..).symm
/-- The accept bit of the nonce `y`. -/
def flag (ρ : Row) (c : Rime.Challenge) (r y : Pair) : PMF Bool :=
  rounded.bind fun pad => (unif (Rime.B 8)).map fun u => decide (Accepts ρ y c r pad (List.ofFn u))

variable {ρ : Row} {β : Base} {b d R : ℕ} {tab : List ℕ} (l : Link ρ β b d tab) (h : Fit β R) {A : Mat} {r : Pair} {o : Out}
include l
theorem tested_eq (c : Rime.Challenge) (w : Vec 6 Fq) :
    tested ρ A c r w = (onCoset A (nonceLaw β.row) w).bind fun y => (flag ρ c r y).map (y, ·) := by
  simp only [tested, flag, PMF.map_bind, PMF.map_comp, ← l.V]; rfl
include h
theorem ipS_over (y v : Pair) : ipS (widths β.row) (fun k => (ix y k : ℝ)) (onScale ρ.D v) = wt y v / (32 * ρ.V) / ρ.D := by
  rw [← l.V, ← show _ = (_ / (32 * β.V) : ℝ) from ipS_ix (V_lt h) y v, ipS, ipS, sum_div]
  exact sum_congr rfl fun _ _ => by simp only [onScale]; ring
theorem nsq_over (v : Pair) : nsq (widths β.row) (onScale ρ.D v) = wt v v / (32 * ρ.V) / ρ.D ^ 2 := by
  rw [← l.V, ← show _ = (_ / (32 * β.V) : ℝ) from nsq_ix (V_lt h) v, nsq, nsq, sum_div]
  exact sum_congr rfl fun _ _ => by simp only [onScale]; ring
theorem near_rough (v : Pair) : NearS (widths β.row) (onScale ρ.D v) β.row.B (1 / 2 ^ 57) (rough ρ β.row.B v) := by
  refine ⟨fun z => (measurable_from_top (f := fun pad : ℤ => score ρ β.row.B (ix.symm z) v (pad / ς))).comp measurable_round, fun z ξ => ?_⟩
  obtain ⟨y, rfl⟩ := ix.surjective z
  rw [MomentMatching.score, ipS_over l h, nsq_over l h, rough, AddEquiv.symm_apply_apply]
  exact score_near h y v ξ
theorem short' (hr : KeyCheck ρ r) (hc : Filter (sampleInBall o)) :
    nsq (widths β.row) (onScale ρ.D (shift (sampleInBall o) r)) ≤ (1 - reserve β.row ^ 2) * β.row.B ^ 2 := by
  rw [nsq_over l h, reserve_sq (V_lt h), show β.row.V = ρ.V from l.V]; exact short l h hr hc
theorem flag_true (hr : KeyCheck ρ r) (hc : Filter (sampleInBall o)) (y : Pair) :
    flag ρ (sampleInBall o) r y true = .ofReal (acc (full β tab) (rough ρ β.row.B (shift (sampleInBall o) r)) (ix y)) := by
  have s := short' l h hr hc
  rw [nsq_over l h] at s
  have e (pad : ℤ) := accepts l h y r (sampleInBall o) pad (s.trans (by nlinarith [sq_nonneg (reserve β.row), sq_nonneg β.row.B]))
  rw [flag, PMF.bind_apply]
  simp only [e]
  rw [mean_rounded, acc, ofReal_integral_eq_lintegral_ofReal (Rule.integrable _ ((near_rough l h _).1 _)) (.of_forall fun ξ => ((full β tab).mem _).1)]
  rfl
theorem bit_true (hr : KeyCheck ρ r) (hc : Filter (sampleInBall o)) (w : Vec 6 Fq) :
    (onCoset A (nonceLaw β.row) w).bind (flag ρ (sampleInBall o) r) true = ∑' z, MomentMatching.cond (DG (widths β.row) 0) (fun z => stacked A z = w) z *
      .ofReal (acc (full β tab) (rough ρ β.row.B (shift (sampleInBall o) r)) z) := by
  rw [← nonce_ix (V_lt h), ← coset_ix (nonce_ne_zero (V_lt h)), tsum_map_mul, PMF.bind_apply]
  simp only [flag_true l h hr hc]
theorem p_mem : 0 < pr (full β tab).ψ ∧ pr (full β tab).ψ < 1 := by
  obtain ⟨a, c⟩ := rate_mem l h; obtain ⟨e, f⟩ := h.p_mem
  exact ⟨by linarith, by norm_num at c ⊢; linarith⟩
omit l in
theorem good' (g : Good A) : MomentMatching.Good (stacked A) (fun k => reserve β.row / √2 * widths β.row k) εs :=
  good_widths (V_lt h) ((CorrelatedParts.Proof.good_iff A).1 g)
theorem after_ix (hA : Good A) (hr : KeyCheck ρ r) (hc : Filter (sampleInBall o)) (w : Vec 6 Fq) : ∃ k : ℝ≥0∞, ∀ z,
    ((given (tested ρ A (sampleInBall o) r w) (·.2 = true)).map (·.1)).map ix z =
      k * if stacked A z = w then DG (widths β.row) 0 z * .ofReal (acc (full β tab) (rough ρ β.row.B (shift (sampleInBall o) r)) z) else 0 := by
  have v := V_lt h
  have ne := rate_pos _ _ _ _ _ _ _ (full β tab) (wide l h) _ w (stacked_surjective A) (widths_pos v) (reserve_pos v) εs_le.1 εs_le.2
    (good' h hA) h.B_mem.1 (p_mem l h).1 ((D0_wide l h).2.trans (by norm_num)) (short' l h hr hc) (near_rough l h _)
  rw [← bit_true l h hr hc] at ne
  rw [tested_eq l]
  set c := sampleInBall o
  set p := onCoset A (nonceLaw β.row) w
  set J := p.bind fun y => (flag ρ c r y).map (y, ·)
  have pair (y : Pair) (b : Bool) : J (y, b) = p y * flag ρ c r y b := by
    rw [PMF.bind_apply, tsum_eq_single y fun y' e => by simp [PMF.map_apply, e.symm]]
    cases b <;> simp [PMF.map_apply]
  have pos : J.toOuterMeasure {u | u.2 = true} ≠ 0 := by
    by_contra z
    refine ne ?_
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
    intro y; by_contra n
    exact (event_ne_zero_iff (E := {u : Pair × Bool | u.2 = true})).2 ⟨(y, true), rfl, by rwa [PMF.mem_support_iff, pair]⟩ z
  obtain ⟨y₀, hy₀⟩ := image_surjective A w
  refine ⟨(J.toOuterMeasure {u | u.2 = true})⁻¹ * ((nonceLaw β.row).toOuterMeasure {y | image A y = w})⁻¹, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := ix.surjective z
  rw [map_ix, AddEquiv.symm_apply_apply, PMF.map_apply,
    tsum_eq_single (y, true) fun u e => by
      split_ifs with e'
      · rw [given_apply (test := fun u : Pair × Bool => u.2 = true) pos, if_neg fun t => e (Prod.ext e'.symm t), zero_mul]
      · rfl,
    if_pos rfl, given_apply (test := fun u : Pair × Bool => u.2 = true) pos, if_pos rfl, pair, flag_true l h hr hc,
    ← nonce_ix v, map_ix, AddEquiv.symm_apply_apply, stacked_ix]
  simp only [p, onCoset]
  rw [given_apply (test := fun y => image A y = w) (event_ne_zero_iff.2 ⟨y₀, hy₀, nonce_ne_zero v y₀⟩)]
  split_ifs <;> ring

theorem bit (hA : Good A) (hc : Filter (sampleInBall o)) {a : ℕ} (a2 : 2 ≤ a) (a3 : a ≤ 256) (w : Vec 6 Fq) (hr : KeyCheck ρ r) :
    renyi a ((tested ρ A (sampleInBall o) r w).map (·.2)) (MomentMatching.coin (.ofReal (pr (full β tab).ψ))) ≤ 1 + 1 / 2 ^ 89 := by
  have v := V_lt h
  have a2' : (2 : ℝ) ≤ a := by exact_mod_cast a2
  have := MomentMatching.Proof.oneFlag_holds _ _ (stacked A) (widths β.row) _ (reserve β.row) εs β.row.B _ a (full β tab) (wide l h)
    (rough ρ β.row.B (shift (sampleInBall o) r)) w (stacked_surjective A) (widths_pos v) (reserve_pos v) (reserve_lt v) εs_le.1 εs_le.2 (good' h hA)
    h.B_mem.1 a2' (p_mem l h).1 (p_mem l h).2 ((D0_wide l h).2.trans (by norm_num)) (short' l h hr hc) (near_rough l h _)
  rw [← bit_true l h hr hc, ← eq_coin] at this
  rw [renyi_ix a (by linarith) (.refl _), tested_eq l]
  simp only [Equiv.coe_refl, PMF.map_id, PMF.map_bind, PMF.map_comp, Function.comp_def, show ∀ p : PMF Bool, p.map (fun b => b) = p from PMF.map_id]
  refine this.trans (add_le_add_right ((ENNReal.ofReal_le_ofReal (bit_le l h a2' (by exact_mod_cast a3))).trans_eq ?_) _)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

theorem release (hA : Good A) (hc : Filter (sampleInBall o)) {a g n1 n2 n3 k L x w' J n : ℕ} {ks : List ℕ} {Ls : List (ℕ × ℕ)}
    (hm : mainOk β w' J n Ls = true) (mem : (g, L) ∈ Ls) (ok : tailOk β R (a + 1) g n1 n2 n3 k ks L x = true) (a2 : 2 ≤ a) (two : 2 ≤ g) (g17 : g ≤ 17)
    (r : Fin g → Pair) (w : Fin g → Vec 6 Fq) (s o' : Pair) (hr : ∀ i, KeyCheck ρ (r i)) (so : ∑ i, r i = ρ.D • s + o') :
    renyi a (released ρ A (sampleInBall o) r w s) (target ρ A (sampleInBall o) g o' (∑ i, w i + scale (sampleInBall o) (image A s))) ≤
      (1 + .ofReal (1 / 2 ^ 82)) * (1 + .ofReal (x / 2 ^ 128)) := by
  obtain ⟨-, a3, X, tails, main, xi⟩ := whole h hm mem ok
  have v := V_lt h
  have a2' : (2 : ℝ) ≤ a := by exact_mod_cast a2
  have a3' : (a : ℝ) + 1 ≤ 256 := by exact_mod_cast a3
  have D0 : (0 : ℝ) < ρ.D := by exact_mod_cast l.pos.2
  set c := sampleInBall o
  let θ (j : Fin g) := rough ρ β.row.B (shift c (r j))
  have real : (released ρ A c r w s).map ix = lawP (stacked A) (widths β.row) (full β tab) θ w (times c *ᵥ ix s) := by
    choose k hk using fun j => after_ix l h hA (hr j) hc (w j)
    set P := fun j => given (tested ρ A c (r j) (w j)) (·.2 = true)
    have law : (Subgaussian.pi fun j => ((P j).map (·.1)).map ix).map (fun z => ∑ j, z j + times c *ᵥ ix s) =
        lawP (stacked A) (widths β.row) (full β tab) θ w (times c *ᵥ ix s) := by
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
  have V0 := V_pos l h
  have w₁ : 0 < √(g * (32 * ρ.V) : ℝ) := by positivity
  have w₂ : 0 < √(g * ρ.V : ℝ) := by positivity
  have ideal : (target ρ A c g o' (∑ i, w i + scale c (image A s))).map ix =
      lawQ (stacked A) (widths β.row) (Fintype.card (Fin g)) (cR (times c) (onScale ρ.D o')) (∑ j, w j + stacked A (times c *ᵥ ix s)) := by
    set T := Ladder.gaussAt √(g * (32 * ρ.V)) √(g * ρ.V) (fun j => -(shift c o').1 j / ρ.D, fun j => -(shift c o').2 j / ρ.D)
    have hT : T = indep₂ (fun j => gauss √(g * (32 * ρ.V)) (-(shift c o').1 j / ρ.D)) fun j => gauss √(g * ρ.V) (-(shift c o').2 j / ρ.D) := rfl
    have e : T.map ix = DG (fun k => √(Fintype.card (Fin g) : ℝ) * widths β.row k) (-cR (times c) (onScale ρ.D o')) := by
      rw [hT, gauss_ix w₁ w₂, cR_over, Fintype.card_fin, ← l.V]
      generalize shift c o' = z
      congr 1 <;> funext k <;> cases k
      exacts [sqrt_mul g0.le _, sqrt_mul g0.le _, neg_div (ρ.D : ℝ) (z.1 _), neg_div (ρ.D : ℝ) (z.2 _)]
    have nz (y : Pair) : T y ≠ 0 := by
      rw [hT, indep₂_apply]
      exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (gauss_pos w₁.ne' _ _).ne') (prod_ne_zero_iff.2 fun _ _ => (gauss_pos w₂.ne' _ _).ne')
    rw [lawQ, ← e, ← coset_ix nz, times_ix, stacked_ix, shift, image_scale]
    rfl
  have half := sharpSum _ _ (Fin g) (stacked A) (widths β.row) (reserve β.row) εs β.row.B _ (a + 1) (rule β.row) (env h.toShape) X (times c)
    (fun j => onScale ρ.D (r j)) (ix s) (onScale ρ.D o') θ w (stacked_surjective A) (widths_pos v) (reserve_pos v)
    (reserve_lt v) εs_le.1 εs_le.2 (good' h hA) h.B_mem.1 (by linarith) (by rwa [Fintype.card_fin]) h.p_pos
    ((CorrelatedParts.Tables.D0_mem h).2.trans (by norm_num))
    (by rw [reserve_sq v, Fintype.card_fin]; exact main) (by rw [Fintype.card_fin]; exact tails)
    (fun j => by rw [cR_over]; exact short' l h (hr j) hc)
    (by
      funext k
      have := congrFun (congrArg ix so) k
      rw [map_sum, map_add, map_nsmul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at this
      simp only [Finset.sum_apply, onScale, ← sum_div]
      rw [← Int.cast_sum, this]; push_cast; field_simp)
    (fun j => by rw [cR_over]; exact near_rough l h _)
  rw [reserve_sq v, Fintype.card_fin] at half
  push_cast at xi
  obtain ⟨up, lo⟩ := lawP_near (η := 1 / 2 ^ 62) (by positivity) (ψ' := rule β.row) (fun x => (halves l h x).1) (fun x => (halves l h x).2.1)
    (stacked A) (widths β.row) (θ := θ) (fun i z => (near_rough l h _).1 z) w (times c *ᵥ ix s)
  have pw : ENNReal.ofReal ((1 + 1 / 2 ^ 62) ^ Fintype.card (Fin g)) ≤ .ofReal (1 + 1 / 2 ^ 57) := by
    rw [Fintype.card_fin]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_right₀ (by norm_num) g17).trans (by norm_num))
  rw [renyi_ix a (by linarith) ix.toEquiv, show ⇑ix.toEquiv = ix from rfl, real, ideal, SR, ← renyi_eq_sum]
  have aa : (a : ℝ) ^ 2 * (1 / 2 ^ 57) ≤ 1 / 2 ^ 41 := by nlinarith
  refine (joined (by linarith) (by positivity) (aa.trans (by norm_num)) (fun z => (up z).trans (mul_le_mul_left pw _))
    (fun z => (lo z).trans (mul_le_mul_left pw _)) ((renyi_eq_sum ..).trans_le ?_)).trans (mul_le_mul_left (add_le_add_right (ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ (by positivity) aa 2).trans (by norm_num))) _) _)
  rw [Fintype.card_fin]
  exact half.trans (add_le_add_right xi _)

/-- The numbers that a check reads for `g` honest signers: parts of cells, cuts of the tail and the bound on the main term. -/
structure Job where (g n1 n2 n3 k : ℕ) (ks : List ℕ) (L : ℕ)
/-- All counts of honest signers, at the order `a`, within `2^(-xi/100)`. -/
def orderOk (ρ : Row) (β : Base) (R w J n : ℕ) (jobs : List Job) (a xi x : ℕ) : Bool :=
  mainOk β w J n (jobs.map fun j => (j.g, j.L)) && jobs.all (fun j => tailOk β R (a + 1) j.g j.n1 j.n2 j.n3 j.k j.ks j.L x) &&
  decide (jobs.map (·.g) = List.range' (ρ.T - ρ.f) (ρ.f + 1) ∧ ρ.f + 2 ≤ ρ.T ∧ ρ.T ≤ 17 ∧ 2 ≤ a ∧ a ≤ 256 ∧ x ≤ 2 ^ 128 ∧
    (x + 2 ^ 47) ^ 100 * 2 ^ xi ≤ 2 ^ 12800)
set_option exponentiation.threshold 13000 in
theorem order {w' J n a xi x : ℕ} {jobs : List Job} (ok : orderOk ρ β R w' J n jobs a xi x = true) (hA : Good A) (hc : Filter (sampleInBall o)) :
    (∀ r w, KeyCheck ρ r → renyi a ((tested ρ A (sampleInBall o) r w).map (·.2)) (MomentMatching.coin (.ofReal (pr (full β tab).ψ))) ≤ 1 + 1 / 2 ^ 89) ∧
    ∀ g ∈ Icc (ρ.T - ρ.f) ρ.T, ∀ (r : Fin g → Pair) w s o', (∀ i, KeyCheck ρ (r i)) → ∑ i, r i = ρ.D • s + o' →
      renyi a (released ρ A (sampleInBall o) r w s) (target ρ A (sampleInBall o) g o' (∑ i, w i + scale (sampleInBall o) (image A s))) ≤
        1 + .ofReal (2 ^ (-(xi : ℝ) / 100)) := by
  simp only [orderOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hm, ht⟩, c, f2, T17, a2, a3, x1, x2⟩ := ok
  refine ⟨fun r w => bit l h hA hc a2 a3 w, fun g hg r w s o' hr so => ?_⟩
  obtain ⟨g1, g2⟩ := mem_Icc.1 hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (c ▸ List.mem_range'_1.2 ⟨g1, by omega⟩ : g ∈ jobs.map (·.g))
  refine (release l h hA hc hm (List.mem_map_of_mem (f := fun j : Job => (j.g, j.L)) hj) (ht j hj) a2 (by omega) (by omega) r w s o' hr so).trans ?_
  have x3 := (Nat.cast_le (α := ℝ)).2 x2
  have x4 := (Nat.cast_le (α := ℝ)).2 x1
  clear x2
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at x3 x4
  have e : ((x : ℝ) + 2 ^ 47) / 2 ^ 128 ≤ 2 ^ (-(xi : ℝ) / 100) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (rpow_nonneg zero_le_two _) (n := 100) (by norm_num)).1 ?_
    rw [← rpow_natCast ((2 : ℝ) ^ _), ← rpow_mul zero_le_two, show -(xi : ℝ) / 100 * (100 : ℕ) = -(xi : ℝ) by push_cast; ring, rpow_neg zero_le_two,
      rpow_natCast, div_pow, ← pow_mul, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact x3
  rw [← ENNReal.ofReal_one]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (add_le_add_right e _))
  clear x3 e
  linarith
theorem rate_near {x : ℕ} (lo : (x - 1) * S1 ≤ 10 ^ 4 * β.plo) (hi : 10 ^ 4 * (β.phi + 2 ^ 32) ≤ (x + 1) * S1) (x1 : 1 ≤ x) :
    |pr (full β tab).ψ - x / 10 ^ 4| ≤ 1 / 10 ^ 4 := by
  obtain ⟨p1, p2⟩ := rate_mem l h
  have a := (Nat.cast_le (α := ℝ)).2 lo; have c := (Nat.cast_le (α := ℝ)).2 hi
  have e := h.plo; have f := h.phi
  push_cast [x1] at a c
  rw [RoomLocal.Tables.Proof.S1_cast] at *
  rw [abs_le]; constructor <;> linarith
end Refine.RampCore.Proof
