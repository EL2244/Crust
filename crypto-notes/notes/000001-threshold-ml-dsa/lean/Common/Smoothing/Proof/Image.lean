import Common.Smoothing.Statement
import Common.Smoothing.Proof.Kernel
import Common.Smoothing.Proof.Law
import Common.Smoothing.Proof.Compute
import Common.Tools.GaussVec
/-! # From coset sums to the distribution of `image A` -/
noncomputable section
namespace Common.Smoothing
open Real Finset Matrix
open scoped ENNReal

/-- A pair of flat vectors as one function on `Ix`. -/
def join {S : Type} : Vec 5 S × Vec 6 S ≃ (Ix → S) :=
  ((finProdFinEquiv.symm.arrowCongr (.refl S)).prodCongr (finProdFinEquiv.symm.arrowCongr (.refl S))).trans
    (Equiv.sumArrowEquivProdArrow _ _ S).symm
theorem join_inl {S : Type} (x : Vec 5 S × Vec 6 S) (p) : join x (.inl p) = x.1 (finProdFinEquiv p) := rfl
theorem join_inr {S : Type} (x : Vec 5 S × Vec 6 S) (p) : join x (.inr p) = x.2 (finProdFinEquiv p) := rfl

theorem barA_join (A : Mat) (x : Pair) (p : Fin 6 × Fin 256) :
    (barA A *ᵥ red (join x)) p = image A x (finProdFinEquiv p) := by
  obtain ⟨k, i⟩ := p
  rw [barA_mulVec]
  simp only [image, Mat.app, Pi.add_apply, Finset.sum_apply, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  simp only [rmul, ringMul, Matrix.mulVec, dotProduct, nega, red, modq, join_inl, join_inr]

theorem gauss_eq_N {s : ℝ} (hs : 0 < s) (u : ℝ) (x : ℤ) :
    gauss s u x = .ofReal (N (s ^ 2) (x - u) / ∑' n : ℤ, N (s ^ 2) (n - u)) := by
  have : 0 < √(2 * π * s ^ 2) := by positivity
  rw [Gauss.gauss_apply hs.ne']
  simp only [N, tsum_div_const]
  rw [div_div_div_cancel_right₀ this.ne']
  rfl

theorem joined_apply {w : Vec 5 ℝ × Vec 6 ℝ} (hw : ∀ i, 0 < join w i) (u : Vec 5 ℝ × Vec 6 ℝ) (x : Ix → ℤ) :
    ((indep₂ (fun i => gauss (w.1 i) (u.1 i)) fun i => gauss (w.2 i) (u.2 i)).map join) x =
      .ofReal (wt (fun i => join w i ^ 2) (join u) x / ∑' y, wt (fun i => join w i ^ 2) (join u) y) := by
  obtain ⟨x, rfl⟩ := join.surjective x
  have e : ∑' y, wt (fun i => join w i ^ 2) (join u) y = ∏ i, ∑' n : ℤ, N (join w i ^ 2) (n - join u i) :=
    (hasSum_pi_prod (g := fun i n => N (join w i ^ 2) ((n : ℝ) - join u i)) (fun _ _ => cs_N_nonneg _ _)
      fun i => summable_N (pow_pos (hw i) 2) _).tsum_eq
  rw [PMF.map_apply, tsum_eq_single x (by intro y hy; exact if_neg fun h => hy (join.injective h).symm), if_pos rfl, e, wt,
    ← prod_div_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ =>
      div_nonneg (cs_N_nonneg _ _) (tsum_nonneg fun _ => cs_N_nonneg _ _), Gauss.indep₂_apply, Fintype.prod_sum_type,
    ← finProdFinEquiv.prod_comp, ← finProdFinEquiv.prod_comp]
  exact congrArg₂ (· * ·) (prod_congr rfl fun p _ => gauss_eq_N (hw (.inl p)) _ _)
    (prod_congr rfl fun p _ => gauss_eq_N (hw (.inr p)) _ _)

theorem unif_vec (t : Vec 6 Fq) : unif (Vec 6 Fq) t = .ofReal ((q : ℝ) ^ 1536)⁻¹ := by
  have key : ∀ n (t : Fin n → Fq), unif (Fin n → Fq) t = .ofReal ((q : ℝ) ^ n)⁻¹ := fun n t => by
    rw [unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num [q]) _), ← Nat.cast_pow, ENNReal.ofReal_natCast]
  exact key (6 * 256) t

theorem density_eq_N {s : ℝ} (hs : 0 < s) (t : ℝ) : density s t = N (s ^ 2) t := by
  rw [density, N, mul_comm (2 * π), sqrt_mul (sq_nonneg s), sqrt_sq hs.le]
theorem cosetMass_eq (A : Mat) {w : Vec 5 ℝ × Vec 6 ℝ} (hw : ∀ i, 0 < join w i) (u : Vec 5 ℝ × Vec 6 ℝ) (t : Vec 6 Fq) :
    cosetMass A w u t = cosetSum (barA A) (fun i => join w i ^ 2) (join u) fun c => t (finProdFinEquiv c) := by
  unfold cosetMass cosetSum
  rw [← (join (S := ℤ)).tsum_eq]
  refine tsum_congr fun x => ?_
  have e : image A x = t ↔ barA A *ᵥ red (join x) = fun c => t (finProdFinEquiv c) :=
    ⟨fun h => funext fun c => by rw [barA_join, h], fun h => funext fun c => by
      obtain ⟨c, rfl⟩ := finProdFinEquiv.surjective c
      rw [← barA_join, h]⟩
  by_cases h : image A x = t
  · rw [if_pos h, if_pos (e.1 h), Fintype.prod_sum_type, ← finProdFinEquiv.prod_comp, ← finProdFinEquiv.prod_comp]
    exact congrArg₂ (· * ·) (prod_congr rfl fun p _ => density_eq_N (hw (.inl p)) _)
      (prod_congr rfl fun p _ => density_eq_N (hw (.inr p)) _)
  · rw [if_neg h, if_neg fun g => h (e.2 g)]
theorem join_pos {s1 s2 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) {w : Vec 5 ℝ × Vec 6 ℝ} (a1 : ∀ i, s1 ≤ w.1 i) (a2 : ∀ i, s2 ≤ w.2 i) :
    ∀ i, 0 < join w i := by rintro (i | i); exacts [h1.trans_le (a1 _), h2.trans_le (a2 _)]
theorem blocks_le {s1 s2 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) {w : Vec 5 ℝ × Vec 6 ℝ} (a1 : ∀ i, s1 ≤ w.1 i) (a2 : ∀ i, s2 ≤ w.2 i) :
    ∀ i, blocks (s1 ^ 2) (s2 ^ 2) i ≤ join w i ^ 2 := by
  rintro (i | i); exacts [pow_le_pow_left₀ h1.le (a1 _) 2, pow_le_pow_left₀ h2.le (a2 _) 2]
theorem even_of_eps {A : Mat} {ε s1 s2 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (hε : epsA A (s1 ^ 2) (s2 ^ 2) ≤ ε) :
    Even ε s1 s2 A := fun w u a1 a2 t => by
  rw [cosetMass_eq A (join_pos h1 h2 a1 a2)]
  exact smooth_pointwise A (by positivity) (by positivity) hε _ (blocks_le h1 h2 a1 a2) _ _
theorem Good.even {A : Mat} {s1 s2 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (h : Good (s1 ^ 2) (s2 ^ 2) A) :
    Even (1 / 2 ^ 240) s1 s2 A := fun w u a1 a2 t => by
  rw [cosetMass_eq A (join_pos h1 h2 a1 a2)]
  exact h _ (blocks_le h1 h2 a1 a2) _ _

/-- Even cosets give the bound on the ratio. -/
theorem even_smooths : Implies := by
  intro ε s1 s2 A h1 h2 hε1 ev w u a1 a2 p
  have hw := join_pos h1 h2 a1 a2
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (ev w u a1 a2 0)
  have all (c : Fin 6 × Fin 256 → Fq) : |(q : ℝ) ^ Fintype.card (Fin 6 × Fin 256) *
      cosetSum (barA A) (fun i => join w i ^ 2) (join u) c - 1| ≤ ε := by
    have := ev w u a1 a2 fun i => c (finProdFinEquiv.symm i)
    rw [cosetMass_eq A hw] at this
    simpa only [card_rows, Equiv.symm_apply_apply] using this
  have hK : (0 : ℝ) < (q : ℝ) ^ 1536 := pow_pos (by norm_num [q]) _
  have hr : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) (by linarith)
  have mass : ∀ t, ∃ r : ℝ, p t = .ofReal r ∧ (1 - ε) / (1 + ε) ≤ (q : ℝ) ^ 1536 * r ∧
      (q : ℝ) ^ 1536 * r ≤ (1 + ε) / (1 - ε) := fun t => by
    refine ⟨_, ?_, card_rows ▸ coset_law (barA A) _ (join u) hε1 all fun c => t (finProdFinEquiv c)⟩
    rw [← map_apply_eq (barA A) (fun i => pow_pos (hw i) 2) _ _ (joined_apply hw u), ← mean_ind_eq, ← mean_ind_eq,
      mean_map, mean_map, mean_map]
    refine congrArg (mean _) (funext fun x => ind_congr ⟨fun h => funext fun c => ?_, fun h => funext fun c => ?_⟩)
    · rw [barA_join, h]
    · obtain ⟨c, rfl⟩ := finProdFinEquiv.surjective c
      rw [← barA_join, h]
  have hu := unif_vec
  generalize (q : ℝ) ^ 1536 = K at hK mass hu
  refine ⟨fun t => ?_, fun t => ?_⟩ <;> obtain ⟨r, e, lo, hi⟩ := mass t <;>
    rw [e, hu, ← ENNReal.ofReal_mul hr.le] <;> refine ENNReal.ofReal_le_ofReal ?_
  · rw [← div_eq_mul_inv, le_div_iff₀ hK]; linarith
  · rw [div_le_iff₀ (by linarith)] at lo
    rw [inv_le_iff_one_le_mul₀ hK, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div (by linarith)]
    linarith

theorem smooths_of_eps {A : Mat} {ε s1 s2 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (hε : epsA A (s1 ^ 2) (s2 ^ 2) ≤ ε)
    (hε1 : ε < 1) : Smooths ε s1 s2 A := even_smooths _ _ _ _ h1 h2 hε1 (even_of_eps h1 h2 hε)

open Classical in
theorem mean_le_of_count {α : Type} [Fintype α] [Nonempty α] {G : α → Prop} {a : ℝ}
    (h : (#{x | ¬ G x} : ℝ) / (Fintype.card α : ℝ) ≤ a) : mean (unif α) (fun x => ind ¬ G x) ≤ .ofReal a := by
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [mean_unif, ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, card_filter, Nat.cast_sum]
  refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
  by_cases hx : G x <;> simp [ind, hx]
theorem ofReal_half_pow (a : ℕ) : ENNReal.ofReal (1 / 2 ^ a) = 1 / 2 ^ a := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
open Classical in
theorem mostly_of_good {s1 s2 v1 v2 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (e1 : s1 ^ 2 = v1) (e2 : s2 ^ 2 = v2)
    (h : (#{A : Mat | ¬ Good v1 v2 A} : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / 2 ^ 200) : Mostly s1 s2 200 240 := by
  subst e1 e2
  exact (mean_ind_mono _ fun _ _ n g => n (g.even h1 h2)).trans ((mean_le_of_count h).trans_eq (ofReal_half_pow 200))

/-- Markov's inequality for a uniform value. -/
theorem markov_unif {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (G : α → Prop) {a b : ℝ}
    (hb : 0 < b) (hG : ∀ x, f x ≤ b → G x) (h : (∑ x, f x) / (Fintype.card α : ℝ) ≤ a * b) :
    mean (unif α) (fun x => ind ¬ G x) ≤ .ofReal a := by
  classical
  exact mean_le_of_count (markov_generic f h0 G hb hG h)

/-- A computed certificate at the exponent `a + b` proves `Mostly`. -/
theorem mostly_of_certified {s1 s2 : ℚ} {a b : ℕ} (h1 : 0 < s1) (h2 : 0 < s2)
    (h : certified (s1 ^ 2) (s2 ^ 2) (a + b) = true) : Mostly s1 s2 a b := by
  have r1 : (0 : ℝ) < s1 := by exact_mod_cast h1
  have r2 : (0 : ℝ) < s2 := by exact_mod_cast h2
  have hm := certified_sound (pow_pos h1 2) (pow_pos h2 2) h
  rw [Rat.cast_pow, Rat.cast_pow] at hm
  refine (markov_unif (fun A => epsA A (s1 ^ 2) (s2 ^ 2)) (fun A => epsA_nonneg A (by positivity) (by positivity)) _
    (a := 1 / 2 ^ a) (b := 1 / 2 ^ b) (by positivity) (fun A hA => even_of_eps r1 r2 hA)
    (((mean_eps_le (by positivity)).trans hm).trans_eq ?_)).trans_eq (ofReal_half_pow a)
  rw [div_mul_div_comm, one_mul, pow_add]

/-- Wider parts are smoothed too. -/
theorem Smooths.mono {ε s1 s2 t1 t2 : ℝ} {A : Mat} (h : Smooths ε s1 s2 A) (h1 : s1 ≤ t1) (h2 : s2 ≤ t2) :
    Smooths ε t1 t2 A := fun w u a b => h w u (fun i => h1.trans (a i)) fun i => h2.trans (b i)
theorem Even.mono {ε s1 s2 t1 t2 : ℝ} {A : Mat} (h : Even ε s1 s2 A) (h1 : s1 ≤ t1) (h2 : s2 ≤ t2) :
    Even ε t1 t2 A := fun w u a b => h w u (fun i => h1.trans (a i)) fun i => h2.trans (b i)
theorem Mostly.mono {s1 s2 t1 t2 : ℝ} {a b : ℕ} (h : Mostly s1 s2 a b) (h1 : s1 ≤ t1) (h2 : s2 ≤ t2) :
    Mostly t1 t2 a b := (mean_ind_mono _ fun _ _ n g => n (g.mono h1 h2)).trans h
/-- The centred case. -/
theorem Smooths.gauss₂ {ε s1 s2 t1 t2 : ℝ} {A : Mat} (h : Smooths ε s1 s2 A) (h1 : s1 ≤ t1) (h2 : s2 ≤ t2) :
    RatioLe (.ofReal ((1 + ε) / (1 - ε))) ((gauss₂ t1 t2).map (image A)) (unif _) ∧
      RatioLe (.ofReal ((1 + ε) / (1 - ε))) (unif _) ((gauss₂ t1 t2).map (image A)) :=
  h (fun _ => t1, fun _ => t2) 0 (fun _ => h1) fun _ => h2
open Classical in
/-- The bound in the form that counts matrices. -/
theorem good_of_certified (v1 v2 : ℚ) {r1 r2 : ℝ} (e1 : r1 = v1) (e2 : r2 = v2) (h1 : 0 < v1) (h2 : 0 < v2)
    (h : certified v1 v2 440 = true) : (#{A : Mat | ¬ Good r1 r2 A} : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / 2 ^ 200 := by
  subst e1 e2
  exact good_of_avg (by exact_mod_cast h1) (by exact_mod_cast h2) (certified_sound h1 h2 h)

end Common.Smoothing
