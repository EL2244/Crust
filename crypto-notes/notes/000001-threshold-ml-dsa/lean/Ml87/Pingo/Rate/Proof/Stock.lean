import Ml87.Pingo.Rate.Proof.Union
import Ml87.Pingo.Rate.Proof.Base.Common.Tools.SpectrumFive
import Ml87.Pingo.Rate.Proof.Base.Common.Tools.SpectrumTwo
import Ml87.Pingo.Proof.Base.Common.Ladder.ConvolveSpec
-- After `Pingo.Rate.Proof.Stock`.
/-! # Rests that are weighted sums of stock keys

Where the exponents have a nonnegative sum, each uniform coefficient is swapped for a Gaussian of its variance. The other terms read the tilt bound of the uniform values. -/
noncomputable section
namespace Ml87.Pingo.Rate
open Finset Real Function _root_.Pingo Common Common.Subgaussian Coin Game.Ramp Ml87.Pingo.Proof
open Common.Spectrum hiding stat_mul
open JointTest hiding Ends
open _root_.Pingo.Rate
open scoped ENNReal

theorem map_places (p : PMF ℤ) (f : ℤ → ℝ) : (indep₂ (fun _ => p) fun _ => p).map (fun x c => f (coeffAt c x)) =
    Subgaussian.pi fun _ : Place => p.map f := PMF.ext fun y => by
  have e (x : Place → ℝ) : ind (x = y) = ∏ c, ind (x c = y c) := by
    classical simp only [ind, Fintype.prod_ite_zero, prod_const_one, funext_iff]
  rw [← mean_ind_eq, mean_map, pi_apply]
  simp only [e]
  rw [mean_places p p fun c z => ind (f z = y c)]
  exact prod_congr rfl fun c _ => by rw [← mean_ind_eq, mean_map, byPart, ite_self]

theorem sum_byPart (F : ℝ → ℝ) (a b : ℝ) : ∑ c, F (byPart a b c) = 1792 * F a + 2048 * F b := by
  have e (p : Fin 15) : ∑ t, F (byPart a b (p, t)) = 256 * if p.val < 7 then F a else F b := by
    rw [← apply_ite F]
    show ∑ _t : Fin 256, F (if p.val < 7 then a else b) = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Fintype.sum_prod_type, sum_congr rfl fun p _ => e p]
  simp [Fin.sum_univ_succ]; ring

variable {ι : Type} [Fintype ι] {r : Row × ℕ}
/-- The sharp bound, for any weights. -/
theorem stock_up (hw : Wide r) (w : ι → ℝ) {k μ : ℝ} (k0 : 0 < k) (μ0 : 0 ≤ μ) (few : Fintype.card ι ≤ 2 ^ 20)
    (hμ : ∀ c, 2 * (128 * (μ * k) / byPart (variance r false : ℝ) (variance r true) c) * ((∑ u, w u ^ 2) * 2) ≤ 1) :
    MgfUp (indep fun _ : ι => Stock.key) (fun x j => k * spectrum r (fun p t => ∑ u, w u * coeffAt (p, t) (x u)) j)
      (k * (256 * ((∑ u, w u ^ 2) * 2) / variance r false)) (k * (256 * ((∑ u, w u ^ 2) * 2) / variance r true)) μ
      (.ofReal (1000001 / 1000000)) := by
  classical
  intro l hl up
  have s3 : √9 ^ 2 = 9 := sq_sqrt (by norm_num)
  have v : ∑ u, (w u / √9) ^ 2 = (∑ u, w u ^ 2) / 9 := by simp only [div_pow, s3, sum_div]
  have b (c : Place) : byPart ((18 : ℕ) : ℝ) (18 : ℕ) c = 18 := by simp [byPart]
  have V (c : Place) : 0 < byPart (variance r false : ℝ) (variance r true) c := by unfold byPart; split_ifs <;> exact var_pos hw _
  have tilt := tilt_wide (fun u => w u / √9) (x := (18, 18)) (by norm_num) (by norm_num) 0
    (μ := fun c => 128 * (μ * k) / byPart (variance r false : ℝ) (variance r true) c) fun c =>
      ⟨by have := V c; positivity, by rw [v, b]; linarith [hμ c]⟩
  simp only [v, b, Pi.zero_apply, zero_add, sub_zero] at tilt
  have gauss := mgf_of_tilt hw (v₁ := (∑ u, w u ^ 2) * 2) (v₂ := (∑ u, w u ^ 2) * 2) k0 μ0 (by positivity) (by positivity)
    ((congrArg (fun m => Tilt _ _ m _ _) (funext fun c => by rw [byPart, ite_self]; ring)).mp tilt) l hl
  set σ := fun p : Fin 15 => if p.val < 7 then √(variance r false : ℝ) else √(variance r true)
  let G : (ι → Place → ℝ) → ℝ≥0∞ := fun x => .ofReal (exp (∑ j, l j * (k * energy σ (fun c => ∑ u, w u * x u c) j)))
  set κ := ENNReal.ofReal ((1 + Gauss.delta 3) / (1 - Gauss.delta 3))
  have swap := swap_all (P := fun _ : ι => Subgaussian.pi fun _ : Place => (interval (-2) 4).map (fun z : ℤ => (z : ℝ)))
    (Q := fun _ => Subgaussian.pi fun _ : Place => (Common.gauss √18).map (fun z : ℤ => z / √9)) (g := G) (C := (κ ^ 2) ^ Fintype.card Place)
    fun u x => swap_all fun c y => by
      obtain ⟨β, γ, h⟩ := energy_update σ (fun c => ∑ u', w u' * update x u y u' c) c
      set r0 := ∑ u' ∈ univ.erase u, w u' * x u' c
      have e (t : ℝ) : (fun c' => ∑ u', w u' * update x u (update y c t) u' c') =
          update (fun c => ∑ u', w u' * update x u y u' c) c (w u * t + r0) := funext fun c' => by
        rcases eq_or_ne c' c with rfl | n
        · rw [update_self, ← add_sum_erase _ _ (mem_univ u), update_self, update_self, sum_congr rfl fun u' hu => by
            rw [update_of_ne (ne_of_mem_erase hu)]]
        · rw [update_of_ne n]
          refine sum_congr rfl fun u' _ => ?_
          rcases eq_or_ne u' u with rfl | n'
          · rw [update_self, update_self, update_of_ne n]
          · rw [update_of_ne n', update_of_ne n']
      have q (t : ℝ) : G (update x u (update y c t)) = .ofReal (exp ((∑ j, l j) * (k * w u ^ 2 / σ c.1 ^ 2) * t ^ 2 +
          (∑ j, l j * (k * (2 * w u * r0 / σ c.1 ^ 2 + w u * β j))) * t + ∑ j, l j * (k * (r0 ^ 2 / σ c.1 ^ 2 + r0 * β j + γ j)))) := by
        simp only [G, e, h, sum_mul, ← sum_add_distrib]
        congr 2
        exact sum_congr rfl fun j _ => by ring
      simp only [mean_map, q]
      exact five_le (by positivity) _ _
  rw [← map_places, ← map_places, pi_map, pi_map, mean_map, mean_map, ← Ladder.key_eq, ← indep_eq, ← indep_eq] at swap
  simp only [G, σ, energy_eq hw, ← mul_div_assoc] at swap
  simp only [div_mul_eq_mul_div, id_map'] at gauss
  refine swap.trans ((mul_le_mul_right gauss _).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_left (le_trans (mul_le_mul_left (pow_le_pow_left' (pow_le_pow_left' (pow_le_pow_left'
    (show κ ≤ .ofReal (1 + Gauss.delta 3) ^ 3 from ?_) _) _) _) _) ?_) _
  · have d0 := Gauss.delta_nonneg 3
    have d1 : Gauss.delta 3 ≤ 1 / 2 := Gauss.delta_three_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
      (show (-255.2 : ℝ) ≤ -1 by norm_num)).trans_eq (by rw [rpow_neg_one, one_div]))
    rw [← ENNReal.ofReal_pow (by linarith)]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith)).2 ?_)
    nlinarith [mul_nonneg (mul_nonneg d0 (show 0 ≤ 1 + Gauss.delta 3 by linarith))
      (show 0 ≤ 1 - Gauss.delta 3 - Gauss.delta 3 ^ 2 by nlinarith)]
  · simp only [← pow_mul, ← pow_add]
    exact smooth (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)

/-- The tilt bound, for any weights of size at most 1. -/
theorem stock_tilt (w : ι → ℝ) (hw : ∀ u, w u ^ 2 ≤ 1) {μ m : Place → ℝ} (hμ : ∀ c, 0 ≤ μ c ∧ μ c ≤ m c ∧ m c ≤ 1 / 30) :
    Tilt (indep fun _ : ι => Stock.key) (fun x c => ∑ u, w u * coeffAt c (x u)) (fun c => (∑ u, w u ^ 2) * fiveVar (m c)) μ
      (.ofReal (exp (∑ c, 6 * (μ c * m c) * ∑ u, w u ^ 2))) := by
  have := Tilt.sum (P := fun _ : ι => Stock.key) (φ := fun u y c => w u * coeffAt c y) (v := fun u c => w u ^ 2 * fiveVar (m c))
    (μ := μ) (C := fun u => ∏ c, .ofReal (exp (6 * (μ c * m c) * w u ^ 2))) (fun u c => by
      have : 0 < 1 - 27 / 10 * m c := by linarith [(hμ c).2.2]
      unfold fiveVar; positivity) (fun u μ' h => by
      rw [Ladder.key_eq]
      refine tilt_pair (f := fun z => w u * z) fun c => ?_
      rw [byPart, ite_self]
      exact tiltAt_five (h c).1 (h c).2 (hμ c).2.1 (hw u) (hμ c).2.2) univ μ fun c => ⟨(hμ c).1, le_rfl⟩
  rw [indep_eq]
  convert this using 1
  · funext y i; rw [Finset.sum_apply]
  · funext i; rw [Finset.sum_apply, sum_mul]
  · simp only [mul_sum]; rw [sum_comm]; simp only [ofReal_exp_sum]

/-- A certificate for all rests whose squared weights sum to a value from `lo` to `hi`. -/
structure Pack where (lo hi μ q : ℚ) (S : Shell) (last : ℚ × ℚ) (θ M' ε ε' : ℚ) (C : ℕ)
namespace Pack
variable (c : Pack) (r : Row × ℕ)
/-- The largest tilt on a coefficient. -/
def tilt (p : Bool) : ℚ := c.μ / (4 * c.lo) * (variance r true / variance r p)
def plan (s : ℚ) : Plan := ⟨60, 549 / 10, c.q, variance r true / (512 * s) * (2⁻¹ ^ 20 * (1 - reserveQ r)), variance r true / variance r false, 1, c.μ⟩
def check : Bool := (c.plan r c.lo).checkTwo c.S c.last (variance r true / variance r false * (fiveVar (c.tilt r false) / 2)) (fiveVar (c.tilt r true) / 2) c.θ c.M' c.ε c.ε' &&
  decide (0 < c.lo ∧ 0 ≤ c.μ ∧ c.μ ≤ 1 ∧ variance r true ≤ variance r false ∧ c.μ / (4 * c.lo) ≤ 1 / 30 ∧ reserveQ r ≤ 1 / 2 ∧ 0 ≤ c.ε ∧ 0 ≤ c.ε' ∧
    c.q * 6051200 ^ 2 ≤ variance r true / (512 * c.hi) * (r.1.Bt - 1262) ^ 2 * (1 - reserveQ r) ∧
    unit ≤ c.C * expLo (-(6 * c.lo * (1792 * c.tilt r false ^ 2 + 2048 * c.tilt r true ^ 2))))
def total : ℚ := 1000001 / 1000000 * c.ε + c.C * c.ε'
end Pack
theorem lower_floor {p : Plan} {f : ℚ} {S last a' b' θ M' ε ε'} (h : p.checkTwo S last a' b' θ M' ε ε' = true) (hf : f ≤ p.f) :
    Plan.checkTwo { p with f := f } S last a' b' θ M' ε ε' = true := by
  simp only [Plan.checkTwo, Plan.inner, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨a1, a2, a3, a4, a5⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := h
  exact ⟨⟨⟨⟨⟨⟨a1, a2, a3, a4.trans (mul_le_mul_of_nonneg_left (by linarith) a3), a5⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩

/-- One rest fails the ideal check with a small chance. -/
theorem rest_fails (hw : Wide r) {c : Pack} (hc : c.check r = true) (w : ι → ℚ) (one : ∀ u, w u ^ 2 ≤ 1) (few : Fintype.card ι ≤ 2 ^ 20)
    (lo : c.lo ≤ ∑ u, w u ^ 2) (hi : ∑ u, w u ^ 2 ≤ c.hi) :
    mean (indep fun _ : ι => Stock.key) (fun s => ind ¬ Ideal r fun p t => ∑ u, (w u : ℝ) * coeffAt (p, t) (s u)) ≤ .ofReal c.total := by
  simp only [Pack.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨plan, l0, μ0, μ1, vv, tl, ω, ε0, ε1, lev, big⟩ := hc
  have up {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := Rat.cast_le.2 h
  have cast : ∑ u, (w u : ℝ) ^ 2 = (∑ u, w u ^ 2 : ℚ) := by push_cast; rfl
  generalize ∑ u, w u ^ 2 = s at lo hi cast
  have s0 : 0 < s := l0.trans_le lo
  have q1 : (0 : ℚ) < variance r false := by exact_mod_cast variance_pos hw false
  have q2 : (0 : ℚ) < variance r true := by exact_mod_cast variance_pos hw true
  have V1 := var_pos hw false
  have V2 := var_pos hw true
  have vv' : (variance r true : ℝ) ≤ variance r false := by exact_mod_cast vv
  set k : ℚ := variance r true / (512 * s) with hk
  have k0 : 0 < k := by positivity
  have s0' : (0 : ℝ) < s := by exact_mod_cast s0
  have l0' : (0 : ℝ) < c.lo := by exact_mod_cast l0
  have μ0' : (0 : ℝ) ≤ c.μ := by exact_mod_cast μ0
  have μ1' : (c.μ : ℝ) ≤ 1 := by exact_mod_cast μ1
  have ek : (k : ℝ) = variance r true / (512 * s) := by rw [hk]; push_cast; rfl
  have μ (x : Place) : 128 * ((c.μ : ℝ) * k) / byPart (variance r false : ℝ) (variance r true) x =
      c.lo / s * byPart (c.tilt r false : ℝ) (c.tilt r true) x := by
    rw [ek]; unfold byPart Pack.tilt; split_ifs <;> push_cast <;> field_simp <;> ring
  have t (x : Place) : 0 ≤ byPart (c.tilt r false : ℝ) (c.tilt r true) x ∧ byPart (c.tilt r false : ℝ) (c.tilt r true) x ≤ c.μ / (4 * c.lo) := by
    have one (p) : (0 : ℝ) ≤ c.tilt r p ∧ (c.tilt r p : ℝ) ≤ c.μ / (4 * c.lo) := by
      have := var_pos hw p
      unfold Pack.tilt; push_cast
      exact ⟨by positivity, mul_le_of_le_one_right (by positivity) ((div_le_one this).2 (by cases p; exacts [vv', le_rfl]))⟩
    unfold byPart; split_ifs <;> exact one _
  have ls : (c.lo : ℝ) / s ≤ 1 := (div_le_one s0').2 (up lo)
  have tl' : (c.μ : ℝ) / (4 * c.lo) ≤ 1 / 30 := by simpa using up tl
  have sharp := stock_up hw (fun u => (w u : ℝ)) (k := k) (μ := c.μ) (by exact_mod_cast k0) μ0' few fun x => by
    rw [μ, cast]
    refine (show _ = 4 * c.lo * byPart (c.tilt r false : ℝ) (c.tilt r true) x by field_simp; ring).trans_le ?_
    exact (mul_le_mul_of_nonneg_left (t x).2 (by positivity)).trans (by rw [mul_div_cancel₀ _ (by positivity)]; exact μ1')
  have tilt := stock_tilt (fun u => (w u : ℝ)) (fun u => by exact_mod_cast one u) (μ := fun x => c.lo / s * byPart (c.tilt r false : ℝ) (c.tilt r true) x)
    (m := byPart (c.tilt r false : ℝ) (c.tilt r true)) fun x =>
      ⟨mul_nonneg (by positivity) (t x).1, mul_le_of_le_one_left (t x).1 ls, (t x).2.trans tl'⟩
  rw [cast] at sharp tilt
  have e1 : (fun x => (s : ℝ) * fiveVar (byPart (c.tilt r false : ℝ) (c.tilt r true) x)) =
      byPart ((s : ℝ) * fiveVar (c.tilt r false : ℝ)) (s * fiveVar (c.tilt r true : ℝ)) := funext fun x => by unfold byPart; split_ifs <;> rfl
  have e2 : exp (∑ x, 6 * (c.lo / s * byPart (c.tilt r false : ℝ) (c.tilt r true) x * byPart (c.tilt r false : ℝ) (c.tilt r true) x) * s) ≤ c.C := by
    rw [sum_byPart fun m => 6 * (c.lo / s * m * m) * s]
    have b := ((Nat.cast_le (α := ℝ)).2 big).trans ((Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left (expLo_le _) (Nat.cast_nonneg _)))
    push_cast at b
    rw [← mul_assoc, le_mul_iff_one_le_left unit_pos, exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)] at b
    refine le_of_eq_of_le (congrArg exp ?_) b
    field_simp
  replace tilt := tilt.mono (ENNReal.ofReal_le_ofReal e2)
  rw [e1, ← funext μ] at tilt
  have f0 (p) : (0 : ℝ) ≤ s * fiveVar (c.tilt r p : ℝ) := by
    have := (t (if p then (7, 0) else (0, 0))).2.trans tl'
    have : 0 < 1 - 27 / 10 * (c.tilt r p : ℝ) := by cases p <;> simp [byPart] at this ⊢ <;> linarith
    unfold fiveVar; positivity
  have weak := mgf_of_tilt hw (by exact_mod_cast k0) μ0' (f0 false) (f0 true) tilt
  have ω1 : 0 ≤ 1 - reserveQ r := by linarith
  have tail := Plan.tail_two (s := fun (x : ι → Pair) j => k * spectrum r (fun p t => ∑ u, (w u : ℝ) * coeffAt (p, t) (x u)) j)
    (by convert sharp using 1 <;> simp only [Pack.plan, ek] <;> push_cast <;> field_simp <;> ring)
    (by convert weak using 1 <;> simp only [Pack.plan, ek, fiveVar] <;> push_cast <;> field_simp <;> ring)
    (fun x _ j => mul_nonneg (by exact_mod_cast k0.le) (spectrum_nonneg hw _ j))
    (lower_floor (f := k * (2⁻¹ ^ 20 * (1 - reserveQ r))) plan (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left q2.le (mul_pos (by norm_num) l0) (by linarith)) (mul_nonneg (by norm_num) ω1)))
  rw [Pack.total, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  refine le_trans (mean_mono _ fun d _ => ind_mono fun n => level_lt hw k0 (lev.trans ?_) n) (tail.trans_eq (by norm_num))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left q2.le (mul_pos (by norm_num) s0) (by linarith)) (sq_nonneg _)) ω1

open Classical in
/-- The union over the rests of a list, named by `J`. -/
theorem list_rate [Nonempty Scores.KeptWords] (row : r ∈ rows) {H : Finset (Finset (Fin r.1.N))} {c : Pack} (hc : c.check r = true) {J : Type} [Fintype J]
    (w : J → Finset (Fin r.1.N) → ℚ) (few : #H ≤ 2 ^ 20) (size : ∀ j, c.lo ≤ ∑ u ∈ H, w j u ^ 2 ∧ ∑ u ∈ H, w j u ^ 2 ≤ c.hi)
    (grid : ∀ j, ∀ u ∈ H, w j u = 0 ∨ w j u = 1 ∨ w j u = 1 / 2 ∨ w j u = 1 / 3)
    (cover : ∀ A : Finset (Fin r.1.N), #A = r.1.active → (∀ u ∈ H, (A ∩ u).Nonempty) → ∀ i ∈ A, ∃ j, ∀ u ∈ H, (if i ∈ u then 1 / #(A ∩ u) else 0 : ℚ) = w j u)
    {n : ℕ} (count : Fintype.card J ≤ n) {R : ℚ} (hR : 0 ≤ R ∧ 1 ≤ (1 - n * c.total) * R) {R' : ℝ} (eR : R = R') :
    Passing (Γ := design r.1 r.2 Unit) (fun A => ∀ u ∈ H, (A.1 ∩ u).Nonempty) (Pieces.deal ⟨H, (·.1), rule r 6⟩) R' := by
  subst eR
  set K : Pieces r.1.N := ⟨H, (·.1), rule r 6⟩
  set E := ListedPass (Γ := design r.1 r.2 Unit) fun A => ∀ u ∈ H, (A.1 ∩ u).Nonempty
  have hw := (rows_wide _ row).1
  have hc' := hc
  simp only [Pack.check, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨-, -, -, -, -, -, ω, ε0, ε1, -⟩ := hc'
  have t0 : (0 : ℝ) ≤ c.total := by exact_mod_cast (show 0 ≤ c.total by unfold Pack.total; positivity)
  have bad : mean K.deal (fun d => ind ¬ E d) ≤ .ofReal (n * c.total) := by
    rw [Pieces.deal, mean_map']
    refine le_trans (mean_mono _ fun s _ => (ind_mono fun no => ?_).trans (ind_exists_mem_le univ fun j : J =>
      ¬ Ideal r fun p t => ∑ u : H, (w j u : ℝ) * coeffAt (p, t) (s u))) ?_
    · by_contra! good
      refine no fun A hA i hi => ?_
      obtain ⟨j, hj⟩ := cover A.1 A.2 hA i hi
      have e : (K.part s i A.1).rest = fun p t => ∑ u : H, (w j u : ℝ) * coeffAt (p, t) (s u) := funext₂ fun p t => by
        simp only [Pieces.part]
        rw [sum_filter]
        refine sum_congr rfl fun u _ => ?_
        rw [← hj u.1 u.2]
        split_ifs <;> push_cast
        · rw [one_div_mul_eq_div]; rfl
        · rw [zero_mul]
      exact passes_of_ideal (x := (K.part s i A.1).rest) (η := 0) (D := 6) row ω (by norm_num)
        (fun p t => ⟨∑ u : H, ⌊6 * w j u⌋ * coeffAt (p, t) (s u), by
          rw [e, mul_sum, Int.cast_sum]
          refine sum_congr rfl fun u _ => ?_
          rcases grid j u.1 u.2 with h | h | h | h <;> rw [h] <;> norm_num <;> ring⟩)
        (fun p t => by rw [e]; simp) (by norm_num; linarith) (good j (mem_univ _)) (K.part s i A.1).share
    · rw [mean_sum, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      refine (sum_le_card_nsmul _ _ _ fun j _ => rest_fails hw hc (fun u : H => w j u) (fun u => ?_) (by rwa [Fintype.card_coe])
        ((size j).1.trans_eq (sum_coe_sort H fun u => w j u ^ 2).symm) ((sum_coe_sort H fun u => w j u ^ 2).trans_le (size j).2)).trans ?_
      · rcases grid j u.1 u.2 with h | h | h | h <;> rw [h] <;> norm_num
      · rw [nsmul_eq_mul]; exact mul_le_mul_left (Nat.cast_le.2 count) _
  have one : mean K.deal (fun d => ind (E d)) + mean K.deal (fun d => ind ¬ E d) = 1 := by
    rw [← mean_add]; simp only [ind_add_ind_not, mean_const]
  have a := congrArg ENNReal.toReal one
  replace a := ((ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)).symm.trans a).trans ENNReal.toReal_one
  replace a := (congrArg (fun x : ℝ≥0∞ => x.toReal + _) (mean_ind ..)).symm.trans a
  have b := ENNReal.toReal_le_of_le_ofReal (by positivity) bad
  have l := (Rat.cast_le (K := ℝ)).2 hR.2
  push_cast at l
  exact l.trans (mul_le_mul_of_nonneg_right ((sub_le_sub_left b 1).trans_eq (eq_sub_of_add_eq a).symm) (by exact_mod_cast hR.1))

theorem listLinked : ListLinked := by
  intro r row H s A i few K
  set x := (K.part s i A).rest with hx
  have grid : ∀ j t, ∃ n : ℤ, ((6 : ℤ) : ℝ) * x j t = n := fun j t => by
    classical
    refine ⟨∑ u : H with i ∈ u.1, (6 / (#(A ∩ u.1) : ℤ)) * Pieces.coeff (s u) j t, ?_⟩
    simp only [hx, Pieces.part, K, mul_sum, Int.cast_sum]
    refine sum_congr (by congr) fun u _ => ?_
    have := few u.1 u.2
    generalize #(A ∩ u.1) = n at this
    interval_cases n <;> push_cast <;> norm_num <;> ring
  have e : (fun j t => ((_root_.round (((6 : ℤ) : ℝ) * x j t) : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) = x := funext₂ fun j t => by
    obtain ⟨n, hn⟩ := grid j t
    rw [hn, round_intCast, ← hn, mul_div_cancel_left₀ _ (by norm_num)]
  have h := (shaped_holds _ row (fun j t => _root_.round (((6 : ℤ) : ℝ) * x j t)) 6 (K.part s i A).share (by norm_num)).1
  rw [e] at h
  exact h.symm
theorem listRated_of [Nonempty Scores.KeptWords] (pieces : OnPieces) (row : r ∈ rows) {H : Finset (Finset (Fin r.1.N))} (hides : Lists.Hides r.1.f H) {R : ℝ}
    (rate : Passing (Γ := design r.1 r.2 Unit) (fun A => ∀ u ∈ H, (A.1 ∩ u).Nonempty) (Pieces.deal ⟨H, (·.1), rule r 6⟩) R) :
    ListRated r H R := by
  intro _ K listed
  refine ⟨rate, fun C few => ?_⟩
  intro o
  refine ⟨?_, fun x apart => rated_of (pieces r.1 r.2 K C listed x row few (fun v A hA => hA v.1 v.2) apart) rate fun B => ?_⟩
  · obtain ⟨u, hu, apart⟩ := hides C few
    exact ⟨⟨u, hu⟩, apart⟩
  · have e := (JointTest.Proof.ends _ B).1 (K.deal.map fun d => (o.seen d.1, d.2))
    rw [pieces_same K C x apart, PMF.map_comp] at e
    exact ENNReal.toReal_nonneg.trans e
end Ml87.Pingo.Rate
