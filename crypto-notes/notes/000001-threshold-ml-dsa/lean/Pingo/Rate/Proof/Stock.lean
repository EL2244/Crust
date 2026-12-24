import Pingo.Rate.Proof.Union
import Common.Tools.SpectrumNine
import Common.Tools.SpectrumTwo
import Common.Ladder.Proof.Convolve

/-! # The row of stock pieces

Where the exponents have a nonnegative sum, each uniform coefficient is swapped for a Gaussian of its variance. The other terms read
the tilt bound of the uniform values. -/
noncomputable section
namespace Pingo.Rate
open Finset Real Function Common Common.Spectrum Common.Subgaussian Coin Squares Game.Ramp
open scoped ENNReal

theorem map_places (p : PMF ℤ) (f : ℤ → ℝ) : (indep₂ (fun _ => p) fun _ => p).map (fun x c => f (coeffAt c x)) =
    Subgaussian.pi fun _ : Place => p.map f := PMF.ext fun y => by
  have e (x : Place → ℝ) : ind (x = y) = ∏ c, ind (x c = y c) := by
    classical simp only [ind, Fintype.prod_ite_zero, prod_const_one, funext_iff]
  rw [← mean_ind_eq, mean_map, pi_apply]
  simp only [e]
  rw [mean_places p p fun c z => ind (f z = y c)]
  exact prod_congr rfl fun c _ => by rw [← mean_ind_eq, mean_map, byPart, ite_self]

variable {ι : Type} [Fintype ι] {r : Row}
/-- The sharp bound, for any weights. -/
theorem stock_up (hw : Wide r) (w : ι → ℝ) {k μ : ℝ} (k0 : 0 < k) (μ0 : 0 ≤ μ) (few : Fintype.card ι ≤ 2 ^ 20)
    (hμ : ∀ c, 2 * (128 * (μ * k) / byPart (variance r false : ℝ) (variance r true) c) * ((∑ u, w u ^ 2) * (20 / 3)) ≤ 1) :
    MgfUp (indep fun _ : ι => Stock.key) (fun x j => k * spectrum r (fun p t => ∑ u, w u * coeffAt (p, t) (x u)) j)
      (k * (256 * ((∑ u, w u ^ 2) * (20 / 3)) / variance r false)) (k * (256 * ((∑ u, w u ^ 2) * (20 / 3)) / variance r true)) μ
      (.ofReal (1000001 / 1000000)) := by
  classical
  intro l hl up
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have v : ∑ u, (w u / √3) ^ 2 = (∑ u, w u ^ 2) / 3 := by simp only [div_pow, s3, sum_div]
  have b (c : Place) : byPart ((20 : ℕ) : ℝ) (20 : ℕ) c = 20 := by simp [byPart]
  have V (c : Place) : 0 < byPart (variance r false : ℝ) (variance r true) c := by unfold byPart; split_ifs <;> exact var_pos hw _
  have tilt := tilt_wide (fun u => w u / √3) (x := (20, 20)) (by norm_num) (by norm_num) 0
    (μ := fun c => 128 * (μ * k) / byPart (variance r false : ℝ) (variance r true) c) fun c =>
      ⟨by have := V c; positivity, by rw [v, b]; linarith [hμ c]⟩
  simp only [v, b, Pi.zero_apply, zero_add, sub_zero] at tilt
  have gauss := mgf_of_tilt hw (v₁ := (∑ u, w u ^ 2) * (20 / 3)) (v₂ := (∑ u, w u ^ 2) * (20 / 3)) k0 μ0 (by positivity) (by positivity)
    ((congrArg (fun m => Tilt _ _ m _ _) (funext fun c => by rw [byPart, ite_self]; ring)).mp tilt) l hl
  set σ := fun p : Fin 11 => if p.val < 5 then √(variance r false : ℝ) else √(variance r true)
  let G : (ι → Place → ℝ) → ℝ≥0∞ := fun x => .ofReal (exp (∑ j, l j * (k * energy σ (fun c => ∑ u, w u * x u c) j)))
  set κ := ENNReal.ofReal ((1 + Gauss.delta 3) / (1 - Gauss.delta 3))
  have swap := swap_all (P := fun _ : ι => Subgaussian.pi fun _ : Place => (interval (-4) 8).map (fun z : ℤ => (z : ℝ)))
    (Q := fun _ => Subgaussian.pi fun _ : Place => (Common.gauss √20).map (fun z : ℤ => z / √3)) (g := G) (C := (κ ^ 2) ^ Fintype.card Place)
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
      exact nine_le (by positivity) _ _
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
theorem stock_tilt (w : ι → ℝ) (hw : ∀ u, w u ^ 2 ≤ 1) {μ : Place → ℝ} (hμ : ∀ c, 0 ≤ μ c ∧ μ c ≤ 1 / 90) :
    Tilt (indep fun _ : ι => Stock.key) (fun x c => ∑ u, w u * coeffAt c (x u)) (fun c => ∑ u, w u ^ 2 * nineVar (μ c * w u ^ 2)) μ
      (.ofReal (exp (∑ c, ∑ u, 41 * (μ c * w u ^ 2) ^ 2))) := by
  have m (u c) : μ c * w u ^ 2 ≤ 1 / 90 := (mul_le_of_le_one_right (hμ c).1 (hw u)).trans (hμ c).2
  have := Tilt.sum (P := fun _ : ι => Stock.key) (φ := fun u y c => w u * coeffAt c y) (v := fun u c => w u ^ 2 * nineVar (μ c * w u ^ 2))
    (μ := μ) (C := fun u => ∏ c, .ofReal (exp (41 * (μ c * w u ^ 2) ^ 2))) (fun u c => by
      have : 0 < 1 - μ c * w u ^ 2 := by linarith [m u c]
      have : 0 < 1 - 9 * (μ c * w u ^ 2) := by linarith [m u c]
      unfold nineVar; positivity) (fun u μ' h => by
      rw [Ladder.key_eq]
      refine tilt_pair (f := fun z => w u * z) fun c => ?_
      rw [byPart, ite_self]
      exact tiltAt_nine (h c).1 (mul_le_mul_of_nonneg_right (h c).2 (sq_nonneg _)) (m u c)) univ μ fun c => ⟨(hμ c).1, le_rfl⟩
  rw [indep_eq]
  convert this using 1
  · funext y i; rw [Finset.sum_apply]
  · funext i; rw [Finset.sum_apply]
  · rw [sum_comm]; simp only [ofReal_exp_sum]

/-- The number of holders of a piece in the active set, or 0 for a piece that `i` does not hold. -/
def held (A : Finset (Fin 5)) (i : Fin 5) (U : Sets 5 2) : ℕ := if i ∈ U.1ᶜ then #(A ∩ U.1ᶜ) else 0
theorem held_counts : ∀ A : Finset (Fin 5), #A = 3 → ∀ i ∈ A, univ.val.map (held A i) = {0, 0, 0, 0, 1, 2, 2, 2, 2, 3} := by
  decide +kernel
theorem sum_held {A : Finset (Fin 5)} {i : Fin 5} (hA : #A = 3) (hi : i ∈ A) (F : ℝ → ℝ) :
    ∑ U, F (held A i U : ℝ)⁻¹ = 4 * F 0 + F 1 + 4 * F 2⁻¹ + F 3⁻¹ := by
  have := congrArg (fun m => (Multiset.map (fun n : ℕ => F (n : ℝ)⁻¹) m).sum) (held_counts A hA i hi)
  simp only [Multiset.map_map] at this
  refine Eq.trans this ?_
  simp; ring

theorem sum_byPart (F : ℝ → ℝ) (a b : ℝ) : ∑ c, F (byPart a b c) = 1280 * F a + 1536 * F b := by
  have e (p : Fin 11) : ∑ t, F (byPart a b (p, t)) = 256 * if p.val < 5 then F a else F b := by
    rw [← apply_ite F]
    show ∑ _t : Fin 256, F (if p.val < 5 then a else b) = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Fintype.sum_prod_type, sum_congr rfl fun p _ => e p]
  simp [Fin.sum_univ_succ]; ring

/-- The variance of a coefficient of a rest that the tilt bound reads. -/
def tiltVar (m : ℚ) : ℚ := nineVar m + nineVar (m / 4) + nineVar (m / 9) / 9
def stockScale : ℚ := variance (rowAt 10) true / (256 * (380 / 27))
def stockTilt (p : Bool) : ℚ := 128 * (1 / 5 * stockScale) / variance (rowAt 10) p
theorem stock_check : Plan.checkTwo ⟨49, 4476 / 100, 46707/100, stockScale * (2⁻¹ ^ 20 * (1 - reserveQ (rowAt 10))),
    stockScale * (256 * (380 / 27) / variance (rowAt 10) false), stockScale * (256 * (380 / 27) / variance (rowAt 10) true), 1 / 5⟩
    ⟨33/25000, 34/5, 299/100, [(4553709/10000000, -1/5), (3120837/10000000, 183/5000), (320119/2500000, 249/5000), (543921/20000000, 13/50), (824437/100000000, 273/1000), (102293/1562500000, 47/100), (1817963/10000000000, 121/250), (1269423/1000000000000, 641/1000)], steps (0) [(104, 3/20), (32, 9/20)], 48167097/50000000, [], [], 0⟩
    (77803/2000000000000000, 799/1000) (stockScale * (256 * tiltVar (stockTilt false) / variance (rowAt 10) false))
    (stockScale * (256 * tiltVar (stockTilt true) / variance (rowAt 10) true)) 4 (8935 / 10000) (2545 / 300000) (6 / 10 ^ 7) = true := by
  decide +kernel
theorem stock_numbers : 0 < stockScale ∧ reserveQ (rowAt 10) ≤ 1 / 2 ∧ (∀ p, 0 ≤ stockTilt p ∧ stockTilt p ≤ 1 / 90 ∧ 0 ≤ tiltVar (stockTilt p)) ∧
    46707/100 * 6051200 ^ 2 ≤ stockScale * ((rowAt 10).Bt - 1170) ^ 2 * (1 - reserveQ (rowAt 10)) ∧
    41 * (409 / 324) * (1280 * stockTilt false ^ 2 + 1536 * stockTilt true ^ 2) ≤ 5 := by decide +kernel

theorem stock_rate : StockRate := by
  intro ρ row stock
  obtain rfl := (by decide +kernel : ∀ ρ ∈ rows, ρ.key = .stock → ρ = rowAt 10) ρ row stock
  obtain ⟨k0, ω, tl, lev, big⟩ := stock_numbers
  have hw := (rowsWide_proof _ row).1
  have main := union (stockPieces (rowAt 10)).deal (ε := 1000001 / 1000000 * (2545 / 300000) + 149 * (6 / 10 ^ 7)) (by norm_num)
    (good := Part.Passes (rowAt 10)) fun (A : Finset (Fin 5)) (i : Fin 5) hA hi => by
    set w : Sets 5 2 → ℝ := fun U => (held A i U : ℝ)⁻¹
    have μ (c : Place) : 128 * ((1 / 5 : ℝ) * stockScale) / byPart (variance (rowAt 10) false : ℝ) (variance (rowAt 10) true) c =
        byPart (stockTilt false : ℝ) (stockTilt true) c := by unfold byPart stockTilt; split_ifs <;> simp
    have μ' (c : Place) : 0 ≤ byPart (stockTilt false : ℝ) (stockTilt true) c ∧ byPart (stockTilt false : ℝ) (stockTilt true) c ≤ 1 / 90 := by
      have t (p) : (0 : ℝ) ≤ stockTilt p ∧ (stockTilt p : ℝ) ≤ 1 / 90 :=
        ⟨by exact_mod_cast (tl p).1, by simpa using (Rat.cast_le (K := ℝ)).2 (tl p).2.1⟩
      unfold byPart; split_ifs <;> exact t _
    have v : (∑ U, w U ^ 2) * (20 / 3) = 380 / 27 := by rw [sum_held hA hi fun x => x ^ 2]; norm_num
    have up := stock_up hw w (k := stockScale) (μ := 1 / 5) (by exact_mod_cast k0) (by norm_num) (by decide +kernel) fun c => by
      rw [μ, v]; linarith [(μ' c).2]
    have tilt := stock_tilt w (fun U => by
      rcases Nat.eq_zero_or_pos (held A i U) with e | e
      · simp [w, e]
      · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast e))) μ'
    have e1 : (fun c => ∑ U, w U ^ 2 * nineVar (byPart (stockTilt false : ℝ) (stockTilt true) c * w U ^ 2)) =
        byPart (tiltVar (stockTilt false) : ℝ) (tiltVar (stockTilt true)) := funext fun c => by
      rw [sum_held hA hi fun x => x ^ 2 * nineVar (byPart (stockTilt false : ℝ) (stockTilt true) c * x ^ 2)]
      unfold byPart tiltVar nineVar; split_ifs <;> push_cast <;> ring_nf
    have e2 : exp (∑ c, ∑ U, 41 * (byPart (stockTilt false : ℝ) (stockTilt true) c * w U ^ 2) ^ 2) ≤ 149 := by
      have s (m : ℝ) : ∑ U, 41 * (m * w U ^ 2) ^ 2 = 41 * (409 / 324) * m ^ 2 :=
        (sum_held hA hi fun x => 41 * (m * x ^ 2) ^ 2).trans (by ring)
      simp only [s]
      have big := (Rat.cast_le (K := ℝ)).2 big
      push_cast at big
      refine (exp_le_exp.2 (show _ ≤ ((5 : ℕ) : ℝ) * 1 from le_of_eq_of_le ?_ (big.trans_eq (by norm_num)))).trans ?_
      · rw [sum_byPart fun m => 41 * (409 / 324) * m ^ 2]; ring
      · rw [exp_nat_mul]; exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5).trans (by norm_num)
    replace tilt := tilt.mono (ENNReal.ofReal_le_ofReal e2)
    rw [e1, ← funext μ] at tilt
    have weak := mgf_of_tilt hw (by exact_mod_cast k0) (by norm_num) (by exact_mod_cast (tl false).2.2) (by exact_mod_cast (tl true).2.2)
      tilt
    rw [v] at up
    have tail := Plan.tail_two (s := fun (x : Sets 5 2 → Pair) j => stockScale * spectrum (rowAt 10) (fun p t => ∑ U, w U * coeffAt (p, t) (x U)) j)
      (by convert up using 1 <;> simp) (by convert weak using 1 <;> simp)
      (fun x _ j => mul_nonneg (by exact_mod_cast k0.le) (spectrum_nonneg hw _ j)) stock_check
    rw [Pieces.deal, mean_map', ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num)]
    refine le_trans (mean_mono _ fun d _ => ind_mono fun n => level_lt hw k0 lev (mt (fun good => ?_) n)) (tail.trans_eq (by norm_num))
    have e : ((stockPieces (rowAt 10)).part d i A).rest = fun p t => ∑ U, w U * coeffAt (p, t) (d U) := funext₂ fun p t => by
      show ∑ U : Sets 5 2 with i ∈ U.1ᶜ, (Pieces.coeff (d U) p t : ℝ) / #(A ∩ U.1ᶜ) = _
      rw [sum_filter]
      refine sum_congr rfl fun U _ => ?_
      simp only [w, held]; split_ifs
      · rw [inv_mul_eq_div]; rfl
      · simp
    refine passes_of_ideal (x := ((stockPieces (rowAt 10)).part d i A).rest) (η := 0) (D := 6) row ω (by norm_num) (fun p t => ?_)
      (fun p t => by rw [e]; simp) (by norm_num; linarith) good _
    refine ⟨∑ U, (6 / held A i U : ℕ) * coeffAt (p, t) (d U), ?_⟩
    rw [e, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun U _ => ?_
    have : held A i U ∈ ({0, 0, 0, 0, 1, 2, 2, 2, 2, 3} : Multiset ℕ) := held_counts A hA i hi ▸ Multiset.mem_map_of_mem _ (mem_univ U)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
    rw [← mul_assoc, Int.cast_mul]
    congr 1
    rcases this with h | h | h | h | h | h | h | h | h | h <;> norm_num [w, h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right main (by norm_num))
  rw [show (rowAt 10).N = 5 from rfl, show (rowAt 10).active = 3 from rfl]
  norm_num [Nat.choose]

theorem stock_sets {ρ : Row} (row : ρ ∈ rows) {C : Finset (Fin ρ.N)} {x : Sets ρ.N ρ.f} (hC : C ⊆ x.1) : #C ≤ ρ.f ∧
    (∀ u A, #A = ρ.active → (A ∩ (stockPieces ρ).holders u).Nonempty) ∧ Disjoint ((stockPieces ρ).holders x) C := by
  have size := (Coin.Proof.rowSizes.2 ρ row).active.1
  refine ⟨(card_le_card hC).trans x.2.le, fun (u : Sets ρ.N ρ.f) A hA => ?_, disjoint_of_subset_right hC disjoint_compl_left⟩
  show (A ∩ u.1ᶜ).Nonempty
  rw [← sdiff_eq_inter_compl, sdiff_nonempty]
  exact fun e => by have := card_le_card e; rw [u.2] at this; omega

theorem stock_rated (s : Contents.StockLoopedSized) : StockRated := by
  intro _ ρ h C x some N k n K ample stock hC Γ κ A fit cover
  have row := (List.of_mem_zip ample.1.choose_spec.2).1
  obtain ⟨few, meet, apart⟩ := stock_sets row hC
  exact figures_of_rate ENNReal.toReal_nonneg (stock_rate ρ row stock) fun R rate =>
    s ρ h K C x some R N k n ample few meet apart rate κ A fit cover
end Pingo.Rate
