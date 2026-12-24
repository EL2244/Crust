import RoomLocal.Statement.Signer
import AllLive.Proof.Facts.Short
import AllLive.Proof.Facts.Pad
/-! # The key check, the test on integers and its pad -/
noncomputable section
namespace RoomLocal.Proof
open Classical Common Common.Gauss Real Negacyclic MeasureTheory
open Finset hiding image
open scoped ENNReal
open AllLive (Filter shift)
open AllLive.Proof (gram_conj gram_zero signed_sq_le coin_below rounded_mass ratio_conv)
open MomentMatching (γ1)

theorem inner_eq {V : ℕ} (hV : 0 < V) (a b : Pair) : inner V a b = wt a b / (20 * V) := by
  have : (0 : ℝ) < V := by exact_mod_cast hV
  simp only [inner, wt, ← sum_div]; push_cast; field_simp; ring
theorem inner_self (V : ℕ) (a : Pair) : 0 ≤ inner V a a :=
  add_nonneg (sum_nonneg fun _ _ => div_nonneg (mul_self_nonneg _) (by positivity))
    (sum_nonneg fun _ _ => div_nonneg (mul_self_nonneg _) (by positivity))

theorem short_int (t : Test) (D : ℕ) (x : Pair) (o : Out) (hx : t.KeyCheck D x) (hc : Filter (sampleInBall o)) :
    10 ^ 8 * wt (shift (sampleInBall o) x) (shift (sampleInBall o) x) ≤ 20 * t.bnd ^ 2 * (t.V - V₀) * D ^ 2 := by
  set c := sampleInBall o
  set g : Fin 256 → ℤ := mul c (conj c)
  set a₁ : Fin 256 → ℤ := fun k => ∑ j, mul (elt x.1 j) (conj (elt x.1 j)) k
  set a₂ : Fin 256 → ℤ := fun k => ∑ j, mul (elt x.2 j) (conj (elt x.2 j)) k
  set S := (univ : Finset (Fin 256)).filter fun d => 1 ≤ d.val ∧ d.val ≤ 127
  have e₁ : ∑ j, scale c x.1 j * scale c x.1 j = g 0 * a₁ 0 + 2 * ∑ d ∈ S, g d * a₁ d := by
    rw [← dot_self_conj (conj_mul_conj c) (gram_conj x.1)]
    simpa only [sq, Int.cast_id] using dot_scale_scale c x.1
  have e₂ : ∑ j, scale c x.2 j * scale c x.2 j = g 0 * a₂ 0 + 2 * ∑ d ∈ S, g d * a₂ d := by
    rw [← dot_self_conj (conj_mul_conj c) (gram_conj x.2)]
    simpa only [sq, Int.cast_id] using dot_scale_scale c x.2
  have e : wt (shift c x) (shift c x) = g 0 * (4 * a₁ 0 + 5 * a₂ 0) + 2 * ∑ d ∈ S, g d * (4 * a₁ d + 5 * a₂ d) := by
    simp only [wt, shift, e₁, e₂, mul_add, sum_add_distrib, mul_left_comm _ (4 : ℤ), mul_left_comm _ (5 : ℤ), ← mul_sum]; ring
  have g0 : g 0 ≤ 49 := by
    have := sampleInBall_square o
    have h : g 0 = square c := by rw [square_int]; simpa only [sq] using (dot_eq c c).symm
    rw [h]; exact_mod_cast this
  have a0 : 0 ≤ 4 * a₁ 0 + 5 * a₂ 0 :=
    add_nonneg (mul_nonneg (by norm_num) (gram_zero x.1)) (mul_nonneg (by norm_num) (gram_zero x.2))
  obtain ⟨room, spread⟩ := hx
  change 0 ≤ 20 * (t.bnd : ℤ) ^ 2 * (t.V - V₀) * D ^ 2 - 49 * 10 ^ 8 * (4 * a₁ 0 + 5 * a₂ 0) at room
  change 4 * 1250 * 10 ^ 16 * ∑ d ∈ S, (4 * a₁ d + 5 * a₂ d) ^ 2 ≤
    (20 * (t.bnd : ℤ) ^ 2 * (t.V - V₀) * D ^ 2 - 49 * 10 ^ 8 * (4 * a₁ 0 + 5 * a₂ 0)) ^ 2 at spread
  change ∑ d ∈ S, g d ^ 2 ≤ 1250 at hc
  have cs := sum_mul_sq_le_sq_mul_sq S g fun d => 4 * a₁ d + 5 * a₂ d
  have nn : 0 ≤ ∑ d ∈ S, (4 * a₁ d + 5 * a₂ d) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  generalize 20 * (t.bnd : ℤ) ^ 2 * (t.V - V₀) * D ^ 2 = R at *
  have key : 2 * 10 ^ 8 * ∑ d ∈ S, g d * (4 * a₁ d + 5 * a₂ d) ≤ R - 49 * 10 ^ 8 * (4 * a₁ 0 + 5 * a₂ 0) := by
    refine abs_le_of_sq_le_sq' ?_ room |>.2
    nlinarith [mul_le_mul_of_nonneg_right hc nn]
  rw [e]; nlinarith [mul_le_mul_of_nonneg_right g0 a0]

theorem shortShift : ShortShift := by
  intro t D x o hV hD hx hc v
  have V0 : (0 : ℝ) < t.V := by exact_mod_cast hV
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have := (Int.cast_le (R := ℝ)).2 (short_int t D x o hx hc)
  push_cast at this
  have e : t.γ * t.B ^ 2 * D ^ 2 * (20 * t.V) = 20 * t.bnd ^ 2 * (t.V - V₀) * D ^ 2 / 10 ^ 8 := by
    unfold Test.γ Test.B; field_simp
  rw [inner_eq hV, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), e, le_div_iff₀ (by norm_num)]
  linarith

theorem ς_pos : 0 < ς := Real.sqrt_pos.2 (by norm_num)
theorem ς_sq : ς ^ 2 = 2 ^ 31 + 2 ^ 59 + 2 ^ 87 + 2 ^ 115 := Real.sq_sqrt (by norm_num)

theorem ruleOnIntegers : RuleOnIntegers := by
  intro t D y v pad hV hb hm hD hv
  set Z : ℝ := 20 * t.V with hZ
  have V0 : (0 : ℝ) < t.V := by exact_mod_cast hV
  have Z0 : 0 < Z := by positivity
  have b0 : (0 : ℝ) < t.bnd := by exact_mod_cast hb
  have m0 : (0 : ℝ) < t.m := by exact_mod_cast hm
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  refine (coin_below _).trans ?_
  refine congrArg (fun n => ENNReal.ofReal (min 1 (((t.tab.getD n 0 : ℕ) : ℝ) / 2 ^ 63))) ?_
  refine congrArg card (Finset.ext fun j => ?_)
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  rw [inner_eq hV] at hv
  rw [Test.score, inner_eq hV, inner_eq hV, ← hZ]
  rw [← hZ] at hv
  set s := √(t.B ^ 2 - wt v v / Z / D ^ 2) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = t.B ^ 2 - wt v v / Z / D ^ 2 := Real.sq_sqrt (by linarith)
  have B0 : t.B = t.bnd / 10 ^ 4 := rfl
  set gap : ℝ := ((j : ℝ) - 10 * t.m) * t.bnd * D * Z - t.m * 10 ^ 4 * wt y v
  set k : ℝ := 10 ^ 4 * t.m * D * Z * s
  have k0 : 0 ≤ k := by positivity
  have k2 : k ^ 2 = t.m ^ 2 * Z * (t.bnd ^ 2 * D ^ 2 * Z - 10 ^ 8 * wt v v) := by
    simp only [k, mul_pow, s2, B0]; field_simp
  have e : ς * gap * |ς * gap| ≤ k * pad * |k * pad| ↔ (j : ℝ) / t.m - 10 ≤ (wt y v / Z / D + s * (pad / ς)) / t.B := by
    rw [signed_sq_le, B0, ← sub_nonneg, ← sub_nonneg (a := _ / _)]
    have : ((wt y v : ℝ) / Z / D + s * (pad / ς)) / (t.bnd / 10 ^ 4) - ((j : ℝ) / t.m - 10) =
        (k * pad - ς * gap) / (ς * t.m * t.bnd * D * Z) := by
      have := ς_pos; simp only [k, gap]; field_simp; ring
    rw [this, le_div_iff₀ (by have := ς_pos; positivity), zero_mul]
  rw [← e, abs_mul, abs_mul, abs_of_pos ς_pos, abs_of_nonneg k0, ← @Int.cast_le ℝ]
  have l : ς * gap * (ς * |gap|) = (2 ^ 31 + 2 ^ 59 + 2 ^ 87 + 2 ^ 115) * (gap * |gap|) := by rw [← ς_sq]; ring
  have l' : k * pad * (k * |(pad : ℝ)|) = pad * |(pad : ℝ)| * t.m ^ 2 * Z * (t.bnd ^ 2 * D ^ 2 * Z - 10 ^ 8 * wt v v) := by
    linear_combination (pad * |(pad : ℝ)|) * k2
  rw [l, l']
  simp only [gap, Z]
  push_cast
  norm_num

theorem measurable_round : Measurable fun ξ : ℝ => round (ς * ξ) := by
  simp only [round_eq]; exact (by fun_prop : Measurable fun ξ : ℝ => ς * ξ + 1 / 2).floor
theorem rounded_apply (x : ℤ) : rounded x = γ1 {ξ | round (ς * ξ) = x} := by
  have h : HasSum (fun x : ℤ => γ1 {ξ | round (ς * ξ) = x}) 1 := by
    have := measure_iUnion (μ := γ1) (f := fun x : ℤ => {ξ : ℝ | round (ς * ξ) = x})
      (fun a b n => Set.disjoint_left.2 fun ξ (h : _ = a) (h' : _ = b) => n (h.symm.trans h'))
      fun x => measurable_round (measurableSet_singleton x)
    rw [show (⋃ x : ℤ, {ξ : ℝ | round (ς * ξ) = x}) = Set.univ from Set.eq_univ_of_forall fun ξ => Set.mem_iUnion.2 ⟨_, rfl⟩,
      measure_univ] at this
    exact this ▸ ENNReal.summable.hasSum
  exact congrFun (congrArg DFunLike.coe (dif_pos h : rounded = ⟨_, h⟩)) x
theorem mean_rounded (φ : ℤ → ℝ≥0∞) : ∑' x, rounded x * φ x = ∫⁻ ξ, φ (round (ς * ξ)) ∂γ1 := by
  rw [← lintegral_map measurable_from_top measurable_round, lintegral_countable']
  exact tsum_congr fun x => by
    rw [rounded_apply, Measure.map_apply measurable_round (measurableSet_singleton x), mul_comm]; rfl

theorem pad_ratio : RatioLe (1 + 1 / 2 ^ 118)
    ((each 4 fun _ => gauss √(2 ^ 31)).map fun g => g 0 + 2 ^ 14 * g 1 + 2 ^ 28 * g 2 + 2 ^ 42 * g 3) rounded := by
  intro x
  have a0 : (0 : ℝ) < √(2 ^ 31) := by positivity
  have a2 : √(2 ^ 31 : ℝ) ^ 2 = 2 ^ 31 := Real.sq_sqrt (by norm_num)
  have b0 : (0 : ℝ) < √(2 ^ 31 + 2 ^ 59) := by positivity
  have b2 : √(2 ^ 31 + 2 ^ 59 : ℝ) ^ 2 = 2 ^ 31 + 2 ^ 59 := Real.sq_sqrt (by norm_num)
  have c0 : (0 : ℝ) < √(2 ^ 31 + 2 ^ 59 + 2 ^ 87) := by positivity
  have c2 : √(2 ^ 31 + 2 ^ 59 + 2 ^ 87 : ℝ) ^ 2 = 2 ^ 31 + 2 ^ 59 + 2 ^ 87 := Real.sq_sqrt (by norm_num)
  have shape : (each 4 fun _ => gauss √(2 ^ 31)).map (fun g => g 0 + 2 ^ 14 * g 1 + 2 ^ 28 * g 2 + 2 ^ 42 * g 3) =
      conv (gauss √(2 ^ 31)) ((conv (gauss √(2 ^ 31)) ((conv (gauss √(2 ^ 31)) ((gauss √(2 ^ 31)).map ((2 ^ 14 : ℤ) * ·))).map
        ((2 ^ 14 : ℤ) * ·))).map ((2 ^ 14 : ℤ) * ·)) :=
    ext_mean fun φ => by
      simp only [conv, each, mean_map, mean_bind', mean_pure']
      refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun c => congrArg _ (funext fun d =>
        congrArg φ ?_))))
      change a + 2 ^ 14 * b + 2 ^ 28 * c + 2 ^ 42 * d = _; ring
  have one := (conv_gauss_scaled (α := 5 / 2) a0 a0 b0 (2 ^ 14) (by rw [a2, b2]; norm_num) (by norm_num)
    (by rw [← sq, a2]; exact abs_le_of_sq_le_sq' (by rw [mul_pow, b2]; norm_num) (by norm_num) |>.2) 0 0).1
  have two := (conv_gauss_scaled (α := 5 / 2) a0 b0 c0 (2 ^ 14) (by rw [a2, b2, c2]; norm_num) (by norm_num)
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, a2, b2, c2]; norm_num) (by positivity) |>.2) 0 0).1
  have three := (conv_gauss_scaled (α := 5 / 2) a0 c0 ς_pos (2 ^ 14) (by rw [a2, c2, ς_sq]; norm_num) (by norm_num)
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, a2, c2, ς_sq]; norm_num) (by positivity) |>.2) 0 0).1
  simp only [mul_zero, add_zero] at one two three
  have s1 : 1 ≤ ς := abs_le_of_sq_le_sq' (by rw [ς_sq]; norm_num) ς_pos.le |>.2
  have d : delta (5 / 2) ≤ 1 / 2 ^ 170 := by
    have h1 := Real.pi_gt_d2
    have h2 := Real.log_two_lt_d9
    refine (delta_le_rpow (k := 170) (by norm_num) (by nlinarith) (by nlinarith)).trans_eq ?_
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]; norm_num
  have k : (1 + delta (5 / 2)) / (1 - delta (5 / 2)) ≤ 1 + 1 / 2 ^ 168 := by
    rw [div_le_iff₀ (by linarith [delta_lt_one (a := 5 / 2) (by norm_num)])]; nlinarith
  have k' := ENNReal.ofReal_le_ofReal k
  have g : gauss ς 0 x ≤ .ofReal (rho ς x / (ς * √(2 * π))) := by
    rw [gauss_apply ς_pos.ne', sub_zero]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (rho_pos _ _).le (by have := ς_pos; positivity) (le_theta_zero ς_pos))
  have all := (ratio_conv (p := gauss √(2 ^ 31)) ((ratio_conv (p := gauss √(2 ^ 31)) (one.mono k') _ (by norm_num)).trans (two.mono k')) _
    (by norm_num)).trans (three.mono k')
  rw [shape, rounded_apply, show (1 + 1 / 2 ^ 118 : ℝ≥0∞) = .ofReal (1 + 1 / 2 ^ 118) by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]]
  refine (all x).trans ((mul_le_mul' le_rfl g).trans (le_trans ?_ (mul_le_mul' le_rfl (rounded_mass s1 x))))
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ς_sq, mul_div_assoc, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num)
    (div_nonneg (rho_pos _ _).le (by have := ς_pos; positivity)))

theorem score_near (t : Test) (D : ℕ) (y v : Pair) (ξ : ℝ) (hb : 0 < t.bnd) :
    |t.score D y v (round (ς * ξ) / ς) - t.score D y v ξ| ≤ 1 / 2 ^ 57 := by
  have B0 : 0 < t.B := div_pos (by exact_mod_cast hb) (by norm_num)
  have s0 := ς_pos
  unfold Test.score
  set u := √(t.B ^ 2 - inner t.V v v / D ^ 2)
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have uB : u ≤ t.B := Real.sqrt_le_iff.2 ⟨B0.le, by
    linarith [div_nonneg (inner_self t.V v) (sq_nonneg (D : ℝ))]⟩
  generalize inner t.V y v / D = a
  have e : (a + u * ((round (ς * ξ) : ℤ) / ς)) / t.B - (a + u * ξ) / t.B = -(u / t.B / ς) * (ς * ξ - round (ς * ξ)) := by
    field_simp; ring
  have big : 2 ^ 56 ≤ ς := abs_le_of_sq_le_sq' (by rw [ς_sq]; norm_num) s0.le |>.2
  rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc u / t.B / ς * |ς * ξ - round (ς * ξ)| ≤ 1 / 2 ^ 56 * (1 / 2) := by
        gcongr
        · exact (div_le_one B0).2 uB
        · exact abs_sub_round _
    _ = _ := by norm_num

theorem padNear : PadNear := ⟨pad_ratio, score_near⟩
end RoomLocal.Proof
