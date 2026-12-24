import RerandomisableKeys.TablesInstance
/-! Theorem 1 for the tables of Appendix B: d, p_0, the step tables, and the signer on finite coins. -/
namespace EitherOrderSigning.ManyMessageSet.Tables
open Real Finset NegacyclicNorm Classical DecisionTreeGames
open scoped ENNReal
variable {K : Type} [CommRing K] [Algebra ℝ K] (N : Neg 256 K)
theorem pub_π (y) : (pub N).π y = ∏ q, mask1 q (coords N y q) := (rfl)
theorem pub_co (i y) : (pub N).co i y = coords N y (none, i) := (rfl)
theorem marginal (g : Ix → ℤ → ℝ≥0∞) : ∑' y, (∏ q, g q (coords N y q)) * (pub N).D y = ∏ q, ∑' j, g q j * gauss1 (by2 c0 c1 q) j := by
  rw [← tsum_pi, ← (coords N).tsum_eq]; exact tsum_congr fun y => by rw [prod_mul_distrib, ← D_eq]; rfl
theorem out1 (q) : ∑' j, (if mask1 q j = 0 then gauss1 (by2 c0 c1 q) j else 0) ≤ .ofReal (1 / 2 ^ 187) := by
  have m := mass_pos q
  rcases q with ⟨_ | _, i⟩
  · simp only [show ∀ j, (mask1 (none, i) j = 0) = (wt0 j = 0) from fun j => by simp [mask1, by2_none], by2_none] at *
    convert (gauss1_sum c_pos.1 m _).trans_le (ENNReal.ofReal_le_ofReal ((div_le_self (tsum_nonneg fun _ => by positivity) m).trans (by convert tail0)))
  · simp only [show ∀ k j, (mask1 (some k, i) j = 0) = (wt1 j = 0) from fun k j => by simp [mask1, by2_some], by2_some] at *
    convert (gauss1_sum c_pos.2 m _).trans_le (ENNReal.ofReal_le_ofReal ((div_le_self (tsum_nonneg fun _ => by positivity) m).trans
      (le_trans (b := 1 / 2 ^ 200) (c := 1 / 2 ^ 187) (by convert tail1) (by norm_num))))
/-- d < 2 ^ (-167.9) -/
theorem pub_d : (pub N).d ≤ .ofReal (17 / 16 / 2 ^ 168) := by
  have a : ∀ y, (if (pub N).π y = 0 then (pub N).D y else 0) ≤
      ∑ q, (∏ r, (if r = q then if mask1 q (coords N y r) = 0 then 1 else 0 else 1)) * (pub N).D y := fun y => by
    split_ifs with h; swap; · exact zero_le
    obtain ⟨q, _, z⟩ := prod_eq_zero_iff.1 (pub_π N y ▸ h)
    exact le_of_eq_of_le (by simp [z]) (single_le_sum (fun _ _ => zero_le) (mem_univ q))
  have b : ∀ q, ∑' y, (∏ r, (if r = q then if mask1 q (coords N y r) = 0 then 1 else 0 else 1)) * (pub N).D y ≤ .ofReal (1 / 2 ^ 187) := fun q => by
    rw [marginal N fun r j => if r = q then if mask1 q j = 0 then 1 else 0 else 1, prod_eq_single q (fun r _ e => by simp [e, gauss1_one]) (by simp)]
    simpa using out1 q
  refine (add_le_add_left ((ENNReal.tsum_le_tsum a).trans ((Summable.tsum_finsetSum fun _ _ => ENNReal.summable).trans_le
    (sum_le_card_nsmul _ _ _ fun q _ => b q))) _).trans ?_
  rw [show #(univ : Finset Ix) = 4352 by simp, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    show (pub N).ηs = .ofReal (33 / 2 ^ 173) by rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp [pub],
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- 1 / p_0 ≤ 2.7474 -/
theorem pub_p0 : .ofReal (1 / 2.7474) ≤ ∑' z, if ∀ i, (pub N).co i z ∈ Icc (-8 : ℤ) 7 then (pub N).D z / (pub N).W0 / 2 ^ 256 else 0 := by
  let g (q : Ix) (j : ℤ) : ℝ≥0∞ := by2 (if j ∈ Icc (-8 : ℤ) 7 then 1 else 0) 1 q
  have a : ∀ z, (if ∀ i, (pub N).co i z ∈ Icc (-8 : ℤ) 7 then (pub N).D z / (pub N).W0 / 2 ^ 256 else 0) =
      (∏ q, g q (coords N z q)) * (pub N).D z * ((pub N).W0⁻¹ * (2 ^ 256)⁻¹) := fun z => by
    have : ∏ q, g q (coords N z q) = if ∀ i, (pub N).co i z ∈ Icc (-8 : ℤ) 7 then 1 else 0 := by
      simp only [g, by2, Fintype.prod_prod_type, Fintype.prod_option, Option.elim, prod_const_one, mul_one, Fintype.prod_boole, pub_co]
      congr
    rw [this]; split_ifs <;> simp [div_eq_mul_inv, mul_assoc]
  have m0 := mass0.1; have m1 := mass1.1; have s := massJ
  have b : ∏ q, ∑' j, g q j * gauss1 (by2 c0 c1 q) j = .ofReal ((∑ j ∈ Icc (-8 : ℤ) 7, exp (-c0 * j ^ 2)) / mass c0) ^ 256 := by
    refine Eq.trans (prod_congr rfl fun ⟨o, i⟩ _ => ?_) ((prod_by2 id (ENNReal.ofReal ((∑ j ∈ Icc (-8 : ℤ) 7, exp (-c0 * j ^ 2)) / mass c0)) 1).trans
      (by simp only [id, one_pow, mul_one]))
    cases o with
    | none =>
      simp only [g, by2_none, ite_mul, one_mul, zero_mul, id]
      have e : ∑' j : ℤ, (if j ∈ Icc (-8 : ℤ) 7 then exp (-c0 * j ^ 2) else 0) = ∑ j ∈ Icc (-8 : ℤ) 7, exp (-c0 * j ^ 2) :=
        (tsum_eq_sum fun j m => if_neg m).trans (sum_congr rfl fun j m => if_pos m)
      rw [← e]; convert gauss1_sum c_pos.1 m0 (· ∈ Icc (-8 : ℤ) 7)
    | some k => simpa only [g, by2_some, one_mul, id] using gauss1_one (some k, i)
  have w : 0 < W0 := by
    have := (pub N).W1.2.2.1; exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 this)
  simp only [a, ENNReal.tsum_mul_right, marginal, b]
  rw [show (pub N).W0 = .ofReal W0 from rfl, ← ENNReal.ofReal_inv_of_pos w, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have k : (10 : ℝ) ^ 4 * (2 ^ 40 * 2 ^ 33) ^ 256 * (10 ^ 5 * tot1) ^ 4096 ≤ 27474 * 4681556852996 ^ 256 * testConst * 3119802764 ^ 4096 := by
    have := (Nat.cast_le (α := ℝ)).2 const_bounds.2
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this; exact this
  have s := pow_le_pow_left₀ (by positivity) s 256
  have m := pow_le_pow_left₀ (by positivity) (le_of_eq_of_le (show 3119802764 / 10 ^ 5 = (31198.02764 : ℝ) by norm_num) m1) 4096
  have t : (0 : ℝ) < tot1 ^ 4096 := pow_pos (by norm_num [tot1]) _
  have u : W0 * testConst * (mass c0 ^ 256 * mass c1 ^ 4096) ≤ (2 ^ 32) ^ 256 * tot1 ^ 4096 := by
    have z := Z_pos; have t := const_pos
    rw [W0, div_mul_cancel₀ _ t.ne', ← Z, mul_right_comm, div_mul_cancel₀ _ z.ne']
    exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _)) (sub_le_self _ (by positivity))
  rw [div_pow, div_le_iff₀ (by positivity)] at s m
  rw [mul_pow, mul_pow, show (2 : ℝ) ^ 33 = 2 ^ 32 * 2 by norm_num, mul_pow] at k
  rw [div_pow, ← mul_inv, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  have p0 : 0 < mass c0 ^ 256 := by positivity
  have p1 : 0 < mass c1 ^ 4096 := by positivity
  have q1 : (0 : ℝ) < (2 ^ 40) ^ 256 := by positivity
  have q2 : (0 : ℝ) < (10 ^ 5) ^ 4096 := by positivity
  have q3 : (0 : ℝ) < 2 ^ 256 := by positivity
  have x4 := const_pos
  have x5 : (0 : ℝ) ≤ 3119802764 ^ 4096 := by positivity
  have k := k.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s (by norm_num)) x4.le) m x5 (by positivity))
  generalize (∑ j ∈ Icc (-8 : ℤ) 7, exp (-c0 * j ^ 2)) ^ 256 = S at *; generalize mass c0 ^ 256 = z0 at *; generalize mass c1 ^ 4096 = z1 at *
  generalize ((2 : ℝ) ^ 40) ^ 256 = x1 at *; generalize ((10 : ℝ) ^ 5) ^ 4096 = x2 at *; generalize ((2 : ℝ) ^ 32) ^ 256 = x0 at *
  generalize (2 : ℝ) ^ 256 = x3 at *; generalize (tot1 : ℝ) ^ 4096 = T at *; generalize (testConst : ℝ) = C at *
  refine le_of_mul_le_mul_right ?_ (show 0 < 10 ^ 4 * x1 * x2 * C * z1 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left u (show 0 ≤ 10 ^ 4 * x1 * x2 * x3 by positivity)]
/-- from the exponents of the Gaussian to the integer form of Appendix B -/
noncomputable def sc (x : ℝ) : ℝ := x * 2 ^ 30 / log 2
noncomputable def Kt (α a : ℝ) (j : ℤ) : ℝ≥0∞ := (bwdAt (sc α) (sc a) j).toNat / 2 ^ 32
noncomputable def ht (α a : ℝ) (j : ℤ) : ℝ≥0∞ := (fwdAt (sc α) (sc a) j).toNat / 2 ^ 32
noncomputable def step (α a : ℝ) (c : Bool) (U : Fin (2 ^ 32)) : Option ℤ := pick (fun j => (fwdAt (sc α) (sc a) j).toNat) (Jl c) U
theorem win {u : ℝ} (h0 : √59694655 - 128 ≤ u) (h1 : u ≤ √66370634 + 128) : Win (sc (c0 + c1 * u ^ 2) / 16) ∧ c0 + c1 * u ^ 2 ≤ 0.3942981 := by
  have l := ln2
  have a : 7726 ≤ √59694655 := le_sqrt_of_sq_le (by norm_num)
  have b : √66370634 ≤ 8146.82 := sqrt_le_iff.2 (by norm_num)
  have e : sc (c0 + c1 * u ^ 2) / 16 = (2 ^ 28 + 5 * u ^ 2) / 16 := by
    have : log 2 ≠ 0 := by linarith
    unfold sc c0 c1; field_simp; ring
  have w : Win (sc (c0 + c1 * u ^ 2) / 16) := by rw [e]; constructor <;> nlinarith
  exact ⟨w, le_of_eq_of_le (by rw [e]; unfold c0 c1; ring) (alpha w).2⟩
theorem frac {n : ℤ} (h : 0 ≤ n) : (n.toNat : ℝ≥0∞) / 2 ^ 32 = .ofReal (n / 2 ^ 32) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← ENNReal.ofReal_natCast]
  congr 2; exact_mod_cast Int.toNat_of_nonneg h
theorem law_pick (w l M) (nd : l.Nodup) (t : (l.map w).sum ≤ M) (v) :
    law (fun U : Fin M => pick w l U) v = (if v ∈ l then w v else 0 : ℕ) / M := by
  rw [← pick_count w v l M nd t, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range fun U => ((if pick w l U = some v then 1 else 0 : ℕ) : ℝ≥0∞),
    div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun U _ => by by_cases h : pick w l U = some v <;> simp [h]
theorem tables {α : ℝ} (w : Win (sc α / 16)) (a : ℝ) : ∑' j, Kt α a j = 1 ∧ (∀ j, Kt α a j ≤ (pub N).a * gE α a j) ∧
    (∀ j, ht α a j ≠ 0 ∧ (pub N).b * gE α a j ≤ ht α a j) ∧ ∀ c j, law (step α a c) j = if j ∈ (pub N).J c then ht α a j else 0 := by
  have l := ln2; have l0 : log 2 ≠ 0 := by linarith
  have hα : sc α / 16 * log 2 / 2 ^ 26 = α := by unfold sc; field_simp; norm_num
  have α1 := alpha w; rw [hα] at α1; have α0 : 0 < α := by linarith
  have p := centre_near w (sc a)
  have g : ∀ j, gE α a j = .ofReal (G (sc α / 16) ((sc a - centre (sc α) (sc a) * sc α) / 16) (j + centre (sc α) (sc a)) / 2 ^ 32) := fun j => by
    rw [gE, G, invE, hα, ← inv_div π, sqrt_inv]; congr 1
    rw [show ((j + centre (sc α) (sc a) : ℤ) : ℝ) + (sc a - centre (sc α) (sc a) * sc α) / 16 / (sc α / 16) = j + a / α by
      unfold sc; push_cast; field_simp; ring]
    field_simp
  have k := bwd_le w p; have f := fwd_near w p; have s := bwd_sum ⌊sc α / 16⌋ ⌊(sc a - centre (sc α) (sc a) * sc α) / 16⌋
  refine ⟨?_, fun j => ?_, fun j => ⟨?_, ?_⟩, fun c j => ?_⟩
  · simp only [Kt, bwdAt, div_eq_mul_inv _ ((2 : ℝ≥0∞) ^ 32), ENNReal.tsum_mul_right]
    generalize ⌊sc α / 16⌋ = V at *; generalize ⌊(sc a - centre (sc α) (sc a) * sc α) / 16⌋ = A at *
    rw [show ∑' j, ((bwd V A (j + centre (sc α) (sc a))).toNat : ℝ≥0∞) = _ from
      (Equiv.addRight (centre (sc α) (sc a))).tsum_eq fun u => ((bwd V A u).toNat : ℝ≥0∞), tsum_eq_sum (s := Icc (-8) 8) fun u m => by simp [s.2 u m],
      ← Nat.cast_sum, show ∑ u ∈ Icc (-8) 8, (bwd V A u).toNat = 2 ^ 32 from Int.natCast_inj.1 (by
        rw [Nat.cast_sum, sum_congr rfl fun u _ => Int.toNat_of_nonneg (k u).1, s.1]; rfl)]
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact ENNReal.mul_inv_cancel (by simp) (by simp)
  · rw [Kt, bwdAt, frac (k _).1, g, show (pub N).a = .ofReal ηa from rfl, ← ENNReal.ofReal_mul (by norm_num [ηa]), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (k _).2 (by positivity))
  · rw [ht, fwdAt, frac (f _).1.le]; exact (ENNReal.ofReal_pos.2 (div_pos (by exact_mod_cast (f _).1) (by positivity))).ne'
  · rw [ht, fwdAt, frac (f _).1.le, g, show (pub N).b = .ofReal (4278571057 / 2 ^ 31) from rfl, ← ENNReal.ofReal_mul (by norm_num), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (f _).2.1 (by positivity))
  · have nd : (Jl c).Nodup := by cases c <;> decide
    have b := (gE_par α0 le_rfl a {j | j ∈ (Jl c).toFinset} (if c then 1 else 0) fun j m => ((mem_Jl c j).1 (List.mem_toFinset.1 m)).2).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (eps0 α0 α1.2) zero_le_two))
    rw [tsum_eq_sum (s := (Jl c).toFinset) fun j m => by rw [if_neg (by exact m)], sum_congr rfl fun j m => by rw [if_pos (by exact m), g j],
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg G_nonneg (by positivity), ENNReal.ofReal_le_ofReal_iff (by norm_num), ← sum_div] at b
    have t : ((Jl c).map fun j => (fwdAt (sc α) (sc a) j).toNat).sum ≤ 2 ^ 32 := by
      rw [← List.sum_toFinset _ nd, ← Nat.cast_le (α := ℝ), Nat.cast_sum]
      refine (sum_le_sum fun j _ => le_of_eq_of_le (by exact_mod_cast Int.toNat_of_nonneg (f _).1.le) (f (j + centre (sc α) (sc a))).2.2).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, show #(Jl c).toFinset = 8 by cases c <;> decide]
      norm_num at b ⊢; linarith
    rw [show (j ∈ (pub N).J c) = (j ∈ Jl c) from propext (mem_Jl c j).symm]
    refine (law_pick _ _ _ nd t j).trans ?_
    split <;> norm_num [ht]
/-- coins that carry the integer weights of the mask -/
def B0 := Cell (Icc (-32) 31) wt0
def B1 := Cell (Ioo (-2 ^ 18) (2 ^ 18)) wt1
instance : Fintype B0 := inferInstanceAs (Fintype (Cell ..))
instance : Fintype B1 := inferInstanceAs (Fintype (Cell ..))
instance : Nonempty B0 := ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩
instance : Nonempty B1 := ⟨⟨⟨0, by norm_num⟩, ⟨0, show 0 < wt1 0 by decide +kernel⟩⟩⟩
def β0 (b : B0) : ℤ := b.1.1
def β1 (b : B1) : ℤ := b.1.1
theorem β0_law (v) : eav (fun b => if β0 b = v then 1 else 0) = wt0 v / (2 ^ 32 : ℕ) := eav_cell wt0_sum (fun _ => wt0_zero) v
theorem β1_law (v) : eav (fun b => if β1 b = v then 1 else 0) = wt1 v / tot1 := eav_cell wt1_sum off1 v
noncomputable def mask (u : (Fin 256 → B0) × (Fin 10 ⊕ Fin 6 → Fin 256 → B1)) : Y N := (ofCf N fun i => β0 (u.1 i), fun j => ofCf N fun i => β1 (u.2 j i))
theorem eav_mul {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (f : Ω → ℝ≥0∞) (g : Λ → ℝ≥0∞) : eav (fun u : Ω × Λ => f u.1 * g u.2) = eav f * eav g := by
  rw [eav_prod]; simp only [eav]; rw [sum_mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem law_some {Ω Z : Type} [Fintype Ω] (g : Ω → Z) (y) : law (fun u => some (g u)) y = eav fun u => if g u = y then 1 else 0 :=
  sum_congr rfl fun u _ => by simp
theorem mask_law (y) : law (fun u => some (mask N u)) y = (pub N).π y := by
  have : ∀ u, (if mask N u = y then (1 : ℝ≥0∞) else 0) = (∏ i, if β0 (u.1 i) = cf N y.1 i then 1 else 0) *
      ∏ j, ∏ i, if β1 (u.2 j i) = cf N (y.2 j) i then 1 else 0 := fun u => by
    have e : ∀ a z, ofCf N a = z ↔ ∀ i, a i = cf N z i := fun a z => ⟨fun h i => by rw [← h, cf_ofCf], fun h => by rw [funext h, ofCf_cf]⟩
    rw [← Fintype.prod_prod_type' fun j i => if β1 (u.2 j i) = cf N (y.2 j) i then (1 : ℝ≥0∞) else 0]
    simp only [mask, Prod.ext_iff, funext_iff, e, Fintype.prod_boole, ite_and, ite_mul, one_mul, zero_mul, Prod.forall]
  refine (law_some _ _).trans ((congrArg eav (funext fun u => by convert this u)).trans ?_)
  rw [eav_mul (fun a : Fin 256 → B0 => ∏ i, if β0 (a i) = cf N y.1 i then 1 else 0)
      fun b : Fin 10 ⊕ Fin 6 → Fin 256 → B1 => ∏ j, ∏ i, if β1 (b j i) = cf N (y.2 j) i then 1 else 0]
  convert (congrArg₂ (· * ·) (eav_pi fun i (b : B0) => if β0 b = cf N y.1 i then 1 else 0)
    ((eav_pi fun j (b : Fin 256 → B1) => ∏ i, if β1 (b i) = cf N (y.2 j) i then 1 else 0).trans (prod_congr rfl fun j _ => by
      convert eav_pi fun i (b : B1) => if β1 b = cf N (y.2 j) i then 1 else 0))).trans _
  simp only [β0_law, β1_law, pub_π, Fintype.prod_prod_type, Fintype.prod_option, mask1, by2_none, by2_some]
  rfl
theorem eps_le {u : ℝ} (h0 : √59694655 - 128 ≤ u) (h1 : u ≤ √66370634 + 128) :
    .ofReal ((∑' n : ℤ, exp (-π ^ 2 * n ^ 2 / (4 * (c0 + c1 * u ^ 2)))) / 2) ≤ (pub N).e :=
  ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right (eps0 (by have := c_pos; nlinarith [sq_nonneg u]) (win h0 h1).2) zero_le_two).trans (by norm_num))
/-- The signer of Appendix B on finite coins, for any keys and shifts whose norms pass the tests ok, and any test within 33 / 2 ^ 173 of w / W0. -/
noncomputable def tab (p : Par N (Fin 10) (Fin 6)) (hS : p.S = 128) (Kl Mu Sk Ca Cm : Type) [Fintype Sk] [Nonempty Sk] [Fintype Ca] [Nonempty Ca]
    [Fintype Cm] [Nonempty Cm] (sk : Sk → Fin 10 ⊕ Fin 6 → N.R) (skS : ∀ k, p.PS (sk k)) (off : Kl → p.Y → Fin 10 ⊕ Fin 6 → N.R) (ok : Kl → p.Y → Prop)
    (rng : ∀ l t, ok l t → √59694655 ≤ nv N (off l t) ∧ nv N (off l t) ≤ √66370634) (ac : Kl → Y N → Y N → ℝ≥0∞ → Ca → Bool)
    (acc : ∀ l y z x, let q := eav fun c => if ac l y z x c then 1 else 0; q ≤ x ∧ (x ≤ 1 → x ≤ q + (pub N).ηs)) (hi : p.Y → p.W1) :
    Tab p fun _ : Kl => pub N :=
  { Mu, Sk, Ca, Cm, sk, skS, off, ok, rng, ac, acc, hi
    C0 := (Fin 256 → B0) × (Fin 10 ⊕ Fin 6 → Fin 256 → B1), Cs := Fin (2 ^ 32), ns := ⟨⟨0, by norm_num⟩⟩
    a := c0, b := c1, Z, Rlo := √59694655, Rhi := √66370634, pos := ⟨c_pos.1, c_pos.2.le⟩, ls := List.finRange 256
    pub _ := ⟨by simp only [pub], fun i y => cf_cast N y.1 i, fun _ => rfl, fun _ _ m => m.2, hS ▸ eps_le N (by
      linarith [sqrt_le_sqrt (show (59694655 : ℝ) ≤ 66370634 by norm_num)]) le_rfl⟩
    Kt _ := Kt, ht _ := ht, st _ := step
    tab _ u h0 h1 := have t := tables N (win (hS ▸ h0) (hS ▸ h1)).1
      ⟨fun c => (t c).1, fun c => (t c).2.1, fun c _ j _ => (t c).2.2.1 j, fun c => (t c).2.2.2⟩
    s0 _ u := some (mask N u), dl := 0
    pi _ := ⟨fun y => (mask_law N y).le, by simp only [mask_law, (pub N).π1, add_zero, le_refl]⟩ }
theorem coinTest_ok (x) : let q := eav fun c => if coinTest x c then 1 else 0; q ≤ x ∧ (x ≤ 1 → x ≤ q + (pub N).ηs) :=
  ⟨(coinTest_near x).1, fun h => ((coinTest_near x).2 h).trans (add_le_add_right (ENNReal.div_le_div (by norm_num) (pow_le_pow_right₀ one_le_two (by norm_num))) _)⟩
/-- the sweep for the secret x, with the tables of Appendix B -/
noncomputable def wit (x : Fin 10 ⊕ Fin 6 → N.R) (h0 : √59694655 - 128 ≤ nv N x) (h1 : nv N x ≤ √66370634 + 128) (acc : Y N → Y N → ℝ≥0∞ → ℝ≥0∞)
    (acc1 : ∀ y z w, acc y z w ≤ w ∧ (w ≤ 1 → w ≤ acc y z w + 33 / 2 ^ 173)) : Wit (pub N) :=
  have t := tables N (win h0 h1).1
  gauss (pub N) (emb c0 c1) (fun _ => rfl) (fun _ _ m => m.2) (eps_le N h0 h1) (dir x)
    (fun i j => Int.cast_injective (α := ℝ) ((cf_cast N _ i).trans (by simp [dir, ← N.hb, Finsupp.single_apply, eq_comm])))
    (dir_norm c_pos.1.le c_pos.2.le x) (by have := c_pos; nlinarith [sq_nonneg (nv N x)]) le_rfl (Kt _) (ht _) (fun a => (t a).1) (fun a => (t a).2.1)
    (fun a c => ⟨fun j _ => (t a).2.2.1 j, by
      simp only [← (t a).2.2.2]; simpa [ex, avg_const] using le_self_add.trans_eq (ex_law (step _ a c) (fun _ => 1) fun _ => zero_le_one)⟩) acc acc1
/-- Theorem 1 at the parameters of Section 7: for every secret in the window and every challenge that is constant on its lines -/
theorem sweep_tables (x h0 h1 acc acc1) {c} (hc : (wit N x h0 h1 acc acc1).Inv c (pub N).l) (φ : Y N → ℝ≥0∞) :
    (wit N x h0 h1 acc acc1).pass c φ ≤ tgt (pub N) c φ ∧
      ((∀ z, φ z ≤ 1) → tgt (pub N) c φ ≤ (wit N x h0 h1 acc acc1).pass c φ + .ofReal (17 / 16 / 2 ^ 168)) :=
  ⟨(sweep_law _ hc).1 φ, fun h => ((sweep_law _ hc).2.1 φ h).trans (add_le_add_right (pub_d N) _)⟩
end EitherOrderSigning.ManyMessageSet.Tables
#print axioms EitherOrderSigning.ManyMessageSet.Tables.sweep_tables
#print axioms EitherOrderSigning.ManyMessageSet.Tables.pub_p0
#print axioms EitherOrderSigning.ManyMessageSet.Tables.tab
#print axioms EitherOrderSigning.ManyMessageSet.Tables.coinTest_ok
