import Sylvanite.Spec.Math.Sample.Coset
import Sylvanite.Proof.Math.Sample.Defs
/-! The variable-centre sampler, one coordinate. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Real Sylvanite.Privacy Sylvanite.Spec.Sample

/-- Two laws that both lie above a weight of mass at least `1 - δ` are within `δ`. -/
theorem close_of_common {α : Type} {p q : PMF α} {δ : ℝ≥0∞} (w : α → ℝ≥0∞) (hp : ∀ a, w a ≤ p a)
    (hq : ∀ a, w a ≤ q a) (hw : 1 ≤ ∑' a, w a + δ) : Close δ p q := by
  rw [close_iff_tsum]
  have hfin : ∑' a, w a ≠ ∞ := ne_top_of_le_ne_top p.tsum_coe_ne_top (ENNReal.tsum_le_tsum hp)
  rw [← ENNReal.add_le_add_iff_left hfin, ← ENNReal.tsum_add]
  refine le_trans ?_ hw
  rw [← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun a =>
    (add_le_add le_rfl (tsub_le_tsub_left (hq a) _)).trans (add_tsub_cancel_of_le (hp a)).le

/-- Jensen's inequality for a Gaussian weight at two neighbouring points. -/
theorem exp_mix_le {S f : ℝ} (hS : 0 < S) (h0 : 0 ≤ f) (h1 : f ≤ 1) (a : ℝ) :
    exp (-π * (((a + f) ^ 2 + 1 / 4) / S ^ 2)) ≤
      (1 - f) * exp (-π * (a ^ 2 / S ^ 2)) + f * exp (-π * ((a + 1) ^ 2 / S ^ 2)) := by
  have h := convexOn_exp.2 (Set.mem_univ (-π * (a ^ 2 / S ^ 2)))
    (Set.mem_univ (-π * ((a + 1) ^ 2 / S ^ 2))) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul] at h
  refine le_trans (exp_le_exp.2 ?_) h
  have e : (1 - f) * (-π * (a ^ 2 / S ^ 2)) + f * (-π * ((a + 1) ^ 2 / S ^ 2)) =
      -π * (((a + f) ^ 2 + f * (1 - f)) / S ^ 2) := by ring
  rw [e, neg_mul, neg_mul, neg_le_neg_iff]
  have : f * (1 - f) ≤ 1 / 4 := by nlinarith [sq_nonneg (f - 1 / 2)]
  have := pi_pos
  gcongr

/-- A small shift is paid for by a slightly smaller width. -/
theorem shift_sq_le {S x y e : ℝ} (hS : 0 < S) (hx : 0 < x) (hx1 : x < 1) (he : |e| ≤ x * S) :
    (y + e) ^ 2 / S ^ 2 ≤ y ^ 2 / (S * (1 - x)) ^ 2 + (x ^ 2 + x / 2) := by
  have he2 : e ^ 2 ≤ (x * S) ^ 2 := sq_le_sq' (abs_le.1 he).1 (abs_le.1 he).2
  have h1 : 2 * y * e ≤ 2 * x * y ^ 2 + x * S ^ 2 / 2 := by
    have : 2 * x * (2 * y * e) ≤ 2 * x * (2 * x * y ^ 2 + x * S ^ 2 / 2) := by
      nlinarith [sq_nonneg (2 * x * y - e)]
    exact le_of_mul_le_mul_left this (by positivity)
  have hx' : 0 < 1 - x := by linarith
  have h2 : (1 + 2 * x) * y ^ 2 / S ^ 2 ≤ y ^ 2 / (S * (1 - x)) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 + 2 * x) * (1 - x) ^ 2 ≤ 1 := by nlinarith [mul_pos hx hx]
    calc (1 + 2 * x) * y ^ 2 * (S * (1 - x)) ^ 2
        = ((1 + 2 * x) * (1 - x) ^ 2) * (y ^ 2 * S ^ 2) := by ring
      _ ≤ 1 * (y ^ 2 * S ^ 2) := by gcongr
      _ = _ := one_mul _
  refine le_trans ?_ (add_le_add h2 le_rfl)
  rw [div_add' _ _ _ (by positivity)]
  gcongr
  nlinarith

theorem eps1_six : eps1 6 ≤ 1 / 2 ^ 151 := by
  refine (eps1_le_two_pow (k := 160) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num

theorem Pr_word_lt {F : ℕ} (hF : F ≤ 2 ^ 64) :
    Pr (PMF.uniformOfFintype (BitVec 64)) (fun w => w.toNat < F) =
      ENNReal.ofReal ((F : ℝ) / 2 ^ 64) := by
  classical
  have hc : Fintype.card (BitVec 64) = 2 ^ 64 := by
    rw [Fintype.card_congr (BitVec.equivFin (m := 64)).toEquiv, Fintype.card_fin]
  have hF' : Fintype.card {w : BitVec 64 | w.toNat < F} = F := by
    refine Eq.trans ?_ (Fintype.card_fin F)
    refine Fintype.card_congr ⟨fun w => ⟨w.1.toNat, w.2⟩,
      fun i => ⟨BitVec.ofNatLT i.1 (i.2.trans_le hF), i.2⟩, fun w => ?_, fun i => ?_⟩
    · ext1; simp
    · ext1; simp
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply, hF', hc,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 ^ 64),
    Nat.cast_pow, Nat.cast_ofNat]

/-- Subtracting a bit that is 1 with probability `F / 2^64`. -/
theorem sub_coin_apply (p : PMF ℤ) (T : ℤ) {F : ℕ} (hF : F ≤ 2 ^ 64) (m : ℤ) :
    (p.bind fun x => (PMF.uniformOfFintype (BitVec 64)).map fun w =>
      x - T - if w.toNat < F then 1 else 0) m =
      ENNReal.ofReal (1 - (F : ℝ) / 2 ^ 64) * p (m + T) +
        ENNReal.ofReal ((F : ℝ) / 2 ^ 64) * p (m + T + 1) := by
  classical
  have h1 := Pr_word_lt hF
  have h0 : Pr (PMF.uniformOfFintype (BitVec 64)) (fun w => ¬ w.toNat < F) =
      ENNReal.ofReal (1 - (F : ℝ) / 2 ^ 64) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ← h1, ENNReal.ofReal_one, ← Pr_add_not _ (fun w : BitVec 64 => w.toNat < F),
      ENNReal.add_sub_cancel_left (by rw [h1]; exact ENNReal.ofReal_ne_top)]
  rw [bind_map_comm, PMF.bind_apply, ← h0, ← h1, Pr_eq_tsum, Pr_eq_tsum, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine tsum_congr fun w => ?_
  have key (u : ℤ) : (p.map fun x => x - T - u) m = p (m + T + u) := by
    have := map_injective_apply p (f := fun x => x - T - u) (fun a b h => by simpa using h) (m + T + u)
    rwa [show m + T + u - T - u = m by ring] at this
  rw [key]
  split_ifs with h
  · rw [zero_mul, zero_add]
  · rw [zero_mul, add_zero, add_zero]

/-- The top `κ` bits and the next 64 bits of the 128-bit fraction `c` give `2^κ centred c` to within `2^-64`. -/
theorem centred_split {κ : ℕ} (hκ : κ ≤ 64) (c : ℕ) :
    |((c / 2 ^ (64 - κ) % 2 ^ 64 : ℕ) : ℝ) / 2 ^ 64 - (2 ^ κ * centred c -
      (((c / 2 ^ (128 - κ) : ℕ) - 2 ^ κ * (c / 2 ^ 127 : ℕ) : ℤ) : ℝ))| ≤ 1 / 2 ^ 64 := by
  have e1 : c / 2 ^ (128 - κ) = c / 2 ^ (64 - κ) / 2 ^ 64 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
  have e2 : (2 : ℝ) ^ κ * 2 ^ (64 - κ) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have h1 := Nat.div_add_mod (c / 2 ^ (64 - κ)) (2 ^ 64)
  have h2 := Nat.div_add_mod c (2 ^ (64 - κ))
  have h3 := Nat.mod_lt c (Nat.two_pow_pos (64 - κ))
  rw [e1, centred]
  generalize c / 2 ^ (64 - κ) / 2 ^ 64 = t at *
  generalize c / 2 ^ (64 - κ) % 2 ^ 64 = F at *
  generalize c % 2 ^ (64 - κ) = r at *
  generalize c / 2 ^ 127 = b
  rw [← h1] at h2
  have h2' : (c : ℝ) = 2 ^ (64 - κ) * (2 ^ 64 * t + F) + r := by exact_mod_cast h2.symm
  have h3' : (r : ℝ) ≤ 2 ^ (64 - κ) := by exact_mod_cast h3.le
  have hr : (2 : ℝ) ^ κ * r ≤ 2 ^ 64 := by rw [← e2]; gcongr
  have hr0 : 0 ≤ (2 : ℝ) ^ κ * r := by positivity
  have h4 : (2 : ℝ) ^ κ * c = 2 ^ 64 * (2 ^ 64 * t + F) + 2 ^ κ * r := by
    rw [h2', mul_add, ← mul_assoc, e2]
  push_cast
  rw [mul_sub, ← mul_div_assoc, h4, abs_le]
  constructor <;> linarith

/-- The ideal law of the fine sample `2^κ k + i` is at least `2^-κ` times `P i k`. -/
theorem fine_le {κ : ℕ} (P : Fin (2 ^ κ) → PMF ℤ) (k : ℤ) (i : Fin (2 ^ κ)) :
    ((2 ^ κ : ℕ) : ℝ≥0∞)⁻¹ * P i k ≤
      ((PMF.uniformOfFintype (Fin (2 ^ κ))).bind fun i => (P i).map fun k : ℤ => 2 ^ κ * k + (i : ℕ))
        (2 ^ κ * k + (i : ℕ)) := by
  rw [PMF.bind_apply]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum i)
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin,
    map_injective_apply (P i) (f := fun k : ℤ => 2 ^ κ * k + (i : ℕ)) fun a b h => by simpa using h]

theorem ofReal_div_le_dGauss {s : ℝ} (hs : 6 ≤ s) (c : ℝ) (x : ℤ) :
    ENNReal.ofReal (exp (-π * ((x - c) ^ 2 / s ^ 2)) / (s * (1 + eps1 6))) ≤ dGauss s c x := by
  have := eps1_nonneg 6
  rw [dGauss_apply (by linarith), ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv]
  exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 (tsum_rho_one_dim (by norm_num) hs c).2)

theorem mass_bound {A x ε : ℝ} (hA : 0 ≤ A) (hx0 : 0 ≤ x) (hx : x ≤ 1) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 ≤ exp (-A) / (1 + ε) * ((1 - x) * (1 - ε)) + (A + x + 2 * ε) := by
  have hE : 1 - A ≤ exp (-A) := by linarith [add_one_le_exp (-A)]
  have hE0 := exp_pos (-A)
  have hE1 : exp (-A) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hr : 1 - 2 * ε ≤ (1 - ε) / (1 + ε) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hr1 : (1 - ε) / (1 + ε) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have e : exp (-A) / (1 + ε) * ((1 - x) * (1 - ε)) = exp (-A) * ((1 - x) * ((1 - ε) / (1 + ε))) := by
    ring
  rw [e]
  generalize (1 - ε) / (1 + ε) = r at *
  generalize exp (-A) = E at *
  have h2 : (1 - x) * r ≤ 1 := by nlinarith
  have h3 : 1 - x - 2 * ε ≤ (1 - x) * r := by nlinarith
  nlinarith

/-- Rounding an exact Gaussian of width `S` gives the ideal coset law of width `S / 2^κ`, up to `cosetErr`. -/
theorem cosetRound_close {κ : ℕ} (hκ1 : 1 ≤ κ) (hκ : κ ≤ 64) (ct : ℕ) {c err S : ℝ}
    (hc : |c - centred ct| ≤ err) (hS : 6 * 2 ^ κ ≤ S) :
    Close (ENNReal.ofReal (cosetErr κ S err))
      ((dGauss S 0).bind fun x => (PMF.uniformOfFintype (BitVec 64)).map fun w =>
        cosetRound κ ct x w)
      (cosetIdeal κ (S / 2 ^ κ) c) := by
  have hπ := pi_pos
  have hK : (2 : ℝ) ≤ 2 ^ κ := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have hS0 : 0 < S := by linarith
  have herr : 0 ≤ err := (abs_nonneg _).trans hc
  set x := (1 / 2 ^ 64 + 2 ^ κ * err) / S with hxdef
  have hx0 : 0 < x := by positivity
  have hErr : cosetErr κ S err = π / (4 * S ^ 2) + 4 * x + 1 / 2 ^ 150 := by
    rw [cosetErr, hxdef]; ring
  rw [hErr]
  rcases le_or_gt (1 / 4) x with hx | hx
  · refine (Close.one _ _).mono (ENNReal.one_le_ofReal.2 ?_)
    have : 0 ≤ π / (4 * S ^ 2) := by positivity
    have : (0 : ℝ) ≤ 1 / 2 ^ 150 := by positivity
    linarith
  set F := ct / 2 ^ (64 - κ) % 2 ^ 64 with hF
  have hFle : F ≤ 2 ^ 64 := (Nat.mod_lt _ (by positivity)).le
  set top : ℤ := (ct / 2 ^ (128 - κ) : ℕ) - 2 ^ κ * (ct / 2 ^ 127 : ℕ) with htop
  have hsplit := centred_split hκ ct
  rw [← hF, ← htop] at hsplit
  set f : ℝ := (F : ℝ) / 2 ^ 64 with hf
  have hf0 : 0 ≤ f := by positivity
  have hf1 : f ≤ 1 := by rw [hf, div_le_one (by positivity)]; exact_mod_cast hFle
  have he : |f - (2 ^ κ * c - top)| ≤ x * S := by
    rw [hxdef, div_mul_cancel₀ _ hS0.ne']
    calc |f - (2 ^ κ * c - top)|
        = |(f - (2 ^ κ * centred ct - top)) - 2 ^ κ * (c - centred ct)| := by congr 1; ring
      _ ≤ |f - (2 ^ κ * centred ct - top)| + |2 ^ κ * (c - centred ct)| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_of_pos (a := (2 : ℝ) ^ κ) (by positivity)]; gcongr
  have hhalf : (2 : ℝ) ^ (κ - 1) = 2 ^ κ / 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, κ = j + 1 := ⟨κ - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hε0 := eps1_nonneg 6
  have hε := eps1_six
  -- both sides are the quotient by 2^κ of a law on the fine grid
  have hreal : ((dGauss S 0).bind fun x => (PMF.uniformOfFintype (BitVec 64)).map fun w =>
      cosetRound κ ct x w) = ((dGauss S 0).bind fun x => (PMF.uniformOfFintype (BitVec 64)).map
        fun w => x - (top - 2 ^ (κ - 1)) - if w.toNat < F then 1 else 0).map (· / 2 ^ κ) := by
    rw [map_bind_map]
    refine congrArg _ (funext fun x => congrArg (PMF.map · _) (funext fun w => ?_))
    simp only [cosetRound, ← hF, ← htop]
    congr 1; ring
  have hideal : cosetIdeal κ (S / 2 ^ κ) c =
      ((PMF.uniformOfFintype (Fin (2 ^ κ))).bind fun i =>
        (dGauss (S / 2 ^ κ) (1 / 2 - (i : ℕ) / 2 ^ κ - c)).map fun k : ℤ => 2 ^ κ * k + (i : ℕ)).map
        (· / 2 ^ κ) := by
    rw [map_bind_map, cosetIdeal]
    refine congrArg _ (funext fun i => ?_)
    rw [eq_comm]; convert PMF.map_id _ with k
    have : ((i : ℕ) : ℤ) < 2 ^ κ := by exact_mod_cast i.2
    rw [add_comm, Int.add_mul_ediv_left _ _ (by positivity),
      Int.ediv_eq_zero_of_lt (by positivity) this, zero_add, id]
  rw [hreal, hideal]
  refine Close.map ?_ _
  set A := π * (1 / (4 * S ^ 2) + (x ^ 2 + x / 2)) with hA
  have hA0 : 0 ≤ A := by positivity
  set μ : ℝ := 2 ^ κ / 2 - 2 ^ κ * c with hμ
  have hx1 : 0 < 1 - x := by linarith
  refine close_of_common (fun m : ℤ => ENNReal.ofReal (exp (-A) / (S * (1 + eps1 6))) *
    rho ((m - μ) ^ 2 / (S * (1 - x)) ^ 2)) (fun m => ?_) (fun m => ?_) ?_
  · rw [sub_coin_apply _ _ hFle, ← hf]
    refine le_trans ?_ (add_le_add
      (mul_le_mul' le_rfl (ofReal_div_le_dGauss (by linarith) 0 _))
      (mul_le_mul' le_rfl (ofReal_div_le_dGauss (by linarith) 0 _)))
    rw [rho, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul hf0, ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity))
        (by positivity), ← mul_div_assoc (1 - f), ← mul_div_assoc f, ← add_div, div_mul_eq_mul_div]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    have hj := exp_mix_le hS0 hf0 hf1 (m + (top - 2 ^ κ / 2))
    push_cast
    rw [hhalf, sub_zero, sub_zero]
    refine le_trans ?_ hj
    rw [← exp_add, exp_le_exp]
    have hs := shift_sq_le (y := m - μ) hS0 hx0 (by linarith) he
    rw [show (m : ℝ) - μ + (f - (2 ^ κ * c - top)) = m + (top - 2 ^ κ / 2) + f by rw [hμ]; ring] at hs
    have := mul_le_mul_of_nonneg_left hs hπ.le
    rw [hA, add_div, show (1 / 4 : ℝ) / S ^ 2 = 1 / (4 * S ^ 2) by field_simp]
    linarith
  · obtain ⟨k, i, rfl⟩ : ∃ (k : ℤ) (i : Fin (2 ^ κ)), m = 2 ^ κ * k + (i : ℕ) := by
      have h0 : 0 ≤ m % 2 ^ κ := Int.emod_nonneg _ (by positivity)
      have h1 : m % 2 ^ κ < 2 ^ κ := Int.emod_lt_of_pos _ (by positivity)
      refine ⟨m / 2 ^ κ, ⟨(m % 2 ^ κ).toNat, by zify; rwa [Int.toNat_of_nonneg h0]⟩, ?_⟩
      rw [Int.toNat_of_nonneg h0, Int.mul_ediv_add_emod]
    refine le_trans ?_ (fine_le _ k i)
    refine le_trans ?_ (mul_le_mul' le_rfl
      (ofReal_div_le_dGauss (by rw [le_div_iff₀ (by positivity)]; exact hS) _ _))
    rw [rho, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have e1 : ((k : ℝ) - (1 / 2 - (i : ℕ) / 2 ^ κ - c)) ^ 2 / (S / 2 ^ κ) ^ 2 =
        (2 ^ κ * k + (i : ℕ) - μ) ^ 2 / S ^ 2 := by rw [hμ]; field_simp; ring
    have e2 (z : ℝ) : ((2 : ℝ) ^ κ)⁻¹ * (z / (S / 2 ^ κ * (1 + eps1 6))) =
        z / (S * (1 + eps1 6)) := by field_simp
    rw [e1, e2, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← exp_add, exp_le_exp]
    have : (2 ^ κ * k + (i : ℕ) - μ : ℝ) ^ 2 / S ^ 2 ≤
        (2 ^ κ * k + (i : ℕ) - μ) ^ 2 / (S * (1 - x)) ^ 2 := by
      gcongr; nlinarith
    have := mul_le_mul_of_nonneg_left this hπ.le
    linarith
  · rw [ENNReal.tsum_mul_left]
    have h6 : 6 ≤ S * (1 - x) := by nlinarith
    have hε1 : eps1 6 ≤ 1 := hε.trans (by norm_num)
    refine le_trans ?_ (add_le_add
      (mul_le_mul' le_rfl (tsum_rho_one_dim (by norm_num) h6 μ).1) le_rfl)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))) (by positivity),
      ENNReal.one_le_ofReal]
    have hm := mass_bound hA0 hx0.le (by linarith) hε0 hε1
    have e3 : exp (-A) / (S * (1 + eps1 6)) * (S * (1 - x) * (1 - eps1 6)) =
        exp (-A) / (1 + eps1 6) * ((1 - x) * (1 - eps1 6)) := by field_simp
    have e4 : A = π / (4 * S ^ 2) + π * (x ^ 2 + x / 2) := by rw [hA]; ring
    have h5 : π * (x ^ 2 + x / 2) ≤ 4 * (x ^ 2 + x / 2) := by gcongr; exact pi_le_four
    have h7 : (1 : ℝ) / 2 ^ 150 = 2 * (1 / 2 ^ 151) := by norm_num
    rw [e3]
    nlinarith

end Sylvanite.Sample
