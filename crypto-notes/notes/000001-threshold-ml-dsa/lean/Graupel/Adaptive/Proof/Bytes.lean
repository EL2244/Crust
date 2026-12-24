import Graupel.Adaptive.Statement.Coins
import Graupel.Adaptive.Proof.Table
import Graupel.Adaptive.Proof.Prices
import Graupel.Proof.Smudging
import Common.Tools.Given
/-! # One party's draw with its coins, against a remainder, an exact Gaussian and bytes drawn afterwards -/
noncomputable section
namespace Graupel.Adaptive
open Classical Real Finset Function Common Common.Gauss
open scoped ENNReal
variable {β γ : Type}

theorem le_bind (p : PMF β) (f : β → PMF γ) (b : β) (c : γ) : p b * f b c ≤ p.bind f c := by
  rw [PMF.bind_apply]; exact ENNReal.le_tsum (f := fun b => p b * f b c) b
theorem le_map (p : PMF β) (f : β → γ) (b : β) : p b ≤ p.map f (f b) := by
  rw [PMF.map_apply]; exact le_trans (by simp) (ENNReal.le_tsum b)
theorem ratioLe_map {p : PMF β} {q : PMF γ} {f : β → γ} {k : ℝ≥0∞} (inj : Injective f) (h : ∀ b, p b ≤ k * q (f b)) :
    RatioLe k (p.map f) q := fun c => by
  by_cases e : ∃ b, f b = c
  · obtain ⟨b, rfl⟩ := e; rw [Lock.map_apply_injective _ inj]; exact h b
  · rw [PMF.map_apply, ENNReal.tsum_eq_zero.2 fun b => if_neg fun q => e ⟨b, q.symm⟩]; exact zero_le

/-! ## Completing the square along the weights -/
def steady : (n : ℕ) → (Fin (n + 1) → ℕ) → Bool
  | 0, k => k 0 = 1
  | n + 1, k => ∑ j, k j ^ 2 ≤ 47 * ∑ j, Fin.init k j ^ 2 && steady n (Fin.init k)
theorem steady_pos : ∀ {n : ℕ} {k : Fin (n + 1) → ℕ}, steady n k → (1 : ℝ) ≤ ∑ j, (k j : ℝ) ^ 2
  | 0, k, h => by simp only [steady, decide_eq_true_eq] at h; simp [h]
  | n + 1, k, h => by
    simp only [steady, Bool.and_eq_true] at h
    rw [Fin.sum_univ_castSucc]
    exact (steady_pos h.2).trans (le_add_of_nonneg_right (sq_nonneg _))
/-- The normal density of deviation c. -/
def density (c x : ℝ) : ℝ := rho c x / (c * √(2 * π))

theorem gauss_le_density {s : ℝ} (hs : 0 < s) (x : ℤ) : gauss s 0 x ≤ .ofReal (density s x) := by
  rw [gauss_apply hs.ne', sub_zero]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (rho_pos ..).le (by positivity) (le_theta_zero hs))

theorem parts_le {s δ : ℝ} (hs : 0 < s) (hδ : ∀ w, s ^ 2 ≤ 47 * w ^ 2 → 0 < w → delta w ≤ δ) (δ0 : 0 ≤ δ) :
    ∀ (n : ℕ) (k : Fin (n + 1) → ℕ) (v : Fin (n + 1) → ℤ), steady n k →
    ∏ j, gauss s 0 (v j) ≤ .ofReal ((1 + δ) ^ n * density (s * √(∑ j, (k j : ℝ) ^ 2)) (∑ j, k j * v j : ℤ)) *
      parts s n k (∑ j, k j * v j) v
  | 0, k, v, h => by
    simp only [steady, decide_eq_true_eq] at h
    have : v = fun _ => v 0 := funext fun j => by rw [Fin.fin_one_eq_zero j]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, univ_eq_empty, prod_empty, sum_empty, h, parts, Nat.cast_one, one_pow,
      add_zero, sqrt_one, mul_one, one_mul, pow_zero, ← this, PMF.pure_apply_self]
    exact gauss_le_density hs _
  | n + 1, k, v, h => by
    simp only [steady, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := parts_le hs hδ δ0 n (Fin.init k) (Fin.init v) h.2
    have V1 := steady_pos h.2
    have le : ∑ j, (k j : ℝ) ^ 2 ≤ 47 * ∑ j, (Fin.init k j : ℝ) ^ 2 := by exact_mod_cast h.1
    have eW : ∑ j, (k j : ℝ) ^ 2 = ∑ j, (Fin.init k j : ℝ) ^ 2 + (k (.last _) : ℝ) ^ 2 := Fin.sum_univ_castSucc _
    have eD : ∑ j, k j * v j = ∑ j, Fin.init k j * Fin.init v j + k (.last _) * v (.last _) := Fin.sum_univ_castSucc _
    have step : gauss (s * √((∑ j, (k j : ℝ) ^ 2 - k (.last _) ^ 2) / ∑ j, (k j : ℝ) ^ 2))
        (k (.last _) * (∑ j, k j * v j : ℤ) / ∑ j, (k j : ℝ) ^ 2) (v (.last _)) *
        parts s n (Fin.init k) (∑ j, k j * v j - k (.last _) * v (.last _)) (Fin.init v) ≤
        parts s (n + 1) k (∑ j, k j * v j) v := by
      refine le_trans (mul_le_mul_right ?_ _) (le_bind _ _ (v (.last _)) v)
      have := le_map (parts s n (Fin.init k) (∑ j, k j * v j - k (.last _) * v (.last _)))
        (fun w => (Fin.snoc w (v (.last _)) : Fin (n + 2) → ℤ)) (Fin.init v)
      rwa [Fin.snoc_init_self] at this
    refine le_trans ?_ (mul_le_mul_right step _)
    rw [Fin.prod_univ_castSucc, ← mul_assoc, show ∑ j, k j * v j - k (.last _) * v (.last _) =
      ∑ j, Fin.init k j * Fin.init v j by rw [eD]; ring]
    refine (mul_le_mul' ih (gauss_le_density hs _)).trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_left ?_ _
    rw [eW] at le
    rw [eD, eW, add_sub_cancel_right]
    clear step ih eD eW h
    generalize ∑ j, (Fin.init k j : ℝ) ^ 2 = V at *
    generalize ∑ j, (Fin.init k j : ℤ) * Fin.init v j = D at *
    generalize v (.last _) = x
    generalize k (.last _) = c at *
    have W0 : 0 < V + (c : ℝ) ^ 2 := by positivity
    have q : 0 < √(2 * π) := by positivity
    have sV := sq_sqrt (show 0 ≤ V by linarith)
    have sW := sq_sqrt W0.le
    have pV : 0 < √V := sqrt_pos.2 (by linarith)
    have pW : 0 < √(V + c ^ 2) := sqrt_pos.2 W0
    rw [sqrt_div (by linarith)]
    have w0 : 0 < s * (√V / √(V + c ^ 2)) := by positivity
    have t := (theta_mem w0 le_rfl (c * (D + c * x : ℤ) / (V + c ^ 2))).2
    have t0 := theta_pos w0 (c * (D + c * x : ℤ) / (V + c ^ 2))
    have d := hδ _ (by rw [mul_pow, div_pow, sV, sW, mul_left_comm, ← mul_div_assoc]
                       exact le_mul_of_one_le_right (sq_nonneg s) ((one_le_div W0).2 le)) w0
    have e : rho (s * √V) D * rho s x = rho (s * √(V + c ^ 2)) (D + c * x : ℤ) *
        rho (s * (√V / √(V + c ^ 2))) (x - c * (D + c * x : ℤ) / (V + c ^ 2)) := by
      rw [rho, rho, rho, rho, ← exp_add, ← exp_add, mul_pow, mul_pow, mul_pow, div_pow, sV, sW]
      congr 1; push_cast; field_simp; ring
    have r1 := rho_pos (s * √V) D
    have r2 := rho_pos (s * √(V + c ^ 2)) (D + c * x : ℤ)
    have r3 := rho_pos (s * (√V / √(V + c ^ 2))) (x - c * (D + c * x : ℤ) / (V + c ^ 2))
    rw [gauss_apply w0.ne', density, density, density, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left r3.le t0 (t.trans (by gcongr : _ ≤ s * (√V / √(V + c ^ 2)) * √(2 * π) * (1 + δ))))
      (by positivity)))
    rw [mul_assoc, div_mul_div_comm, e]
    field_simp
    ring

/-! ## The rounding -/
theorem roundGrid_eq (k : ℕ) (C d : ℤ) : roundGrid k C d = ⌊((C : ℝ) + d + 2 ^ k / 2) / 2 ^ k⌋ := by
  have a : ⌊(C : ℝ) / 2 ^ k⌋ = C / 2 ^ k := by simpa using Int.floor_div_natCast (C : ℝ) (2 ^ k)
  have b : (C : ℝ) = 2 ^ k * (C / 2 ^ k : ℤ) + (C % 2 ^ k : ℤ) := by exact_mod_cast (Int.mul_ediv_add_emod C (2 ^ k)).symm
  rw [roundGrid, a, ← Int.floor_intCast_add]; congr 1
  generalize ((C / 2 ^ k : ℤ) : ℝ) = u, ((C % 2 ^ k : ℤ) : ℝ) = v at b
  rw [b]; field_simp; ring
theorem roundCoin_remainder (k : ℕ) (C d : ℤ) : (2 ^ k : ℝ≥0∞)⁻¹ ≤ roundCoin k (2 ^ k * roundGrid k C d - C - d) := by
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have h := Int.floor_eq_iff.1 (roundGrid_eq k C d).symm
  rw [le_div_iff₀ p, div_lt_iff₀ p] at h
  generalize roundGrid k C d = y at *
  have a : 2 * (2 ^ k * y - C - d) ≤ 2 ^ k := by
    rw [← Int.cast_le (R := ℝ)]; push_cast; linarith [h.1]
  have b : -2 ^ k < 2 * (2 ^ k * y - C - d) := by
    rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [h.2]
  have q : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
  generalize 2 ^ k * y - C - d = e at *
  obtain ⟨i, rfl⟩ : ∃ i : Fin (2 ^ k), e = 2 ^ k / 2 - i.val := ⟨⟨(2 ^ k / 2 - e).toNat, by omega⟩, by simp only; omega⟩
  exact le_trans (by simp) (le_map (unif (Fin (2 ^ k))) (fun i => (2 ^ k / 2 - i.val : ℤ)) i)

theorem density_le {σ : ℝ} (hσ : 2 ≤ σ) (k : ℕ) (C e y : ℤ) : ENNReal.ofReal (density (σ * 2 ^ k) (2 ^ k * y - C - e : ℤ)) ≤
    .ofReal (1 + 1 / 2 ^ 112) * ((2 ^ k : ℝ≥0∞)⁻¹ * gauss σ (((C + e : ℤ) : ℝ) / 2 ^ k) y) := by
  have s0 : 0 < σ := by linarith
  have d : delta σ ≤ 1 / 2 ^ 112 := delta_le_pow 112 0 1 s0 le_rfl (by norm_num) (by norm_num) (by push_cast; nlinarith)
  have t := (theta_mem s0 le_rfl (((C + e : ℤ) : ℝ) / 2 ^ k)).2
  have t0 := theta_pos s0 (((C + e : ℤ) : ℝ) / 2 ^ k)
  have r := rho_pos σ (y - ((C + e : ℤ) : ℝ) / 2 ^ k)
  have q : rho (σ * 2 ^ k) (2 ^ k * y - C - e : ℤ) = rho σ (y - ((C + e : ℤ) : ℝ) / 2 ^ k) := by
    unfold rho; congr 1; push_cast; field_simp; ring
  have p : 0 < √(2 * π) := by positivity
  rw [gauss_apply s0.ne', density, q, show (2 ^ k : ℝ≥0∞) = .ofReal (2 ^ k) by simp [ENNReal.ofReal_pow],
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left r.le t0 (t.trans (by gcongr : _ ≤ σ * √(2 * π) * (1 + 1 / 2 ^ 112)))) (by positivity))
    (by positivity)))
  field_simp

/-! ## One party -/
theorem kind_ne (d : Noise) : kind d ≠ .blind := by cases d <;> nofun
theorem kind_bits (d : Noise) : (kind d).bits = d.bits := by cases d <;> rfl
theorem kind_place {d : Noise} : kind d = .place ↔ d = .lock := by cases d <;> simp [kind]
theorem value_eq (d : Noise) (u : NoiseBytes) : d.value u = ∑ j : Fin 20, (kind d).weights.getD j 0 * tableScan (u j) := by
  cases d <;> rfl
theorem steady_kind (d : Noise) : steady 19 fun j => (kind d).weights.getD j 0 := by cases d <;> decide +kernel
theorem norm_kind (d : Noise) : 13.2 * √(∑ j : Fin 20, ((kind d).weights.getD j 0 : ℝ) ^ 2) = (kind d).deviation * 2 ^ d.bits := by
  have e : ∑ j : Fin 20, (kind d).weights.getD j 0 ^ 2 = ((kind d).weights.map (· ^ 2)).sum := by cases d <;> decide +kernel
  have e' : ((kind d).weights.map fun k : ℕ => (k : ℝ) ^ 2).sum = (((kind d).weights.map (· ^ 2)).sum : ℕ) := by
    rw [Nat.cast_list_sum, List.map_map]; simp [comp_def]
  rw [NoiseDraw.deviation, chainDeviation, e', ← e, kind_bits, div_mul_cancel₀ _ (by positivity)]
  push_cast; rfl
theorem two_le_kind (d : Noise) : 2 ≤ (kind d).deviation := by
  have a := least_le (kind_ne d)
  have b : 4 ≤ least (kind d) := by cases d <;> norm_num [kind, least]
  nlinarith [deviation_nonneg (kind d)]

theorem scan_split (u : Fin 16 → Fin 256) :
    unif _ u = tableDraw 13.2 155 16 (tableScan u) * given (unif _) (tableScan · = tableScan u) u := by
  have e : tableDraw 13.2 155 16 (tableScan u) = (unif _).toOuterMeasure {x | tableScan x = tableScan u} := by
    rw [tableDraw_eq, ← PMF.toOuterMeasure_apply_singleton]; exact PMF.toOuterMeasure_map_apply ..
  have z : (unif _).toOuterMeasure {x | tableScan x = tableScan u} ≠ 0 :=
    event_ne_zero_iff.2 ⟨u, rfl, PMF.mem_support_uniformOfFintype u⟩
  rw [given_apply z, if_pos rfl, e, mul_left_comm, ENNReal.mul_inv_cancel z (event_ne_top _ _), mul_one]

/-- A remainder, an exact Gaussian around the centre that it moves, and bytes for the noise that these fix. -/
def joint (d : Noise) (C : ℤ) : PMF (ℤ × ℤ × NoiseBytes) := (roundCoin d.bits).bind fun e =>
  (gauss (kind d).deviation (((C + e : ℤ) : ℝ) / 2 ^ d.bits)).bind fun y =>
    (bytesFor d (2 ^ d.bits * y - C - e)).map fun u => (e, y, u)
def drawn (d : Noise) (C : ℤ) (u : NoiseBytes) : ℤ × ℤ × NoiseBytes :=
  (2 ^ d.bits * roundGrid d.bits C (d.value u) - C - d.value u, roundGrid d.bits C (d.value u), u)

theorem joint_ratio (d : Noise) (C : ℤ) : RatioLe (.ofReal (exp (1 / 2 ^ 98))) ((unif _).map (drawn d C)) (joint d C) := by
  refine ratioLe_map (fun u v h => congrArg (·.2.2) h) fun u => ?_
  set y := roundGrid d.bits C (d.value u)
  set e := 2 ^ d.bits * y - C - d.value u with he
  have eD : 2 ^ d.bits * y - C - e = d.value u := by rw [he]; ring
  have a := parts_le (s := 13.2) (δ := 1 / 2 ^ 104) (by norm_num) (fun w h p =>
    delta_le_pow 104 0 1 p le_rfl (by norm_num) (by norm_num) (by push_cast; linarith)) (by norm_num) 19 _
    (fun j => tableScan (u j)) (steady_kind d)
  rw [norm_kind, ← value_eq, ENNReal.ofReal_mul (by norm_num)] at a
  have b := density_le (two_le_kind d) d.bits C e y
  rw [eD] at b
  have c : ∏ j, tableDraw 13.2 155 16 (tableScan (u j)) ≤ .ofReal (1 + 1.1 / 2 ^ 103) ^ 20 * ∏ j, gauss 13.2 0 (tableScan (u j)) := by
    refine (prod_le_prod' fun j _ => ((Table.draw_near (by norm_num)).mono (ENNReal.ofReal_le_ofReal Table.D_le)) _).trans ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have f := le_bind (parts 13.2 19 (fun j => (kind d).weights.getD j 0) (d.value u))
    (fun x => each 20 fun j => given (unif _) (tableScan · = x j)) (fun j => tableScan (u j)) u
  rw [each_apply] at f
  have g := (mul_le_mul_right ((mul_le_mul_right (le_map (bytesFor d (2 ^ d.bits * y - C - e)) (fun u => (e, y, u)) u) _).trans
    (le_bind (gauss (kind d).deviation (((C + e : ℤ) : ℝ) / 2 ^ d.bits))
      (fun y => (bytesFor d (2 ^ d.bits * y - C - e)).map fun u => (e, y, u)) y _)) _).trans
    (le_bind (roundCoin d.bits) (fun e => (gauss (kind d).deviation (((C + e : ℤ) : ℝ) / 2 ^ d.bits)).bind fun y =>
      (bytesFor d (2 ^ d.bits * y - C - e)).map fun u => (e, y, u)) e (e, y, u))
  rw [eD] at g
  have n : ENNReal.ofReal (1 + 1.1 / 2 ^ 103) ^ 20 * .ofReal ((1 + 1 / 2 ^ 104) ^ 19) * .ofReal (1 + 1 / 2 ^ 112) ≤
      .ofReal (exp (1 / 2 ^ 98)) := by
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_trans (by norm_num) (add_one_le_exp _))
  rw [Lock.unif_each, each_apply]
  simp only [scan_split (u _), prod_mul_distrib]
  calc _ ≤ _ * (_ * (_ * ((2 ^ d.bits : ℝ≥0∞)⁻¹ * _)) * _) * _ :=
        mul_le_mul_left (c.trans (mul_le_mul_right (a.trans (mul_le_mul_left (mul_le_mul_right b _) _)) _)) _
    _ = _ * _ * _ * ((2 ^ d.bits : ℝ≥0∞)⁻¹ * (_ * (_ * _))) := by ring
    _ ≤ _ := mul_le_mul' n ((mul_le_mul' (roundCoin_remainder d.bits C (d.value u)) (mul_le_mul_right f _)).trans g)

end Graupel.Adaptive
