import Ml87.Glaze.Centred.Game.Proof.Fixed.LatentProgram
import Ml87.Glaze.Centred.Game.Proof.Fixed.CentreKey
-- A copy of `Glaze.Centred.Game.Proof.Fixed.ScoreProgram` at the constants of ML-DSA-87.
/-! # Samplers in fixed point: score and dither in integers -/
noncomputable section
namespace Glaze.Game.Fixed
namespace Score
open Real Finset JointTest Latent
open Pingo.Scores.Twist (root_err)
open scoped RealInnerProductSpace

theorem log_two_mem : (966106166171702452789019208761976768099341 : ℝ) / 2 ^ 140 ≤ log 2 ∧
    log 2 ≤ (966106166171702452789019208761976768099345 : ℝ) / 2 ^ 140 := by
  have z : |Real.log 2 - ∑ i ∈ range 142, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1)| ≤ 2⁻¹ ^ (142 + 1) / 2⁻¹ := by
    have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num [abs_of_pos]) 142
    have e : Real.log (1 - 1 / 2) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_half, one_div, abs_le] at h
    exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  have q : |∑ i ∈ range 142, (2⁻¹ : ℚ) ^ (i + 1) / (i + 1) - 966106166171702452789019208761976768099343 / 2 ^ 140| ≤ 1 / 2 ^ 140 := by
    decide +kernel
  have s := (Rat.cast_le (K := ℝ)).2 q
  push_cast at s
  rw [abs_le] at z s
  constructor <;> linarith [z.1, z.2, s.1, s.2]
theorem mul_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Score plus dither in units. -/
theorem inUnits_near {θ z : ℤ} (h : |(θ : ℝ)| ≤ 2 ^ 84) (hz : |(z : ℝ)| ≤ 2 ^ 84) :
    |Spec.inUnits θ z / 2 ^ 56 - (θ / 2 ^ 80 + 2⁻¹ ^ 14 * (z / 2 ^ 80) - 2⁻¹ ^ 29) / unit| ≤ 2⁻¹ ^ 56 := by
  have c : |(719126489148627781855033222098769391 : ℝ) - 2 ^ 80 / unit| ≤ 1 / 2 := by
    have p := log_pos one_lt_two
    rw [unit, div_div_eq_mul_div, abs_le, le_sub_comm, sub_le_comm, div_le_iff₀ p, le_div_iff₀ p]
    constructor <;> linarith [log_two_mem.1, log_two_mem.2]
  have s : |(θ : ℝ) * 2 ^ 14 + z - 2 ^ 65| ≤ 2 ^ 99 := by
    rw [abs_le] at *
    constructor <;> linarith [h.1, h.2, hz.1, hz.2]
  have r := abs_le.1 (nearest_err ((θ * 2 ^ 14 + z - 2 ^ 65) * 719126489148627781855033222098769391) (s := 118) (by norm_num))
  have m := abs_le.1 (mul_le' s c)
  rw [show ((θ : ℝ) / 2 ^ 80 + 2⁻¹ ^ 14 * (z / 2 ^ 80) - 2⁻¹ ^ 29) / unit = (θ * 2 ^ 14 + z - 2 ^ 65) * (2 ^ 80 / unit) / 2 ^ 174 by ring,
    Spec.inUnits]
  generalize Spec.nearest _ 118 = y at r
  generalize (2 : ℝ) ^ 80 / unit = U at m
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at r
  generalize (θ : ℝ) * 2 ^ 14 + z - 2 ^ 65 = X at r m
  rw [abs_le]
  constructor <;> linarith [r.1, r.2, m.1, m.2]

/-- The errors of the padded score add up to less than one unit of its last bit. -/
theorem errors {σ v N ϱ y dot β A H T : ℝ} (s0 : 0 < σ) (s1 : σ ≤ 1 / 2 ^ 18) (hi : |v - 2 ^ 126 * σ| ≤ 2)
    (root : |N - ϱ * 2 ^ 80| ≤ 1) (r16 : |ϱ| ≤ 2 ^ 16) (yr : |y| ≤ 2 ^ 91) (dr : |dot| ≤ 2 ^ 115) (br : |β| ≤ 2 ^ 32)
    (r1 : |A - N * y / 2 ^ 80| ≤ 1 / 2) (r2 : |H - β * 2 ^ 32 * v / 2 ^ 79| ≤ 1 / 2)
    (r3 : |T - (dot + A + H) * v / 2 ^ 126| ≤ 1 / 2) :
    |-T / 2 ^ 80 - -(dot / 2 ^ 80 + ϱ * (y / 2 ^ 80) + β * σ / 2) * σ| ≤ 1 / 2 ^ 80 := by
  have s : |σ| ≤ 1 / 2 ^ 18 := by rwa [abs_of_pos s0]
  have m1 := abs_le.1 (mul_le' root yr)
  have m2 := abs_le.1 (mul_le' br hi)
  have m3 := abs_le.1 (mul_le' r16 yr)
  have m4 := abs_le.1 (mul_le' br s)
  have r1 := abs_le.1 r1
  have r2 := abs_le.1 r2
  have r3 := abs_le.1 r3
  have dr := abs_le.1 dr
  have near : |(dot + A + H) - (dot + ϱ * y + β * σ * 2 ^ 79)| ≤ 2 ^ 12 :=
    abs_le.2 ⟨by linarith [m1.1, m1.2, m2.1, m2.2, r1.1, r2.1], by linarith [m1.1, m1.2, m2.1, m2.2, r1.2, r2.2]⟩
  have size : |dot + A + H| ≤ 2 ^ 116 := by
    have := abs_le.1 near
    exact abs_le.2 ⟨by linarith [this.1, m3.1, m4.1, dr.1], by linarith [this.2, m3.2, m4.2, dr.2]⟩
  have m5 := abs_le.1 (mul_le' size hi)
  have m6 := abs_le.1 (mul_le' near s)
  rw [abs_le]
  constructor <;> linarith [m5.1, m5.2, m6.1, m6.2, r3.1, r3.2]

variable {ρ : Row} {κ : Fin 128 → ℤ} {c : Chal}
/-- The scale, its inverse at 126 bits, and the length. -/
theorem sizes (h : ρ ∈ rows) : 2 ^ 18 ≤ ρ.scale ∧ (0 ≤ ρ.B ∧ ρ.B ≤ 0.129) ∧ (ρ.b : ℝ) ^ 2 ≤ 2 ^ 32 ∧
    |((58966440806378323534486035691038621100 * ρ.m₀ / (9 ^ 6 * 6) : ℤ) : ℝ) - 2 ^ 126 * (1 / ρ.scale)| ≤ 2 := by
  obtain ⟨m1, m2, m3⟩ := (by decide +kernel : ∀ ρ ∈ rows, 1 ≤ ρ.m₀ ∧ ρ.m₀ ≤ 12 ∧ 702 * ρ.bt ≤ 100000 * ρ.m₀) ρ h
  have m1 : (1 : ℝ) ≤ ρ.m₀ := by exact_mod_cast m1
  have m2 : (ρ.m₀ : ℝ) ≤ 12 := by exact_mod_cast m2
  have m3 : (702 * ρ.bt : ℝ) ≤ 100000 * ρ.m₀ := by exact_mod_cast m3
  obtain ⟨l1, l2⟩ := log_two_mem
  have a1 := mul_le_mul_of_nonneg_left l1 (zero_le_one.trans m1)
  have a2 := mul_le_mul_of_nonneg_left l2 (zero_le_one.trans m1)
  have p : 0 < ρ.m₀ * log 2 := by linarith
  have s0 := (Prem.rowFacts h).scale
  obtain ⟨B0, B1⟩ := Centre.len_mem h
  refine ⟨by rw [Row.scale, le_div_iff₀ p]; linarith, ⟨B0, B1⟩, ?_, ?_⟩
  · have b0 : (0 : ℝ) ≤ ρ.b := by have := mul_nonneg B0 s0.le; rwa [Row.B, div_mul_cancel₀ _ s0.ne'] at this
    refine (pow_le_pow_left₀ b0 ((Int.floor_le _).trans (?_ : _ ≤ (2 : ℝ) ^ 16)) 2).trans (by norm_num)
    rw [Row.scale, div_mul_eq_mul_div, div_div, div_le_iff₀ (by linarith)]
    linarith
  · have f1 := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le (58966440806378323534486035691038621100 * ρ.m₀) (b := 9 ^ 6 * 6) (by norm_num))
    have f2 := (Int.cast_lt (R := ℝ)).2
      (Int.lt_ediv_add_one_mul_self (58966440806378323534486035691038621100 * ρ.m₀) (b := 9 ^ 6 * 6) (by norm_num))
    generalize (58966440806378323534486035691038621100 * ρ.m₀ / (9 ^ 6 * 6) : ℤ) = v at *
    push_cast at f1 f2
    rw [Row.scale, one_div_div, abs_le]
    constructor <;> linarith
/-- The padded score in coordinates. -/
theorem padded_eq (h : 0 < ρ.scale) (x : Common.Pair) (g : Vec 257) : ((ρ.checked x κ).party fun k => c k).padded g =
    -(∑ t, (polyMul (selfAdjoint κ) c t : ℤ) * g t.castSucc +
      √(ρ.b ^ 2 - ∑ t, polyMul (selfAdjoint κ) c t ^ 2 : ℤ) * g (Fin.last 256) + ρ.b ^ 2 * (1 / ρ.scale) / 2) * (1 / ρ.scale) := by
  have kc (t : Fin 256) : ((ρ.checked x κ).party fun k => c k).kc t = (polyMul (selfAdjoint κ) c t : ℤ) / ρ.scale := by
    show Matrix.mulVec (times (ρ.checked x κ).kappa) (fun k => (c k : ℝ)) t = _
    simp only [polyMul, times, Matrix.mulVec, dotProduct, Row.checked]
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  have len : ((ρ.checked x κ).party fun k => c k).len = ρ.b / ρ.scale := rfl
  have pad : ((ρ.checked x κ).party fun k => c k).pad = √(ρ.b ^ 2 - ∑ t, polyMul (selfAdjoint κ) c t ^ 2 : ℤ) / ρ.scale := by
    simp only [Party.pad, EuclideanSpace.real_norm_sq_eq, kc, len, div_pow, ← sum_div, ← sub_div]
    rw [sqrt_div' _ (sq_nonneg _), sqrt_sq h.le]
    push_cast; rfl
  have mul (a b : ℝ) : ⟪a, b⟫ = a * b := by simp [mul_comm]
  rw [Party.padded, len, Party.key, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, pad, kc, mul, div_mul_eq_mul_div, ← sum_div]
  ring
/-- The program against the exact score at the same latent. -/
theorem padded_near (h : ρ ∈ rows) (x : Common.Pair) (room : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ ρ.b ^ 2) {g : Fin 257 → ℤ}
    (hg : ‖at80 g‖ ≤ 24) : |Spec.padded ρ κ g c / 2 ^ 80 - ((ρ.checked x κ).party fun k => c k).padded (at80 g)| ≤ 1 / 2 ^ 80 := by
  obtain ⟨S, -, b2, inv⟩ := sizes h
  have S0 : 0 < ρ.scale := lt_of_lt_of_le (by norm_num) S
  rw [padded_eq S0, Spec.padded]
  generalize polyMul (selfAdjoint κ) c = k at *
  generalize (58966440806378323534486035691038621100 * ρ.m₀ / (9 ^ 6 * 6) : ℤ) = v at *
  have y (i : Fin 257) : |(g i : ℝ)| ≤ 2 ^ 91 := by
    have : |(g i : ℝ) / 2 ^ 80| ≤ 24 := (PiLp.norm_apply_le (at80 g) i).trans hg
    rw [abs_div, abs_of_pos (a := (2 : ℝ) ^ 80) (by positivity), div_le_iff₀ (by positivity)] at this
    exact this.trans (by norm_num)
  have room' : ∑ t, (k t : ℝ) ^ 2 ≤ ρ.b ^ 2 := by exact_mod_cast room
  have d : |((∑ t, k t * g t.castSucc : ℤ) : ℝ)| ≤ 2 ^ 115 := by
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 16 * 2 ^ 91) fun t _ => mul_le' ?_ (y _)).trans (by simp; norm_num))
    refine abs_le.2 (abs_le_of_sq_le_sq' ?_ (by norm_num))
    linarith [single_le_sum (f := fun t => (k t : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)]
  rw [show ∑ t, (k t : ℝ) * at80 g t.castSucc = ((∑ t, k t * g t.castSucc : ℤ) : ℝ) / 2 ^ 80 by
    push_cast; rw [sum_div]; exact sum_congr rfl fun t _ => (mul_div_assoc ..).symm]
  have n0 : 0 ≤ ρ.b ^ 2 - ∑ t, k t ^ 2 := sub_nonneg.2 room
  have n1 : ((ρ.b ^ 2 - ∑ t, k t ^ 2 : ℤ) : ℝ) ≤ (2 ^ 16) ^ 2 := by
    push_cast
    linarith [sum_nonneg fun t (_ : t ∈ univ) => sq_nonneg (k t : ℝ)]
  generalize ρ.b ^ 2 - ∑ t, k t ^ 2 = n at *
  obtain ⟨w0, w1, w2⟩ := root_err (n * 2 ^ 160)
  rw [max_eq_left (by positivity)] at w1 w2
  have e : ((n * 2 ^ 160 : ℤ) : ℝ) = (√n * 2 ^ 80) ^ 2 := by
    rw [mul_pow, sq_sqrt (by exact_mod_cast n0)]; push_cast; ring
  generalize (n * 2 ^ 160).sqrt = N at *
  have N0 : (0 : ℝ) ≤ N := by exact_mod_cast w0
  have u1 : (N : ℝ) ≤ √n * 2 ^ 80 := (abs_le_of_sq_le_sq' (by rw [← e]; exact_mod_cast w1) (by positivity)).2
  have u2 : √n * 2 ^ 80 ≤ (N : ℝ) + 1 := (abs_le_of_sq_le_sq' (by rw [← e]; exact_mod_cast w2.le) (by positivity)).2
  have r1 := nearest_err (N * g (Fin.last 256)) (s := 80) (by norm_num)
  have r2 := nearest_err (ρ.b ^ 2 * 2 ^ 32 * v) (s := 79) (by norm_num)
  generalize Spec.nearest (N * g (Fin.last 256)) 80 = A at *
  generalize Spec.nearest (ρ.b ^ 2 * 2 ^ 32 * v) 79 = H at *
  generalize ∑ t, k t * g t.castSucc = dot at *
  have r3 := nearest_err ((dot + A + H) * v) (s := 126) (by norm_num)
  generalize Spec.nearest ((dot + A + H) * v) 126 = T at *
  simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_neg] at r1 r2 r3 ⊢
  exact errors (by positivity) (one_div_le_one_div_of_le (by norm_num) S) inv (abs_le.2 ⟨by linarith, by linarith⟩)
    ((abs_of_nonneg (sqrt_nonneg _)).trans_le (sqrt_le_iff.2 ⟨by norm_num, n1⟩)) (y _) d ((abs_of_nonneg (sq_nonneg _)).trans_le b2) r1 r2 r3
end Score
open Score JointTest.Proof
open scoped RealInnerProductSpace

theorem scoreProgram : ScoreProgram := by
  intro ρ h x κ c g g' pass fit n1 n2 θ
  obtain ⟨-, ⟨B0, B1⟩, -⟩ := sizes h
  have a := padded_near h x (Prem.room h pass.2 fit) (g := g) (by linarith [norm_sub_norm_le (at80 g) g'])
  have ok := (keyCheck' _ _ _ _ _ _ (Prem.inRange h) pass.2 (fit_admissible fit)).1
  have len : ((ρ.checked x κ).party fun k => c k).len = ρ.B := rfl
  generalize ((ρ.checked x κ).party fun k => c k) = P at *
  have k : ‖P.key‖ ≤ 0.129 := (abs_le_of_sq_le_sq' ((P.norm_key_sq ok).trans_le (by rw [len]; gcongr)) (by norm_num)).2
  have b := (abs_real_inner_le_norm P.key (at80 g - g')).trans (mul_le_mul k n2 (norm_nonneg _) (by norm_num))
  have d := (abs_real_inner_le_norm P.key g').trans (mul_le_mul k n1 (norm_nonneg _) (by norm_num))
  have e : ρ.B ^ 2 ≤ 1 := pow_le_one₀ B0 (by linarith)
  rw [inner_sub_right] at b
  change |(θ : ℝ) / 2 ^ 80 - _| ≤ _ at a
  simp only [Party.padded, len] at a ⊢
  rw [abs_le] at a b d
  refine ⟨abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩, fun z hz => inUnits_near ?_ ?_⟩
  · exact abs_le.2 ⟨by linarith [a.1, b.2, d.2], by linarith [a.2, b.1, d.1, sq_nonneg ρ.B]⟩
  · exact_mod_cast hz.trans (by norm_num : (12 : ℤ) * 2 ^ 80 ≤ 2 ^ 84)

end Glaze.Game.Fixed
