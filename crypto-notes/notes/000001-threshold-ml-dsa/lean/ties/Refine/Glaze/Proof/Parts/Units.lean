import Refine.Glaze.Proof.Parts.Score
/-! # The score against the model's reals -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Real Finset

/-- ln 2 within 2^-139. -/
theorem log_two_close : |Real.log 2 - 966106166171702452789019208761976768099343 / 2 ^ 140| ≤ 1 / 2 ^ 139 := by
  have z : |Real.log 2 - ∑ i ∈ range 142, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1)| ≤ 2⁻¹ ^ (142 + 1) / 2⁻¹ := by
    have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num [abs_of_pos]) 142
    have e : Real.log (1 - 1 / 2) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_half, one_div, abs_le] at h
    exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  have q : |∑ i ∈ range 142, (2⁻¹ : ℚ) ^ (i + 1) / (i + 1) - 966106166171702452789019208761976768099343 / 2 ^ 140| ≤ 1 / 2 ^ 140 := by
    decide +kernel
  have s : |∑ i ∈ range 142, (2⁻¹ : ℝ) ^ (i + 1) / (i + 1) - 966106166171702452789019208761976768099343 / 2 ^ 140| ≤ 1 / 2 ^ 140 := by
    have := (Rat.cast_le (K := ℝ)).2 q
    push_cast at this
    exact this
  rw [abs_le] at z s ⊢
  constructor <;> linarith [z.1, z.2, s.1, s.2]
theorem log_two_lo : (966106166171702452789019208761976768099341 : ℝ) / 2 ^ 140 ≤ Real.log 2 := by
  have := abs_le.1 log_two_close; norm_num at this ⊢; linarith [this.1]
theorem log_two_hi : Real.log 2 ≤ (966106166171702452789019208761976768099345 : ℝ) / 2 ^ 140 := by
  have := abs_le.1 log_two_close; norm_num at this ⊢; linarith [this.2]
theorem log_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem near_real {r x : ℤ} {s : ℕ} (hs : 1 ≤ s) (n : |2 ^ s * r - x| ≤ 2 ^ (s - 1)) : |(r : ℝ) - x / 2 ^ s| ≤ 1 / 2 := by
  have p : (0 : ℝ) < 2 ^ s := by positivity
  have e : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
  have : |(2 : ℝ) ^ s * r - x| ≤ 2 ^ (s - 1) := by exact_mod_cast n
  rw [show (r : ℝ) - x / 2 ^ s = (2 ^ s * r - x) / 2 ^ s by field_simp, abs_div, abs_of_pos p, div_le_iff₀ p]
  linarith
theorem rounded_real (x : ℤ) {s : ℕ} (hs : 1 ≤ s) : |(rounded x s : ℝ) - x / 2 ^ s| ≤ 1 / 2 := near_real hs (rounded_near x s hs)
theorem roundedUp_real (x : ℤ) {s : ℕ} (hs : 1 ≤ s) : |(roundedUp x s : ℝ) - x / 2 ^ s| ≤ 1 / 2 :=
  near_real hs (roundedUp_near x s hs)
theorem abs_mul_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The units in a nat are 2^80 over the unit, within a half. -/
theorem perNat_close : |(Score.perNat : ℝ) - 2 ^ 80 / Glaze.unit| ≤ 1 / 2 := by
  have lo := log_two_lo
  have hi := log_two_hi
  have p := log_pos
  rw [Glaze.unit, div_div_eq_mul_div, Score.perNat, abs_le]
  constructor
  · rw [le_sub_comm, div_le_iff₀ p]; push_cast; linarith
  · rw [sub_le_comm, le_div_iff₀ p]; push_cast; linarith

theorem inUnits : InUnits := by
  intro θ z hθ hz
  have h : |θ| < 2 ^ 100 := hθ
  have a := abs_lt.1 h
  have b := abs_lt.1 hz
  have s : |θ * 2 ^ 14 + z - 2 ^ 65| ≤ 2 ^ 115 := (inUnits_le hθ hz).1
  have s' : |((θ * 2 ^ 14 + z - 2 ^ 65 : ℤ) : ℝ)| ≤ 2 ^ 115 := by exact_mod_cast s
  have r := rounded_real ((θ * 2 ^ 14 + z - 2 ^ 65) * Score.perNat) (s := 118) (by norm_num)
  have u := roundedUp_real (Score.inUnits θ z) (s := 56) (by norm_num)
  have m := abs_le.1 (abs_mul_le' s' perNat_close)
  have first : |(Score.inUnits θ z : ℝ) / 2 ^ 56 - (θ / 2 ^ 80 + z / 2 ^ 80 / 2 ^ 14 - 1 / 2 ^ 29) / Glaze.unit| ≤ 1 / 2 ^ 56 := by
    have e : ((θ : ℝ) / 2 ^ 80 + z / 2 ^ 80 / 2 ^ 14 - 1 / 2 ^ 29) / Glaze.unit =
        ((θ * 2 ^ 14 + z - 2 ^ 65 : ℤ) : ℝ) * (2 ^ 80 / Glaze.unit) / 2 ^ 174 := by push_cast; ring
    rw [e]
    rw [Int.cast_mul] at r
    change |(Score.inUnits θ z : ℝ) - _| ≤ _ at r
    generalize ((θ * 2 ^ 14 + z - 2 ^ 65 : ℤ) : ℝ) = X at r m
    generalize (2 : ℝ) ^ 80 / Glaze.unit = U at m
    have r := abs_le.1 r
    rw [abs_le]
    constructor <;> nlinarith [r.1, r.2, m.1, m.2]
  refine ⟨first, ?_⟩
  have f := abs_le.1 first
  have u := abs_le.1 u
  rw [abs_le]
  constructor <;> linarith [f.1, f.2, u.1, u.2]

theorem sq_vector (v : R) : sq v.toList = ∑ i : Fin 256, v[i] ^ 2 := by
  rw [sq, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by rw [List.length_ofFn, List.length_map, Vector.length_toList]) fun j j1 j2 => ?_)
  rw [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList, Fin.getElem_fin]
theorem real_inner_eq_mul (a b : ℝ) : inner ℝ a b = a * b := by simp [mul_comm]

/-- The model's padded score, in coordinates. -/
theorem model_padded {r : ℕ} (K : Glaze.Checked r) {S : ℝ} (hS : 0 < S) {b : ℤ} (kappa chal : R) (g : Fin 257 → ℝ)
    (hk : ∀ i, K.kappa i = (kappa[i] : ℤ) / S) (hb : K.len = b / S) :
    (K.party fun i => (chal[i] : ℤ)).padded (WithLp.toLp 2 g) =
      -(∑ i : Fin 256, ((intProduct kappa chal)[i] : ℤ) * g i.castSucc +
        √((b ^ 2 - sq (intProduct kappa chal).toList : ℤ)) * g (Fin.last 256) + b ^ 2 / (2 * S)) / S := by
  have kc : ∀ i, (K.party fun i => (chal[i] : ℤ)).kc i = ((intProduct kappa chal)[i] : ℤ) / S := fun i => by
    simp only [Glaze.Party.kc, Glaze.Checked.party, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Glaze.times, intProduct, Fin.getElem_fin, Vector.getElem_ofFn, hk]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  have nn : ‖(K.party fun i => (chal[i] : ℤ)).kc‖ ^ 2 = (sq (intProduct kappa chal).toList : ℤ) / S ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq_vector]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [kc, div_pow]
  have pad : (K.party fun i => (chal[i] : ℤ)).pad = √((b ^ 2 - sq (intProduct kappa chal).toList : ℤ)) / S := by
    have len : (K.party fun i => (chal[i] : ℤ)).len = b / S := hb
    rw [Glaze.Party.pad, nn, len, div_pow, ← sub_div, Real.sqrt_div' _ (sq_nonneg S), Real.sqrt_sq hS.le]
    push_cast; rfl
  have len : (K.party fun i => (chal[i] : ℤ)).len = b / S := hb
  rw [Glaze.Party.padded, len, Glaze.Party.key, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, pad, kc, real_inner_eq_mul]
  rw [neg_div, add_div, add_div, Finset.sum_div]
  have : ∑ i : Fin 256, (((intProduct kappa chal)[i] : ℤ) : ℝ) / S * g i.castSucc =
    ∑ i : Fin 256, (((intProduct kappa chal)[i] : ℤ) : ℝ) * g i.castSucc / S := Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  field_simp
  ring

/-- The errors of the padded score add up to less than one unit of 2^-80. -/
theorem errors {σ v N ϱ y dot β A H T : ℝ} (s0 : 0 < σ) (s1 : σ ≤ 1 / 2 ^ 18) (hi : |v - 2 ^ 126 * σ| ≤ 2)
    (root : |N - ϱ * 2 ^ 80| ≤ 1) (r0 : 0 ≤ ϱ) (r16 : ϱ ≤ 2 ^ 16) (yr : |y| ≤ 2 ^ 91) (dr : |dot| ≤ 2 ^ 115) (br : |β| ≤ 2 ^ 32)
    (r1 : |A - N * y / 2 ^ 80| ≤ 1 / 2) (r2 : |H - β * 2 ^ 32 * v / 2 ^ 79| ≤ 1 / 2)
    (r3 : |T - (dot + A + H) * v / 2 ^ 126| ≤ 1 / 2) :
    |-T / 2 ^ 80 - -(dot / 2 ^ 80 + ϱ * (y / 2 ^ 80) + β * σ / 2) * σ| ≤ 1 / 2 ^ 80 := by
  have s : |σ| ≤ 1 / 2 ^ 18 := by rwa [abs_of_pos s0]
  have m1 := abs_le.1 (abs_mul_le' root yr)
  have m2 := abs_le.1 (abs_mul_le' br hi)
  have m3 := abs_le.1 (abs_mul_le' (A := 2 ^ 16) (by rwa [abs_of_nonneg r0]) yr)
  have m4 := abs_le.1 (abs_mul_le' br s)
  have r1 := abs_le.1 r1
  have r2 := abs_le.1 r2
  have r3 := abs_le.1 r3
  have dr := abs_le.1 dr
  have near : |(dot + A + H) - (dot + ϱ * y + β * σ * 2 ^ 79)| ≤ 2 ^ 12 :=
    abs_le.2 ⟨by linarith [m1.1, m1.2, m2.1, m2.2, r1.1, r2.1], by linarith [m1.1, m1.2, m2.1, m2.2, r1.2, r2.2]⟩
  have size : |dot + A + H| ≤ 2 ^ 116 := by
    have := abs_le.1 near
    exact abs_le.2 ⟨by linarith [this.1, m3.1, m4.1, dr.1], by linarith [this.2, m3.2, m4.2, dr.2]⟩
  have m5 := abs_le.1 (abs_mul_le' size hi)
  have m6 := abs_le.1 (abs_mul_le' near s)
  rw [abs_le]
  constructor <;> linarith [m5.1, m5.2, m6.1, m6.2, r3.1, r3.2]

theorem padsAsModel : PadsAsModel := by
  intro r K S inverse b kappa chal x hS hi h0 hb hk hl hx hs
  have S0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  rw [model_padded K S0 kappa chal _ hk hl]
  generalize intProduct kappa chal = kc at hs ⊢
  have inv : 0 < 1 / S ∧ 1 / S ≤ 1 / 2 ^ 18 := ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hS⟩
  have e126 : (2 : ℝ) ^ 126 / S = 2 ^ 126 * (1 / S) := by ring
  rw [e126] at hi
  have hi' := abs_le.1 hi
  have room : (0 : ℤ) ≤ b ^ 2 - sq kc.toList := by omega
  have b2 : b ^ 2 ≤ (2 ^ 16) ^ 2 := pow_le_pow_left₀ h0 hb.le 2
  have k : ∀ i : Fin 256, |kc[i]| ≤ 2 ^ 16 := fun i => abs_le_sq (by norm_num) (hs.trans b2) (by simp)
  have g : ∀ i : ℕ, |x.g[i]!| ≤ 2 ^ 91 := get_le_sq (by norm_num) (hx.2.2.2.trans (by norm_num))
  have d : |∑ i : Fin 256, kc[i] * x.g[i.val]!| ≤ 2 ^ 115 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ (2 ^ 16 * 2 ^ 91) fun i _ => abs_mul_le (k i) (g i)).trans (by simp)
  have dsum : ∑ i : Fin 256, ((kc[i] : ℤ) : ℝ) * ((x.g[(Fin.castSucc i).val]! : ℤ) / 2 ^ 80) =
      ((∑ i : Fin 256, kc[i] * x.g[i.val]! : ℤ) : ℝ) / 2 ^ 80 := by
    push_cast; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_castSucc]; ring
  rw [dsum, Fin.val_last]
  simp only [Score.padded]
  generalize ∑ i : Fin 256, kc[i] * x.g[i.val]! = dot at d
  have g' := g 256
  generalize x.g[256]! = y at g'
  have s0 := sq_nonneg' kc.toList
  -- The root.
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le room
  have n32 : n ≤ 2 ^ 32 := by omega
  rw [hn, Int.toNat_natCast]
  have root : |(Nat.sqrt (n * 2 ^ 160) : ℝ) - √((n : ℤ) : ℝ) * 2 ^ 80| ≤ 1 ∧ √((n : ℤ) : ℝ) ≤ 2 ^ 16 := by
    have e : √((n * 2 ^ 160 : ℕ) : ℝ) = √((n : ℤ) : ℝ) * 2 ^ 80 := by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity), show ((2 ^ 160 : ℕ) : ℝ) = (2 ^ 80) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity), Int.cast_natCast]
    have l := Real.nat_sqrt_le_real_sqrt (a := n * 2 ^ 160)
    have u := Real.real_sqrt_le_nat_sqrt_succ (a := n * 2 ^ 160)
    rw [e] at l u
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
    exact_mod_cast (show n ≤ (2 ^ 16) ^ 2 by omega)
  have r0 := Real.sqrt_nonneg ((n : ℤ) : ℝ)
  have r1 := rounded_real ((Nat.sqrt (n * 2 ^ 160) : ℤ) * y) (s := 80) (by norm_num)
  have r2 := rounded_real (b ^ 2 * 2 ^ 32 * inverse) (s := 79) (by norm_num)
  generalize rounded ((Nat.sqrt (n * 2 ^ 160) : ℤ) * y) 80 = A at r1 ⊢
  generalize rounded (b ^ 2 * 2 ^ 32 * inverse) 79 = H at r2 ⊢
  have r3 := rounded_real ((dot + A + H) * inverse) (s := 126) (by norm_num)
  generalize rounded ((dot + A + H) * inverse) 126 = T at r3 ⊢
  have yr : |(y : ℝ)| ≤ 2 ^ 91 := by exact_mod_cast g'
  have dr : |(dot : ℝ)| ≤ 2 ^ 115 := by exact_mod_cast d
  have br : |(b : ℝ) ^ 2| ≤ 2 ^ 32 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast b2
  have e2 : (b : ℝ) ^ 2 / (2 * S) = b ^ 2 * (1 / S) / 2 := by field_simp
  rw [e2, div_eq_mul_one_div _ S, Int.cast_neg]
  simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at r1 r2 r3 root r0 ⊢
  exact errors inv.1 inv.2 hi root.1 r0 root.2 yr dr br r1 r2 r3

end Refine.Glaze
