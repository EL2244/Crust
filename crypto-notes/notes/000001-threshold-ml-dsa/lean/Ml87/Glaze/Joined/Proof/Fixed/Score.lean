import Ml87.Glaze.Joined.Proof.Fixed.Lines
-- A copy of `Glaze.Joined.Proof.Fixed.Score` at the constants of ML-DSA-87.
/-! # The widened score in integers -/
noncomputable section
namespace Glaze.Game.Joined.Fix
open Real Finset JointTest JointTest.Proof Fixed.Latent
open Fixed (at80)
open Fixed.Score (errors mul_le' inUnits_near)
open Pingo.Scores.Twist (root_err)
open scoped RealInnerProductSpace
variable {L : Line} {κ : Fin 128 → ℤ} {c : Chal} {x : Common.Pair}

/-- The padded score on the scale `S`, in coordinates. -/
def plain (L : Line) (κ : Fin 128 → ℤ) (c : Chal) (g : Vec 257) : ℝ := -(∑ t, (polyMul (selfAdjoint κ) c t : ℤ) * g t.castSucc +
  √(L.b ^ 2 - ∑ t, polyMul (selfAdjoint κ) c t ^ 2 : ℤ) * g (Fin.last 256) + L.b ^ 2 * (1 / L.scale) / 2) * (1 / L.scale)
theorem widened_eq (h : L ∈ lines) (g : Vec 257) : L.widened x κ c g = plain L κ c g + (L.B ^ 2 / 2 + L.Ct) - L.t * ‖g‖ ^ 2 / 2 := by
  have S := (Rip.lineFacts h).scale
  have s1 := (root_mem h).1
  have r := sq_sqrt (show 0 ≤ 1 + L.t by linarith [(Rip.lineFacts h).t.1])
  have kc (t : Fin 256) : ((L.checked x κ).party fun k => c k).kc t = (polyMul (selfAdjoint κ) c t : ℤ) / (L.scale * √(1 + L.t)) := by
    show Matrix.mulVec (times (L.checked x κ).kappa) (fun k => (c k : ℝ)) t = _
    simp only [polyMul, times, Matrix.mulVec, dotProduct, Line.checked]
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  have len : ((L.checked x κ).party fun k => c k).len = L.b / (L.scale * √(1 + L.t)) := div_div ..
  have pad : ((L.checked x κ).party fun k => c k).pad = √(L.b ^ 2 - ∑ t, polyMul (selfAdjoint κ) c t ^ 2 : ℤ) / (L.scale * √(1 + L.t)) := by
    simp only [Party.pad, EuclideanSpace.real_norm_sq_eq, kc, len, div_pow, ← sum_div, ← sub_div]
    rw [sqrt_div' _ (sq_nonneg _), sqrt_sq (by positivity)]
    push_cast; rfl
  have mul (a b : ℝ) : ⟪a, b⟫ = a * b := by simp [mul_comm]
  rw [Line.widened, Party.padded, len, Party.key, PiLp.inner_apply, Fin.sum_univ_castSucc, plain, Line.Ct, Line.B]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, pad, kc, mul, PiLp.smul_apply, smul_eq_mul]
  rw [sum_congr rfl fun t _ => show (polyMul (selfAdjoint κ) c t : ℤ) / (L.scale * √(1 + L.t)) * (√(1 + L.t) * g t.castSucc) = (polyMul (selfAdjoint κ) c t : ℤ) * g t.castSucc / L.scale by field_simp,
    ← sum_div, div_pow _ (_ * _), mul_pow, r]
  have : 0 < 1 + L.t := by linarith [(Rip.lineFacts h).t.1]
  field_simp
  ring
/-- The program against the exact score at the same latent. -/
theorem padded_near (h : L ∈ lines) (room : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ L.b ^ 2) {g : Fin 257 → ℤ} (hg : ‖at80 g‖ ≤ 24) :
    |L.padded κ g c / 2 ^ 80 - plain L κ c (at80 g)| ≤ 1 / 2 ^ 80 := by
  obtain ⟨S0, S, b2⟩ := (consts h).small
  have inv := (consts h).plain
  rw [plain, Line.padded, ← Check.b_eq h]
  generalize polyMul (selfAdjoint κ) c = k at *
  generalize (ln126 * L.follow.m₀ / (6 * 2 ^ 21) : ℤ) = v at *
  have y (i : Fin 257) : |(g i : ℝ)| ≤ 2 ^ 91 := by
    have : |(g i : ℝ) / 2 ^ 80| ≤ 24 := (PiLp.norm_apply_le (at80 g) i).trans hg
    rw [abs_div, abs_of_pos (a := (2 : ℝ) ^ 80) (by positivity), div_le_iff₀ (by positivity)] at this
    exact this.trans (by norm_num)
  have room' : ∑ t, (k t : ℝ) ^ 2 ≤ L.b ^ 2 := by exact_mod_cast room
  have d : |((∑ t, k t * g t.castSucc : ℤ) : ℝ)| ≤ 2 ^ 115 := by
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 16 * 2 ^ 91) fun t _ => mul_le' ?_ (y _)).trans (by simp; norm_num))
    refine abs_le.2 (abs_le_of_sq_le_sq' ?_ (by norm_num))
    linarith [single_le_sum (f := fun t => (k t : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)]
  rw [show ∑ t, (k t : ℝ) * at80 g t.castSucc = ((∑ t, k t * g t.castSucc : ℤ) : ℝ) / 2 ^ 80 by
    push_cast; rw [sum_div]; exact sum_congr rfl fun t _ => (mul_div_assoc ..).symm]
  have n0 : 0 ≤ L.b ^ 2 - ∑ t, k t ^ 2 := sub_nonneg.2 room
  have n1 : ((L.b ^ 2 - ∑ t, k t ^ 2 : ℤ) : ℝ) ≤ (2 ^ 16) ^ 2 := by
    push_cast
    linarith [sum_nonneg fun t (_ : t ∈ univ) => sq_nonneg (k t : ℝ)]
  generalize L.b ^ 2 - ∑ t, k t ^ 2 = n at *
  obtain ⟨w0, w1, w2⟩ := root_err (n * 2 ^ 160)
  rw [max_eq_left (by positivity)] at w1 w2
  have e : ((n * 2 ^ 160 : ℤ) : ℝ) = (√n * 2 ^ 80) ^ 2 := by
    rw [mul_pow, sq_sqrt (by exact_mod_cast n0)]; push_cast; ring
  generalize (n * 2 ^ 160).sqrt = N at *
  have N0 : (0 : ℝ) ≤ N := by exact_mod_cast w0
  have u1 : (N : ℝ) ≤ √n * 2 ^ 80 := (abs_le_of_sq_le_sq' (by rw [← e]; exact_mod_cast w1) (by positivity)).2
  have u2 : √n * 2 ^ 80 ≤ (N : ℝ) + 1 := (abs_le_of_sq_le_sq' (by rw [← e]; exact_mod_cast w2.le) (by positivity)).2
  have r1 := nearest_err (N * g (Fin.last 256)) (s := 80) (by norm_num)
  have r2 := nearest_err (L.b ^ 2 * 2 ^ 32 * v) (s := 79) (by norm_num)
  generalize Spec.nearest (N * g (Fin.last 256)) 80 = A at *
  generalize Spec.nearest (L.b ^ 2 * 2 ^ 32 * v) 79 = H at *
  generalize ∑ t, k t * g t.castSucc = dot at *
  have r3 := nearest_err ((dot + A + H) * v) (s := 126) (by norm_num)
  generalize Spec.nearest ((dot + A + H) * v) 126 = T at *
  simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_neg] at r1 r2 r3 ⊢
  exact errors S0 S inv (abs_le.2 ⟨by linarith, by linarith⟩)
    ((abs_of_nonneg (sqrt_nonneg _)).trans_le (sqrt_le_iff.2 ⟨by norm_num, n1⟩)) (y _) d ((abs_of_nonneg (sq_nonneg _)).trans_le b2) r1 r2 r3
theorem scoreProgram (h : L ∈ lines) (pass : L.Passes x κ) (fit : Fit c) {g : ℤ × (Fin 257 → ℤ)} {g' : Vec 257} (n1 : ‖g'‖ ≤ 23.6) (n2 : ‖at80 g.2 - g'‖ ≤ 1.8 * 2⁻¹ ^ 64)
    (rad : |g.1 / 2 ^ 64 - ‖g'‖| ≤ 2⁻¹ ^ 64) : let θ := L.wider κ g c
    |θ / 2 ^ 80 - L.widened x κ c g'| ≤ 2⁻¹ ^ 65 ∧ ∀ z : ℤ, |z| ≤ 12 * 2 ^ 80 → |Spec.inUnits θ z / 2 ^ 56 - (θ / 2 ^ 80 + 2⁻¹ ^ 14 * (z / 2 ^ 80) - 2⁻¹ ^ 29) / unit| ≤ 2⁻¹ ^ 56 := by
  intro θ
  obtain ⟨s1, s2⟩ := root_mem h
  have B := (Rip.lineFacts h).B; have t := (Rip.lineFacts h).t
  have a := padded_near h (Rip.room h pass fit) (g := g.2) (by linarith [norm_sub_norm_le (at80 g.2) g'])
  have ok := (keyCheck' _ _ _ _ _ _ (Rip.inRange h) pass.2 (fit_admissible fit)).1
  have k : √(1 + L.t) * ‖(Rip.partyAt L x κ c).key‖ ≤ 0.15 := ((le_div_iff₀' (by linarith)).1
    (abs_le_of_sq_le_sq' ((Party.norm_key_sq _ ok).trans_le le_rfl) (div_nonneg (by linarith) (by linarith) : 0 ≤ L.B / √(1 + L.t))).2).trans B.2
  have inner (v : Vec 257) : |⟪(Rip.partyAt L x κ c).key, √(1 + L.t) • v⟫| ≤ 0.15 * ‖v‖ := (abs_real_inner_le_norm ..).trans (by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), ← mul_assoc, mul_comm ‖_‖]; exact mul_le_mul_of_nonneg_right k (norm_nonneg _))
  have b := (inner (at80 g.2 - g')).trans (mul_le_mul_of_nonneg_left n2 (by norm_num))
  have d := (inner g').trans (mul_le_mul_of_nonneg_left n1 (by norm_num))
  have e₁ := widened_eq (x := x) (κ := κ) (c := c) h (at80 g.2)
  have e₂ := widened_eq (x := x) (κ := κ) (c := c) h g'
  have lift := abs_le.1 (consts h).lift
  have half := (consts h).half
  have r₁ := nearest_err (g.1 * 2 ^ 16 * g.1) (s := 64) (by norm_num)
  have r₂ := nearest_err (Spec.nearest (g.1 * 2 ^ 16 * g.1) 64 * L.follow.halfT) (s := 96) (by norm_num)
  have eθ : (θ : ℝ) = L.padded κ g.2 c + L.follow.lift - Spec.nearest (Spec.nearest (g.1 * 2 ^ 16 * g.1) 64 * L.follow.halfT) 96 := by exact_mod_cast rfl
  generalize Spec.nearest (Spec.nearest (g.1 * 2 ^ 16 * g.1) 64 * L.follow.halfT) 96 = q at *
  generalize Spec.nearest (g.1 * 2 ^ 16 * g.1) 64 = p at *
  push_cast at r₁ r₂
  have g0 := norm_nonneg g'
  have sq : |(p : ℝ) / 2 ^ 80 - ‖g'‖ ^ 2| ≤ 47.3 * 2⁻¹ ^ 64 := by
    have := mul_le' rad (show |g.1 / 2 ^ 64 + ‖g'‖| ≤ 47.21 from abs_le.2 ⟨by linarith [(abs_le.1 rad).1], by linarith [(abs_le.1 rad).2]⟩)
    rw [mul_comm, ← sq_sub_sq, abs_le] at this
    rw [abs_le] at r₁ ⊢
    constructor <;> linarith [this.1, this.2, r₁.1, r₁.2]
  have big : |(p : ℝ) / 2 ^ 80| ≤ 600 := abs_le.2 ⟨by nlinarith [(abs_le.1 sq).1], by nlinarith [(abs_le.1 sq).2]⟩
  have m₁ := abs_le.1 (mul_le' big half)
  have m₂ := abs_le.1 (mul_le' sq (show |L.t| ≤ 0.0012 from abs_le.2 ⟨by linarith, t.2⟩))
  have m₃ : L.t * ‖g'‖ ^ 2 ≤ 1 ∧ 0 ≤ L.t * ‖g'‖ ^ 2 := ⟨(mul_le_mul t.2 (pow_le_pow_left₀ g0 n1 2) (by positivity) (by norm_num)).trans (by norm_num), mul_nonneg (by linarith) (sq_nonneg _)⟩
  have log : 0 ≤ log (1 + L.t) ∧ log (1 + L.t) ≤ 0.0012 := ⟨log_nonneg (by linarith), (log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
  have len : (Rip.partyAt L x κ c).len ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg (by linarith) (by linarith)) ((len_le (x := x) (κ := κ) h).trans (by norm_num))
  rw [smul_sub, inner_sub_right] at b
  simp only [Line.widened, Party.padded] at e₁ e₂
  rw [abs_le] at a b d r₂
  have main : |(θ : ℝ) / 2 ^ 80 - (-⟪(Rip.partyAt L x κ c).key, √(1 + L.t) • g'⟫ - (Rip.partyAt L x κ c).len ^ 2 / 2 - L.t * ‖g'‖ ^ 2 / 2 + 257 / 2 * Real.log (1 + L.t))| ≤ 2⁻¹ ^ 65 :=
    abs_le.2 ⟨by linarith [a.1, b.2, lift.1, r₂.2, m₁.2, m₂.2], by linarith [a.2, b.1, lift.2, r₂.1, m₁.1, m₂.1]⟩
  refine ⟨main, fun z hz => inUnits_near ?_ ?_⟩
  · rw [abs_le] at main ⊢
    constructor <;> linarith [main.1, main.2, d.1, d.2, sq_nonneg (Rip.partyAt L x κ c).len]
  · exact_mod_cast hz.trans (by norm_num : (12 : ℤ) * 2 ^ 80 ≤ 2 ^ 84)

end Glaze.Game.Joined.Fix
