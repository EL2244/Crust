import Ogive.Proof.Integers.Count
import Common.Tools.Given
/-! # Lemma 2: the count of the program against the exact count -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Function Common Real
open scoped ENNReal
open AllLive (wt shift Filter)
namespace Score

theorem row_sizes : ∀ r ∈ Three.rows, r.ρ.g ∈ [3, 4] ∧ 0 < r.ρ.V ∧ r.ρ.bnd ≤ 1000 := by decide +kernel

theorem D₂_eq : Row.D₂ = ς * (log 2 / 2 ^ 65) := rfl
theorem D₂_sq : 1.4e-5 ≤ Row.D₂ ^ 2 ∧ Row.D₂ ^ 2 ≤ 1.5e-5 := by
  have l := log_two_gt_d9
  have u := log_two_lt_d9
  rw [D₂_eq, mul_pow, ς_sq, div_pow]
  constructor <;> nlinarith

/-- The argument of the root places the weight of the second pad value. -/
theorem room {ρ : Row} {S : ℤ} (hV : 0 < ρ.V) (hb : ρ.bnd ≤ 1000) (h0 : 0 ≤ S) (h1 : 2 ^ 118 ≤ ρ.square S) :
    1 ≤ (ρ.B ^ 2 - S / (288 * ρ.V)) / Row.D₂ ^ 2 ∧ (ρ.B ^ 2 - S / (288 * ρ.V)) / Row.D₂ ^ 2 ≤ 1025 := by
  obtain ⟨l, u⟩ := D₂_sq
  have V0 : (0 : ℝ) < ρ.V := by exact_mod_cast hV
  have S0 : (0 : ℝ) ≤ S := by exact_mod_cast h0
  have b0 : (0 : ℝ) ≤ ρ.bnd := Nat.cast_nonneg _
  have b1 : (ρ.bnd : ℝ) ≤ 1000 := by exact_mod_cast hb
  have k0 : (0 : ℝ) ≤ ρ.K2 := Nat.cast_nonneg _
  have k1 : (ρ.K2 : ℝ) * (225 * 10 ^ 6 * ρ.V) ≤ 2 ^ 128 := by
    exact_mod_cast (Nat.div_mul_le_self RS (225 * 10 ^ 6 * ρ.V)).trans (by unfold RS; norm_num)
  have m : (2 : ℝ) ^ 118 ≤ (288 * ρ.V * ρ.bnd ^ 2 - 10 ^ 8 * S) * ρ.K2 - 2 ^ 118 := by
    unfold Row.square Row.M0 at h1; exact_mod_cast h1
  have e : ρ.B ^ 2 - S / (288 * ρ.V) = (288 * ρ.V * ρ.bnd ^ 2 - 10 ^ 8 * S) / (288 * 10 ^ 8 * ρ.V) := by unfold Row.B; field_simp
  have b2 : (ρ.bnd : ℝ) ^ 2 ≤ 10 ^ 6 := by nlinarith
  have top : 288 * ρ.V * (ρ.bnd : ℝ) ^ 2 - 10 ^ 8 * S ≤ 288 * ρ.V * 10 ^ 6 := by nlinarith
  rw [e, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith), le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  generalize 288 * ρ.V * (ρ.bnd : ℝ) ^ 2 - 10 ^ 8 * S = M at *
  have M0 : 0 ≤ M := by by_contra c; nlinarith [not_le.1 c]
  have low : 2 ^ 119 * (225 * 10 ^ 6 * ρ.V) ≤ M * 2 ^ 128 := by
    nlinarith [mul_le_mul_of_nonneg_left k1 M0, mul_le_mul_of_nonneg_right m V0.le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right u V0.le, mul_le_mul_of_nonneg_right l V0.le]

/-- The exact count in the unit of the program. -/
theorem rounded_eq {g : ℕ} (hg : g ≤ 65) {m x : ℝ} (hx : 1 ≤ x / Row.D₂ ^ 2) :
    rounded g (m / (log 2 / 2 ^ 65) / 2 ^ (65 - g)) (ς * √(1 + √(x / Row.D₂ ^ 2 - 1) ^ 2) / 2 ^ (65 - g)) =
      rounded g (m / (log 2 / 2 ^ g)) (√x / (log 2 / 2 ^ g)) := by
  have l := log_pos one_lt_two
  have s := ς_pos
  have e : (2 : ℝ) ^ 65 = 2 ^ (65 - g) * 2 ^ g := by rw [← pow_add, Nat.sub_add_cancel hg]
  rw [sq_sqrt (by linarith), add_sub_cancel, sqrt_div' _ (sq_nonneg _), sqrt_sq (by rw [D₂_eq]; positivity), D₂_eq, e]
  congr 1 <;> field_simp

/-- The noise, given that it does not fail, against independent lanes. -/
theorem given_noise (h : NoiseLe) : noiseLaw.toOuterMeasure {x | x.isSome} ≠ 0 ∧
    RatioLe (.ofReal (exp (3 / 2 ^ 139))) (given noiseLaw (·.isSome)) (freeNoise.map some) := by
  have low : .ofReal (exp (-(3 / 2 ^ 139))) ≤ noiseLaw.toOuterMeasure {x | x.isSome} := by
    have c := event_compl noiseLaw {x | x.isSome}
    rw [show {x : Option Noise | x.isSome}ᶜ = {none} by ext x; cases x <;> simp, PMF.toOuterMeasure_apply_singleton] at c
    refine (ENNReal.add_le_add_iff_right (noiseLaw.apply_ne_top none)).1 ((add_le_add_right h.1 _).trans (le_of_le_of_eq ?_ c.symm))
    rw [show (1 / 2 ^ 138 : ℝ≥0∞) = .ofReal (1 / 2 ^ 138) by rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow (by norm_num)]; simp,
      ← ENNReal.ofReal_add (exp_pos _).le (by norm_num), ENNReal.ofReal_le_one, exp_neg, ← le_sub_iff_add_le, inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) (add_one_le_exp _)
  have z := ((ENNReal.ofReal_pos.2 (exp_pos _)).trans_le low).ne'
  refine ⟨z, fun x => ?_⟩
  cases x with
  | none => simp [given_apply z]
  | some ξ =>
    rw [← mean_ind_eq (freeNoise.map some), mean_map]
    simp only [Option.some.injEq, mean_ind_eq]
    refine (ratioLe_given_of_le low _).trans (mul_le_mul' ?_ (h.2 ξ))
    rw [← ENNReal.ofReal_inv_of_pos (exp_pos _), exp_neg, inv_inv]

theorem drawn {ξ} (h : some ξ ∈ noiseLaw.support) : ∃ b d, noise b d = some ξ :=
  let ⟨z, _, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h; ⟨z.1, z.2, e⟩
theorem some_noise (h : NoiseLe) : ∃ ξ, some ξ ∈ noiseLaw.support := by
  obtain ⟨x, s, m⟩ := event_ne_zero_iff.1 (given_noise h).1
  obtain ⟨ξ, rfl⟩ := Option.isSome_iff_exists.1 s
  exact ⟨ξ, m⟩

/-- The count on the noise of the program, for a program T that errs by under nine units on values that occur. -/
theorem given_close (noi : NoiseLe) (near : CountNear) {g : ℕ} (hg : g ∈ [3, 4]) {C w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 32) (T : ℤ → ℕ → ℤ)
    (hT : ∀ ξ, (∃ b d, noise b d = some ξ) → |T ξ.2.1 ξ.2.2 - (C - w * ξ.2.1 + 2 ^ (65 - g) * dither g (ξ.2.2 / 2 ^ 64))| < 9) :
    Close (8 * unit + 1 / 2 ^ 137 + 1 / 2 ^ 92 + 1 / 2 ^ 90)
      ((·.elim 0 fun ξ : Noise => (T ξ.2.1 ξ.2.2 - ξ.1) >>> (65 - g)) <$> given noiseLaw (·.isSome))
      (rounded g (C / 2 ^ (65 - g)) (ς * √(1 + w ^ 2) / 2 ^ (65 - g))) := by
  obtain ⟨T', near', same⟩ : ∃ T' : ℤ → ℕ → ℤ, (∀ j k, |T' j k - (C - w * j + 2 ^ (65 - g) * dither g (k / 2 ^ 64))| < 9) ∧
      ∀ ξ, (∃ b d, noise b d = some ξ) → T' ξ.2.1 ξ.2.2 = T ξ.2.1 ξ.2.2 := by
    refine ⟨fun j k => if ∃ i b d, noise b d = some (i, j, k) then T j k else round (C - w * j + 2 ^ (65 - g) * dither g (k / 2 ^ 64)),
      fun j k => ?_, fun ξ h => if_pos ⟨ξ.1, h⟩⟩
    dsimp only
    split_ifs with h
    · exact h.elim fun i h => hT (i, j, k) h
    · rw [abs_sub_comm]; exact (abs_sub_round _).trans_lt (by norm_num)
  have e : (·.elim 0 fun ξ : Noise => (T ξ.2.1 ξ.2.2 - ξ.1) >>> (65 - g)) <$> given noiseLaw (·.isSome) =
      (given noiseLaw (·.isSome)).map (·.elim 0 fun ξ => (T' ξ.2.1 ξ.2.2 - ξ.1) >>> (65 - g)) := ext_mean fun φ => by
    rw [mean_map', mean_map]
    refine mean_congr _ fun x hx => ?_
    cases x with
    | none => rfl
    | some ξ => simp only [Option.elim, same ξ (drawn (support_given_subset hx))]
  have u0 := unit_pos
  have ratio := (given_noise noi).2.map (·.elim 0 fun ξ => (T' ξ.2.1 ξ.2.2 - ξ.1) >>> (65 - g))
  rw [PMF.map_comp] at ratio
  refine ⟨by positivity, e ▸ (ratio_before (by norm_num) ratio (near g hg C w T' w0 w1 fun j k _ _ => near' j k).2).trans (exp_mono ?_)⟩
  linarith

theorem count_close (prog : Program) (noi : NoiseLe) (near : CountNear) {r : Three.Line} (hr : r ∈ Three.rows) {y : Pair} {o X}
    (size : (∀ i, y.1 i ^ 2 ≤ 32 ^ 2 * (32 * r.ρ.V)) ∧ ∀ i, y.2 i ^ 2 ≤ 32 ^ 2 * r.ρ.V) (fil : Filter (sampleInBall o)) (pass : r.ρ.Passes X) :
    Close r.ρ.errors.count ((·.elim 0 fun ξ => r.ρ.count ξ y (sampleInBall o) X) <$> given noiseLaw (·.isSome)) (r.ρ.exactCount y (sampleInBall o) X) := by
  obtain ⟨hg, hV, hb⟩ := row_sizes r hr
  have ok (ξ h) := prog r hr ξ y _ X ⟨pass, ⟨o, rfl, fil⟩, h, size⟩
  obtain ⟨ξ₀, m₀⟩ := some_noise noi
  obtain ⟨lo, hi⟩ := room hV hb (ok ξ₀ (drawn m₀)).1.energy.1 (ok ξ₀ (drawn m₀)).1.square.1
  have c := given_close noi near hg (C := (r.ρ.Λ / 3 + r.ρ.B ^ 2 / 2 + wt y (shift (sampleInBall o) X) / (96 * r.ρ.V)) / (log 2 / 2 ^ 65)) (sqrt_nonneg _)
    (sqrt_le_iff.2 ⟨by norm_num, sub_le_iff_le_add.2 (hi.trans_eq (by norm_num : (1025 : ℝ) = 32 ^ 2 + 1))⟩) (r.ρ.total _ _) fun ξ h => by
      rw [add_div, div_div]; exact (ok ξ h).2
  rwa [rounded_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; omega) lo] at c
end Score
open Score

theorem toScored : ToScored := fun prog size noi near excess r hr => by
  have mem : r.ρ ∈ rows := List.mem_append_left _ (List.mem_map_of_mem hr)
  have s := size _ mem
  have kit := excess r (List.mem_append_left _ hr)
  obtain ⟨C, _, _, f, e⟩ : ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C) (f : Mat → C → Option Pair), r.ρ.draws = r.ρ.drawsOn C f := by
    unfold Row.draws; split_ifs <;> exact ⟨_, _, inferInstance, _, rfl⟩
  rw [e] at s ⊢
  exact ⟨⟨some_noise noi, fun A x y o X h fil pass => count_close prog noi near hr (s A x y h) fil pass⟩, by unfold Row.errors; positivity, kit⟩
end Ogive.Ints
