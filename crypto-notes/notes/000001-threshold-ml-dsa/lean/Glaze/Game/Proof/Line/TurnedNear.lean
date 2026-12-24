import Glaze.Game.Proof.Line.Plan
/-! # One cheater's twist on whole numbers -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Turned
namespace Twisted

theorem gap_near {y u : ℤ} {b : ℝ} {t : ℕ} (ht : (t : ℝ) ≤ 100) (hb : |b| ≤ 30) (h : |y / 2 ^ 640 - t * b| ≤ 2⁻¹ ^ 560) :
    |(y - t * u * fix 700 unit / 2 ^ 60 : ℤ) / 2 ^ 640 - t * (b - u * unit)| ≤ 2⁻¹ ^ 500 * (1 + |t * (b - u * unit)|) := by
  have f := fix_near 700 unit
  have un := Qty.unit_mem.1
  generalize fix 700 unit = F at *
  have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have q1 : ((t * u * F / 2 ^ 60 : ℤ) : ℝ) * 2 ^ 60 ≤ t * u * F := by
    have := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le (t * u * F) (b := 2 ^ (60 : ℕ)) (by norm_num))
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using this
  have q2 : (t * u * F : ℝ) < ((t * u * F / 2 ^ 60 : ℤ) + 1) * 2 ^ 60 := by
    have := (Int.cast_lt (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self (t * u * F) (b := 2 ^ (60 : ℕ)) (by norm_num))
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_one] using this
  rw [Int.cast_sub]
  generalize ((t * u * F / 2 ^ 60 : ℤ) : ℝ) = q at *
  have tb : |t * b| ≤ 100 * 30 := by rw [abs_mul, abs_of_nonneg t0]; exact mul_le_mul ht hb (abs_nonneg _) (by norm_num)
  have tu : |(t * u : ℝ)| * unit ≤ 100 * 30 + |t * (b - u * unit)| := by
    rw [← abs_of_pos (show 0 < unit by linarith), ← abs_mul, abs_of_pos (show 0 < unit by linarith),
      show t * u * unit = t * b - t * (b - u * unit) by ring]
    exact (abs_sub ..).trans (add_le_add_left tb _)
  have tu' := mul_le_mul_of_nonneg_left un (abs_nonneg (t * u : ℝ))
  have e : |t * u * (F / 2 ^ 700 - unit)| ≤ |(t * u : ℝ)| * 2⁻¹ ^ 700 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left f (abs_nonneg _)
  have a := abs_nonneg (t * (b - u * unit))
  generalize |t * (b - u * unit)| = A at *
  generalize |(t * u : ℝ)| = W at *
  rw [abs_le] at h e ⊢
  constructor <;> linarith [h.1, h.2, e.1, e.2]

theorem abs_bound {ρ c σ t x} (h : Cheats ρ c σ t x) {y : Shifts × ℝ} (hy : |y.2| ≤ 1) : |bound ρ c σ x y| ≤ 30 := by
  have n : ‖padded ρ c σ x‖ * ‖dir x‖ ≤ _ := Qty.norm_mul_le h.row h.side x c h.small.2.2.1 h.small.2.2.2
  have B := (Prem.rowFacts h.row).B
  have l := Qty.shell_lt (x.j + y.1.1) (x.j' + y.1.2)
  obtain ⟨e1, e2⟩ := Qty.tables _ l
  have E := Qty.ends l
  have ξ : |‖padded ρ c σ x‖ * ‖dir x‖ * y.2| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_one₀ (by linarith [B.2]) (abs_nonneg _) hy
  have e : bound ρ c σ x y = excess (Qty.lo (shell (x.j + y.1.1) (x.j' + y.1.2))) (Qty.hi (shell (x.j + y.1.1) (x.j' + y.1.2)))
      (‖padded ρ c σ x‖ * ‖dir x‖ * y.2) + 0.0037 + ρ.B / 11 - σ * ρ.B ^ 2 / 2 := by
    simp only [bound, e1, e2, Qty.lo, Qty.hi]; norm_num
  rw [e, excess]
  generalize ‖padded ρ c σ x‖ * ‖dir x‖ * y.2 = z at *
  obtain ⟨a, b, d, -⟩ := E
  rw [abs_le] at ξ ⊢
  have p := mul_le_mul d (max_le ξ.2 zero_le_one) (le_max_right z 0) (by norm_num)
  have p' := mul_le_mul (b.trans d) (max_le (neg_le.1 ξ.1) zero_le_one) (le_max_right (-z) 0) (by norm_num)
  have r := mul_nonneg (a.trans b) (le_max_right z 0)
  have r' := mul_nonneg a (le_max_right (-z) 0)
  have s : ρ.B ^ 2 ≤ 1 := pow_le_one₀ (by linarith [B.1]) (by linarith [B.2])
  have s' := sq_nonneg ρ.B
  rcases h.side with rfl | rfl <;> push_cast <;> constructor <;> linarith [B.1, B.2]

variable (ρ : Row) (c : Chal) (σ : ℤ) (t : ℕ) (x : Entry)
/-- The words that the integers give. -/
def drawnBy (b : (Shifts × ℤ) × Ints 257 × (Fin 257 → Ints 258)) : AllWords :=
  extendedBy x.a (startBy (fun i => -σ * keyOf ρ c x i) x.a b.1.2 b.2.1) b.2.2
/-- The coins of the rounding and the last coin. -/
def lastBy (y : Shifts × ℤ) (ω : AllWords) : PMF (Option (Twist .spec)) := (Common.unif Turned.Coins).bind fun κ =>
  if Stays ω then keepBy (rise x (slope ρ c t x) y + t * fix 640 (margin ρ σ) - t * utmost ρ c σ x (Turned.assemble ω κ y.1) * fix 700 unit / 2 ^ 60)
    (Turned.assemble ω κ y.1) else pure none

theorem turnedBy_eq : turnedBy ρ c σ t x = ((shapeBy x (slope ρ c t x)).bind fun y =>
    ((each 257 fun _ => normalBy).bind fun g => (each 257 longBy).map (g, ·)).map (y, ·)).bind
      fun b => lastBy ρ c σ t x b.1 (drawnBy ρ c σ x b) := by
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rfl
end Twisted
open Twisted

theorem turnedNear (start : StartNear) (chain : ChainNear) (shaped : ShapeNear) (vec : VectorNear) (wide : LongNear) (steady : SteadyRare) :
    TurnedNear := fun ρ c σ t x h => by
  have := isProbabilityMeasure_tilted (integrable_bound ρ c σ t x)
  have S := ((shaped ρ c σ t x h).prod (Shadows.prod vec (Shadows.pi wide))).avoid (steady ρ c σ t x h)
  have ht : (t : ℝ) ≤ 100 := (Nat.cast_le.2 h.tilt).trans (masses ρ h.row).1
  rw [turned_eq, turnedBy_eq]
  refine (S.mix (η := 2⁻¹ ^ 480) (fun o => measurable_three (measurable_lastCoins ρ c σ t x o) measurable_fst.fst
    (measurable_drawn (padded ρ c σ x) (dir x)) (measurable_fst.snd.const_mul (‖padded ρ c σ x‖ * ‖dir x‖))) ?_).trans ?_
  · rintro b p ⟨⟨⟨e, near, inside, gap⟩, normal, kept⟩, good⟩
    obtain ⟨off, calm⟩ := not_not.1 good
    obtain ⟨s1, s2⟩ := start (fun i => -σ * keyOf ρ c x i) x.a (padded ρ c σ x) ρ.scale p.1.2 b.1.2 b.2.1 p.2.1 (Prem.rowFacts h.row).scale
      (fun i => by rw [Int.cast_mul, Int.cast_neg]; rfl) (key_ne_zero c x h.row h.side) h.small.2.2.1 near inside normal off
    have same : Stays (drawn (padded ρ c σ x) (dir x) p) ∨ Stays (drawnBy ρ c σ x b) → drawnBy ρ c σ x b = drawn (padded ρ c σ x) (dir x) p :=
      chain x.a _ _ b.2.2 p.2.2 h.small.2.2.1 s2 s1 kept calm
    refine (excess_bind_right ..).trans (mean_le _ fun κ _ => ?_)
    by_cases k : Stays (drawn (padded ρ c σ x) (dir x) p) ∨ Stays (drawnBy ρ c σ x b)
    · rw [same k, e]
      split_ifs
      · exact keep_near (gap_near ht (abs_bound h (inside.trans (by norm_num))) gap) _
      · simp
    · rw [if_neg (not_or.1 k).1, if_neg (not_or.1 k).2]; simp
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast]
  norm_num

end Glaze.Game.Line
