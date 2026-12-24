import Ml87.Glaze.Centred.Game.Proof.Figures.FailsClosed
import Ml87.Glaze.Groups.Proof.Figures.Plan
-- A copy of `Ml87.Glaze.Joined.Proof.Figures.FailsGap` for keys on small groups.
/-! # Honest failure: a small gap between the sent and the proved score gives a proof -/
noncomputable section
namespace Glaze.Game.Joined.Qty.Gap
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Glaze.Game.Qty Glaze.Game.Qty.Gap
open Finset hiding image
open Pingo.Squares (err)
open scoped ENNReal RealInnerProductSpace
variable {R : Rotation} {L : Line} {κ : Fin 128 → ℤ} {c : Chal}

/-! ## The key vector -/
/-- `(κ c, ς)` in integers, on the real scale, and with the exact pad. -/
def keyInt (L : Line) (κ : Fin 128 → ℤ) (c : Chal) : Fin 257 → ℤ :=
  Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint κ) c) (L.b ^ 2 - ∑ t, polyMul (selfAdjoint κ) c t ^ 2).sqrt
def cutKey (L : Line) (κ : Fin 128 → ℤ) (c : Chal) : Vec 257 := WithLp.toLp 2 fun i => keyInt L κ c i / L.scale
def trueKey (L : Line) (κ : Fin 128 → ℤ) (c : Chal) : Vec 257 := √(1 + L.t) • ((L.checked 0 κ).party fun k => c k).key
theorem kc_apply (t : Fin 256) : ((L.checked 0 κ).party fun k => c k).kc t = (polyMul (selfAdjoint κ) c t : ℤ) / (L.scale * √(1 + L.t)) := by
  show Matrix.mulVec (times (L.checked 0 κ).kappa) (fun k => (c k : ℝ)) t = _
  simp only [polyMul, times, Matrix.mulVec, dotProduct, Line.checked]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun e _ => by split_ifs <;> ring
theorem widened_eq (h : L ∈ lines) (g : Vec 257) : L.widened 0 κ c g = L.Ct - ⟪trueKey L κ c, g⟫ - L.t * ‖g‖ ^ 2 / 2 := by
  have t := (facts h).t.1
  rw [Line.widened, Party.padded, trueKey, real_inner_smul_left, real_inner_smul_right, Line.Ct,
    show ((L.checked 0 κ).party fun k => c k).len = L.B / √(1 + L.t) from rfl, div_pow, sq_sqrt (by linarith)]
  field_simp; ring
theorem cutKey_norm (h : L ∈ lines) (room : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ L.b ^ 2) :
    ‖cutKey L κ c‖ ≤ L.B ∧ ‖cutKey L κ c - trueKey L κ c‖ ≤ 1 / L.scale := by
  have s0 : 0 < L.scale := by linarith [(facts h).S.1]
  have b0 : 0 ≤ L.B := by linarith [(facts h).B.1]
  have t0 : 0 < 1 + L.t := by linarith [(facts h).t.1]
  have w0 : 0 < √(1 + L.t) := sqrt_pos.2 t0
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 room)
  have hn' : (L.b : ℝ) ^ 2 - ∑ t, ((polyMul (selfAdjoint κ) c t : ℤ) : ℝ) ^ 2 = n := by exact_mod_cast hn
  have a1 := nat_sqrt_le_real_sqrt (a := n)
  have a2 := real_sqrt_le_nat_sqrt_succ (a := n)
  have c1 (t : Fin 256) : cutKey L κ c t.castSucc = (polyMul (selfAdjoint κ) c t : ℤ) / L.scale := by
    simp only [cutKey, keyInt, Fin.snoc_castSucc]
  have c2 : cutKey L κ c (Fin.last 256) = Nat.sqrt n / L.scale := by
    simp only [cutKey, keyInt, Fin.snoc_last, hn, Int.sqrt_natCast, Int.cast_natCast]
  have k1 (t : Fin 256) : trueKey L κ c t.castSucc = (polyMul (selfAdjoint κ) c t : ℤ) / L.scale := by
    simp only [trueKey, PiLp.smul_apply, smul_eq_mul, Party.key, Fin.snoc_castSucc, kc_apply]
    field_simp
  have k2 : trueKey L κ c (Fin.last 256) = √n / L.scale := by
    simp only [trueKey, PiLp.smul_apply, smul_eq_mul, Party.key, Fin.snoc_last, Party.pad, EuclideanSpace.real_norm_sq_eq, kc_apply, div_pow, ← sum_div]
    rw [show ((L.checked 0 κ).party fun k => c k).len = L.b / L.scale / √(1 + L.t) from rfl, div_div, div_pow, ← sub_div, hn', sqrt_div (Nat.cast_nonneg n),
      sqrt_sq (by positivity)]
    field_simp
  constructor <;> refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2 <;> rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  · simp only [c1, c2, div_pow, ← sum_div, Line.B, ← add_div]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) a1 2
    rw [sq_sqrt (Nat.cast_nonneg n)] at this
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simp only [PiLp.sub_apply, c1, c2, k1, k2, sub_self, ← sub_div, div_pow]
    rw [sum_eq_zero fun _ _ => by simp, zero_add]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-! ## The matrix -/
/-- What the coins add to `⟨k, Õ a⟩`, and `⟨k, Õ a⟩ / 2²⁵`. -/
def spill (w : Turn R) (k : Vec 257) (a : Fin 257 → ℤ) : ℝ := ∑ i, ∑ t, k i * a t * err (2 ^ 27) (R.computed w.word i t) (w.coins i t)
def proved (w : Turn R) (k : Vec 257) (a : Fin 257 → ℤ) : ℝ := ⟪back R w.word k, Game.Qty.Gap.real a⟫ / 2 ^ 12 + spill w k a / 2 ^ 25
theorem proved_eq (S : 0 < L.scale) (w : Turn R) (a : Fin 257 → ℤ) :
    ((∑ i, keyInt L κ c i * ∑ t, w.rounded i t * a t : ℤ) : ℝ) = 2 ^ 25 * L.scale * proved w (cutKey L κ c) a := by
  have e (i t) : (w.rounded i t : ℝ) = err (2 ^ 27) (R.computed w.word i t) (w.coins i t) + R.computed w.word i t / 2 ^ 27 := by
    rw [err, Turn.rounded, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, sub_add_cancel]
  rw [proved, inner_back, spill]
  simp only [Int.cast_sum, Int.cast_mul, e, inner_vec, Rotation.mean, dotProduct, cutKey, Game.Qty.Gap.real, mul_sum, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  field_simp; ring
theorem back_round (ω : R.Word) (k u : Vec 257) :
    ⟪back R ω k, Game.Qty.Gap.real fun t => round (2 ^ 12 * u t)⟫ = 2 ^ 12 * ⟪back R ω k, u⟫ - ∑ t, back R ω k t * lost u t := by
  simp only [inner_vec, dotProduct, Game.Qty.Gap.real, lost, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by ring
theorem lost_sq (u : Vec 257) : ∑ t, lost u t ^ 2 ≤ 257 / 4 :=
  (sum_le_card_nsmul _ _ (1 / 4) fun t _ => by have := abs_le.1 (abs_sub_round (2 ^ 12 * u t)); unfold lost; nlinarith [this.1, this.2]).trans (by simp; norm_num)
/-- A rounded unit vector is never short. -/
theorem round_long {u : Vec 257} (hu : ‖u‖ = 1) : 4101 ^ 2 - 2 ^ 17 < ∑ t, round (2 ^ 12 * u t) ^ 2 := by
  have u2 : ∑ t, u t ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  have e : ∑ t, ((round (2 ^ 12 * u t) : ℤ) : ℝ) ^ 2 ≥ ∑ t, ((1 - 1 / 512) * (2 ^ 12 * u t) ^ 2 - 511 * lost u t ^ 2) :=
    sum_le_sum fun t _ => by
      unfold lost
      generalize round (2 ^ 12 * u t) = z
      generalize 2 ^ 12 * u t = y
      nlinarith [sq_nonneg (y - 512 * (y - z))]
  simp only [sum_sub_distrib, ← mul_sum, mul_pow, u2] at e
  rw [← Int.cast_lt (R := ℝ), Int.cast_sum]
  simp only [Int.cast_pow]
  generalize ∑ t, ((round (2 ^ 12 * u t) : ℤ) : ℝ) ^ 2 = z at *
  push_cast; linarith [lost_sq u]
/-- The inner product is in range, unless the direction lies in a cap or the coins add much. -/
theorem abs_proved {w : Turn R} (h : Near R w.word) {k u : Vec 257} {B : ℝ} (hk : ‖k‖ ≤ B) (cap : |⟪back R w.word k, u⟫| ≤ 0.7718 * ‖back R w.word k‖)
    (coins : |spill w k (fun t => round (2 ^ 12 * u t)) / 2 ^ 25| ≤ 0.00095 * B) : |proved w k fun t => round (2 ^ 12 * u t)| ≤ 25998000 / 2 ^ 25 * B := by
  have n := (norm_back h k).trans (mul_le_mul_of_nonneg_left hk (by norm_num))
  have B0 := (norm_nonneg k).trans hk
  have l : |∑ t, back R w.word k t * lost u t| ≤ 8.02 * ‖back R w.word k‖ := by
    refine abs_le_of_sq_le_sq' ((sum_mul_sq_le_sq_mul_sq ..).trans ?_) (by positivity) |> abs_le.2
    rw [← EuclideanSpace.real_norm_sq_eq]
    nlinarith [lost_sq u, sq_nonneg ‖back R w.word k‖]
  rw [proved, back_round, abs_le] at *
  constructor <;> linarith [cap.1, cap.2, coins.1, coins.2, l.1, l.2]

/-! ## The radius -/
theorem round_mem {s : ℕ} (h : s < 63) {r : ℝ} (hr : r ∈ Set.Ico (endAt s) (endAt (s + 1))) :
    round (2 ^ 10 * r) - lowEnd s ∈ Set.Ico 0 (2 ^ 13) ∧ highEnd s - round (2 ^ 10 * r) ∈ Set.Ico 0 (2 ^ 13) ∧ 0 ≤ round (2 ^ 10 * r) ∧ round (2 ^ 10 * r) ≤ 24163 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := Game.Qty.Gap.round_mem tables h hr
  obtain ⟨e, f⟩ := (by decide +kernel : ∀ s < 63, (0 : ℤ) ≤ lowTable.getD s 0 ∧ (highTable.getD s 0 : ℤ) ≤ 24163) s h
  rw [← (tables s h).1] at e; rw [← (tables s h).2] at f
  simp only [Set.mem_Ico]; omega
/-- The room that the slack leaves. -/
def room (L : Line) : ℝ := (L.slack - 12082 * L.m₀ - 1) * unit - 2⁻¹ ^ 29
/-- **A small gap gives a proof.** -/
theorem proves_of_gap (h : L ∈ lines) (short : Short κ) (hb : ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ L.b ^ 2) (w : Twist R) (a : Fin 257 → ℤ) (j j' : ZMod 32)
    (norm : ∑ t, a t ^ 2 ∈ Set.Ioc (4101 ^ 2 - 2 ^ 17 : ℤ) (4101 ^ 2)) (size : |proved w.1 (cutKey L κ c) a| ≤ 25998000 / 2 ^ 25 * L.B)
    {r : ℝ} (hr : r ∈ Set.Ico (endAt (shell (j + w.2.1) (j' + w.2.2))) (endAt (shell (j + w.2.1) (j' + w.2.2) + 1))) (n : ℤ)
    (gap : |n * unit - L.Ct + 2⁻¹ ^ 29 + round (2 ^ 10 * r) / 2 ^ 10 * proved w.1 (cutKey L κ c) a + L.t * (round (2 ^ 10 * r) / 2 ^ 10) ^ 2 / 2| ≤ room L) :
    (⟨κ, a, 1, j, j'⟩ : Entry).Proves L w c (round (2 ^ 10 * r)) n := by
  obtain ⟨⟨m1, -⟩, -, ⟨s1, -⟩, -, -, -, mu, -⟩ := facts h
  have S : 0 < L.scale := by linarith
  obtain ⟨r1, r2, r3, r4⟩ := round_mem (Prem.shell_lt _ _) hr
  have X := proved_eq (κ := κ) (c := c) S w.1 a
  have T : (⟨κ, a, 1, j, j'⟩ : Entry).top L w c = (∑ i, keyInt L κ c i * ∑ t, w.1.rounded i t * a t + 2 ^ 19) / 2 ^ 20 := by
    simp only [Entry.top, Entry.room, Nat.cast_one, mul_one]; rfl
  generalize round (2 ^ 10 * r) = p at *
  generalize ∑ i, keyInt L κ c i * ∑ t, w.1.rounded i t * a t = x at *
  generalize proved w.1 (cutKey L κ c) a = z at *
  have u0 := unit_pos
  refine ⟨⟨short, by simp, by simpa using norm, sub_nonneg.2 hb, ?_⟩, r1, r2, n - (⟨κ, a, 1, j, j'⟩ : Entry).score L w c p, ?_, by push_cast; ring⟩
  · have : |(x : ℝ)| ≤ 25998000 * L.b := by
      rw [X, abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left size (by positivity)).trans_eq ?_
      rw [Line.B]; field_simp
    have : |x| ≤ 25998000 * L.b := by exact_mod_cast this
    rw [T, Line.N₁, abs_le] at *
    omega
  · rw [Entry.score, T]
    generalize t : (x + 2 ^ 19) / 2 ^ 20 = y
    have t1 : (2 : ℝ) ^ 20 * y ≤ x + 2 ^ 19 := by exact_mod_cast (by omega : 2 ^ 20 * y ≤ x + 2 ^ 19)
    have t2 : (x : ℝ) - 2 ^ 19 ≤ 2 ^ 20 * y := by exact_mod_cast (by omega : x - 2 ^ 19 ≤ 2 ^ 20 * y)
    obtain ⟨c1, c2⟩ := Honest.units_near L.Ct
    have p0 : (0 : ℝ) ≤ p := by exact_mod_cast r3
    have p1 : (p : ℝ) ≤ 24163 := by exact_mod_cast r4
    have g : ((n - (L.C - L.m₀ * p * y - L.m₁ * p ^ 2) : ℤ) : ℝ) * unit = n * unit - L.Ct + 2⁻¹ ^ 29 + p / 2 ^ 10 * z + L.t * (p / 2 ^ 10) ^ 2 / 2 - 2⁻¹ ^ 29 +
        (L.Ct - L.C * unit) + L.m₀ * unit * p * (2 ^ 20 * y - x) / 2 ^ 20 := by
      rw [X, Line.t]; push_cast; linear_combination (p * z / 2 ^ 10) * mu
    have k0 : 0 ≤ L.m₀ * unit * p := by positivity
    have k2 : |L.m₀ * unit * p * (2 ^ 20 * y - x)| ≤ L.m₀ * unit * 24163 * 2 ^ 19 := by
      rw [abs_mul, abs_of_nonneg k0]; exact mul_le_mul (by gcongr) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    have k3 : 0 ≤ L.m₀ * unit := by positivity
    rw [room, abs_le] at gap
    rw [abs_le] at k2
    rw [← Int.cast_le (R := ℝ), Int.cast_abs, ← mul_le_mul_iff_left₀ u0, ← abs_of_pos u0, ← abs_mul, abs_of_pos u0, g, abs_le, Line.C]
    constructor <;> linarith [gap.1, gap.2, k2.1, k2.2, show (0 : ℝ) < 2⁻¹ ^ 29 by positivity]

end Glaze.Game.Joined.Qty.Gap
