import Nunatak.Band.Proof.Mean.RunsSteps
import Nunatak.Band.Proof.Mean.RunsDir
import Nunatak.Band.Proof.Mean.Shapes
/-! # Rational bounds for the envelopes of few slots on an interval of sizes

On an interval of sizes [a, b], each envelope of moduli is at most a rational number built from the bounds `dirB` on the
windows. The number is rounded up to a multiple of `10^-12`, so that its powers stay short in the kernel's checks. -/
noncomputable section
namespace Nunatak.Band.Mean
open Classical Finset Common Common.Regularity Common.Regularity.Windows Common.Regularity.Num

/-- A rational number rounded up to a multiple of `10^-12`. -/
def up (x : ℚ) : ℚ := ⌈x * 10 ^ 12⌉ / 10 ^ 12

theorem le_up (x : ℚ) : x ≤ up x := by
  unfold up
  rw [le_div_iff₀ (by norm_num)]
  exact Int.le_ceil _

/-- The constants of the envelopes, as rational numbers. -/
def chiZq : ℚ := 527553 / 8380417
def chiRq : ℚ := 530881 / 8380417
def lastZq : ℚ := 253953 / 8380417
def lastRq : ℚ := 122881 / 8380417
def crossZq : ℚ := 262143 / 8380417
def crossRq : ℚ := 131071 / 8380417

theorem cast_consts : Env.chiZ = (chiZq : ℝ) ∧ Env.chiR = (chiRq : ℝ) ∧ Env.lastZ = (lastZq : ℝ) ∧
    Env.lastR = (lastRq : ℝ) ∧ Env.crossZ = (crossZq : ℝ) ∧ Env.crossR = (crossRq : ℝ) := by
  simp only [Env.chiZ, Env.chiR, Env.lastZ, Env.lastR, Env.crossZ, Env.crossR, chiZq, chiRq, lastZq, lastRq, crossZq,
    crossRq]
  norm_num [q]

/-- Bounds on the mean moduli over the window lengths. -/
def lenZB (a b : ℕ) : ℚ := (1 - lastZq) * dirB 32768 a b + lastZq * max (dirB 31744 a b) (dirB 31745 a b)
def lenRB (a b : ℕ) : ℚ := (1 - lastRq) * dirB 8192 a b + lastRq * max (dirB 7680 a b) (dirB 7681 a b)
/-- Bounds on the four envelopes of moduli. -/
def modZB (a b : ℕ) : ℚ := up ((1 - chiZq) * lenZB a b + chiZq)
def modRB (a b : ℕ) : ℚ := up ((1 - chiRq) * lenRB a b + chiRq)
def modZsB (a b : ℕ) : ℚ := up (min 1 (lenZB a b + crossZq * twoWinB 31744 a))
def modRsB (a b : ℕ) : ℚ := up ((1 - crossRq) * lenRB a b + crossRq)

section
variable {x : Fq} {a b : ℕ} (a0 : 0 < a) (ha : a ≤ x.valMinAbs.natAbs) (hb : x.valMinAbs.natAbs ≤ b)
include a0 ha hb

theorem dirLZ_le : Env.dirLZ x ≤ (max (dirB 31744 a b) (dirB 31745 a b) : ℚ) := by
  push_cast
  exact max_le_max (dir_le_dirB (by norm_num) (by norm_num [q]) a0 ha hb)
    (dir_le_dirB (by norm_num) (by norm_num [q]) a0 ha hb)

theorem dirLR_le : Env.dirLR x ≤ (max (dirB 7680 a b) (dirB 7681 a b) : ℚ) := by
  push_cast
  exact max_le_max (dir_le_dirB (by norm_num) (by norm_num [q]) a0 ha hb)
    (dir_le_dirB (by norm_num) (by norm_num [q]) a0 ha hb)

theorem lenZ_le : Env.lenZ x ≤ lenZB a b := by
  have l := cast_consts.2.2.1
  have c := consts.2.2.1
  have d := dir_le_dirB (W := 32768) (by norm_num) (by norm_num [q]) a0 ha hb
  have e := dirLZ_le a0 ha hb
  unfold Env.lenZ lenZB
  push_cast at e ⊢
  rw [← l]
  exact add_le_add (mul_le_mul_of_nonneg_left d (by linarith)) (mul_le_mul_of_nonneg_left e c.1)

theorem lenR_le : Env.lenR x ≤ lenRB a b := by
  have l := cast_consts.2.2.2.1
  have c := consts.2.2.2.1
  have d := dir_le_dirB (W := 8192) (by norm_num) (by norm_num [q]) a0 ha hb
  have e := dirLR_le a0 ha hb
  unfold Env.lenR lenRB
  push_cast at e ⊢
  rw [← l]
  exact add_le_add (mul_le_mul_of_nonneg_left d (by linarith)) (mul_le_mul_of_nonneg_left e c.1)

theorem modZ_le : Env.modZ x ≤ modZB a b := by
  refine le_trans ?_ (Rat.cast_le.2 (le_up ((1 - chiZq) * lenZB a b + chiZq)))
  have l := lenZ_le a0 ha hb
  have c := consts.1
  unfold Env.modZ
  push_cast
  rw [← cast_consts.1]
  linarith [mul_le_mul_of_nonneg_left l (by linarith : (0 : ℝ) ≤ 1 - Env.chiZ)]

theorem modR_le : Env.modR x ≤ modRB a b := by
  refine le_trans ?_ (Rat.cast_le.2 (le_up ((1 - chiRq) * lenRB a b + chiRq)))
  have l := lenR_le a0 ha hb
  have c := consts.2.1
  unfold Env.modR
  push_cast
  rw [← cast_consts.2.1]
  linarith [mul_le_mul_of_nonneg_left l (by linarith : (0 : ℝ) ≤ 1 - Env.chiR)]

theorem modRs_le : Env.modRs x ≤ modRsB a b := by
  refine le_trans ?_ (Rat.cast_le.2 (le_up ((1 - crossRq) * lenRB a b + crossRq)))
  have l := lenR_le a0 ha hb
  have c := consts.2.2.2.2.2
  unfold Env.modRs
  push_cast
  rw [← cast_consts.2.2.2.2.2]
  linarith [mul_le_mul_of_nonneg_left l (by linarith : (0 : ℝ) ≤ 1 - Env.crossR)]

theorem modZs_le : Env.modZs x ≤ modZsB a b := by
  refine le_trans ?_ (Rat.cast_le.2 (le_up (min 1 (lenZB a b + crossZq * twoWinB 31744 a))))
  have l := lenZ_le a0 ha hb
  have c := consts.2.2.2.2.1
  have t := twoWin_le (W := 31744) (by norm_num) a0 ha
  unfold Env.modZs
  push_cast
  rw [← cast_consts.2.2.2.2.1]
  exact min_le_min le_rfl (add_le_add l (mul_le_mul_of_nonneg_left t c.1))

end

/-- A whole power sum from a step function whose check passes. -/
theorem power_le_fit {psi : Fq → ℝ} (hs : Shape psi) {m : ℕ} (m0 : 0 < m) {B : ℕ → ℕ → ℚ}
    (hB : ∀ x : Fq, ∀ a b : ℕ, 0 < a → a ≤ x.valMinAbs.natAbs → x.valMinAbs.natAbs ≤ b → psi x ≤ B a b)
    {L : List (ℕ × ℚ)} {T : ℚ} (fit : StepsFit m 1 B L T = true) : power psi m ≤ T := by
  have := powerR_le_steps hs.1 (fun x => (hs.2 x).1) m0 one_pos hB fit
  rwa [Nat.cast_one, div_one, powerR_natCast] at this

/-- The largest value of an envelope at sizes from r on is at most its bound on [r, q/2]. -/
theorem beyond_le {psi : Fq → ℝ} {B : ℕ → ℕ → ℚ}
    (hB : ∀ x : Fq, ∀ a b : ℕ, 0 < a → a ≤ x.valMinAbs.natAbs → x.valMinAbs.natAbs ≤ b → psi x ≤ B a b)
    {r : ℕ} (r0 : 0 < r) {x : Fq} (hx : r ≤ x.valMinAbs.natAbs) : psi x ≤ B r 4190208 :=
  hB x r 4190208 r0 hx (size_le x)

end Nunatak.Band.Mean
