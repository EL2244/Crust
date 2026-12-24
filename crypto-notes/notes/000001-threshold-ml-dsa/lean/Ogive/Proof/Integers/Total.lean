import Ogive.Proof.Integers.TotalSeries
/-! # Total errs by under nine units -/
noncomputable section
namespace Ogive.Ints
open Real

theorem total_eq (ρ : Row) (P S g₂ : ℤ) (k : ℕ) : ρ.total P S g₂ k =
    ρ.C0 + P * ρ.K1 / (2 : ℤ) ^ 48 - ρ.root S * g₂ / (2 : ℤ) ^ 59 + (mul (series (ρ.slope k) 19) (ρ.slope k) >>> 62 : ℕ) := by
  have (m : ℤ) (n : ℕ) : m / 2 ^ n = m >>> (n : ℤ) := by rw [Int.shiftRight_natCast_right, Int.shiftRight_eq_div_pow]; norm_cast
  rw [this, this]; rfl
theorem floor_near (a : ℤ) (n : ℕ) : (a : ℝ) / 2 ^ n - 1 ≤ (a / 2 ^ n : ℤ) ∧ ((a / 2 ^ n : ℤ) : ℝ) ≤ a / 2 ^ n := by
  have l := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le a (b := 2 ^ n) (by positivity))
  have u := (Int.cast_lt (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self a (b := 2 ^ n) (by positivity))
  generalize a / 2 ^ n = v at *
  push_cast at l u
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact ⟨u.le, l⟩

/-- The integer root of a number that is at least 2^118 and low by at most 2^56. -/
theorem root_near {s : ℤ} {R : ℝ} (h : 2 ^ 118 ≤ s) (l : s ≤ 2 ^ 118 * R) (u : 2 ^ 118 * R ≤ s + 2 ^ 56) :
    (s.toNat.sqrt : ℝ) ≤ 2 ^ 59 * √R ∧ 2 ^ 59 * √R ≤ s.toNat.sqrt + 1.07 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (by positivity) h)
  rw [Int.toNat_natCast]
  have a := (Nat.cast_le (α := ℝ)).2 (Nat.sqrt_le' n)
  have b := (Nat.cast_lt (α := ℝ)).2 (Nat.lt_succ_sqrt' n)
  have c : (2 : ℝ) ^ 59 ≤ n.sqrt := by exact_mod_cast Nat.le_sqrt'.2 (show (2 ^ 59) ^ 2 ≤ n by exact_mod_cast h)
  generalize n.sqrt = T at *
  push_cast at a b l u
  have e : (2 ^ 59 * √R) ^ 2 = 2 ^ 118 * R := by rw [mul_pow, sq_sqrt (by linarith [n.cast_nonneg (α := ℝ)])]; ring
  exact ⟨le_of_sq_le_sq (by linarith) (mul_nonneg (by norm_num) (sqrt_nonneg _)), le_of_sq_le_sq (by nlinarith) (by positivity)⟩

section
variable {ρ : Row} (h : Pins ρ) {S : ℤ} (S0 : 0 ≤ S) (S1 : 10 ^ 8 * S ≤ 288 * ρ.bnd ^ 2 * (ρ.V - 1183 ^ 2))
include S0 S1
theorem room_mem : 288 * (ρ.bnd : ℤ) ^ 2 * 1183 ^ 2 ≤ ρ.M0 - 10 ^ 8 * S ∧ ρ.M0 - 10 ^ 8 * S ≤ ρ.M0 := by
  rw [Row.M0]; push_cast; constructor <;> linarith
include h
theorem square_mem : 2 ^ 118 ≤ ρ.square S ∧ 20 * ρ.square S ≤ 21 * 2 ^ 127 := by
  obtain ⟨a, b⟩ := room_mem S0 S1
  have c : 2 ^ 119 ≤ 288 * (ρ.bnd : ℤ) ^ 2 * 1183 ^ 2 * ρ.K2 := by exact_mod_cast h.room.1
  have d : 20 * ((ρ.M0 : ℤ) * ρ.K2) ≤ 21 * 2 ^ 127 := by exact_mod_cast h.room.2.2
  have a := mul_le_mul_of_nonneg_right a (Int.natCast_nonneg ρ.K2)
  have b := mul_le_mul_of_nonneg_right b (Int.natCast_nonneg ρ.K2)
  rw [Row.square]
  constructor <;> linarith
/-- The root against the weight of the second pad value. -/
theorem weight_near : (ρ.root S : ℝ) ≤ 2 ^ 59 * √((ρ.B ^ 2 - S / (288 * ρ.V)) / Row.D₂ ^ 2 - 1) ∧
    2 ^ 59 * √((ρ.B ^ 2 - S / (288 * ρ.V)) / Row.D₂ ^ 2 - 1) ≤ ρ.root S + 1.07 := by
  have V : (0 : ℝ) < ρ.V := by exact_mod_cast h.V.1
  have p := log_pos one_lt_two
  have e : 2 ^ 118 * ((ρ.B ^ 2 - S / (288 * ρ.V)) / Row.D₂ ^ 2 - 1) = (ρ.M0 - 10 ^ 8 * S : ℤ) *
      (2 ^ 126 / (225 * 10 ^ 6 * ρ.V * (1 + 1 / 2 ^ 28 + 1 / 2 ^ 56 + 1 / 2 ^ 84)) / log 2 ^ 2) - 2 ^ 118 := by
    rw [Row.D₂, mul_pow, sq_sqrt (by positivity), Row.B, Row.M0]
    push_cast
    field_simp
    ring
  obtain ⟨a, b⟩ := room_mem S0 S1
  have a : (0 : ℝ) ≤ (ρ.M0 - 10 ^ 8 * S : ℤ) := by exact_mod_cast le_trans (by positivity) a
  have b : ((ρ.M0 - 10 ^ 8 * S : ℤ) : ℝ) ≤ 2 ^ 55 := by exact_mod_cast b.trans (by exact_mod_cast h.room.2.1)
  have l := mul_le_mul_of_nonneg_left h.k2.1 a
  have u := mul_le_mul_of_nonneg_left h.k2.2.le a
  refine root_near (square_mem h S0 S1).1 ?_ ?_ <;> rw [e, Row.square] <;> generalize ρ.M0 - 10 ^ 8 * S = M at * <;> push_cast <;> linarith
end

theorem totalNear : TotalNear := fun r m P S g₂ k hP S0 S1 hg hk => by
  have h := pins r m
  generalize r.ρ = ρ at *
  obtain ⟨w1, w2⟩ := weight_near h S0 S1
  obtain ⟨d1, d2⟩ := dither_near h.g hk
  obtain ⟨c1, c2⟩ := h.c0
  obtain ⟨k1, k2⟩ := h.k1
  obtain ⟨f1, f2⟩ := floor_near (P * ρ.K1) 48
  obtain ⟨f3, f4⟩ := floor_near (ρ.root S * g₂) 59
  have hP : |(P : ℝ)| ≤ 2 ^ 41 := by exact_mod_cast hP.le
  have hg : |(g₂ : ℝ)| ≤ 2571971852676607035 := by exact_mod_cast hg
  have e1 : (ρ.Λ / 3 + ρ.B ^ 2 / 2) / (log 2 / 2 ^ 65) = (ρ.Λ / 3 + ρ.B ^ 2 / 2) * 2 ^ 65 / log 2 := div_div_eq_mul_div ..
  have e2 : (P : ℝ) / (96 * ρ.V * (log 2 / 2 ^ 65)) = P * (2 ^ 113 / (96 * ρ.V) / log 2) / 2 ^ 48 := by ring
  rw [total_eq, Row.exactTotal, e1, e2, Row.slope]
  generalize √((ρ.B ^ 2 - S / (288 * ρ.V)) / Row.D₂ ^ 2 - 1) = w, 2 ^ 113 / (96 * (ρ.V : ℝ)) / log 2 = K, P * ρ.K1 / 2 ^ 48 = x,
    ρ.root S * g₂ / 2 ^ 59 = y, mul (series (mul (2 ^ 63 * k) (KAP ρ.g)) 19) (mul (2 ^ 63 * k) (KAP ρ.g)) >>> 62 = z at *
  have m1 : |P * (K - ρ.K1)| ≤ 2 ^ 41 * 2 := by
    rw [abs_mul]; exact mul_le_mul hP (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
  have m2 : |g₂ * (2 ^ 59 * w - ρ.root S)| ≤ 2571971852676607035 * 1.07 := by
    rw [abs_mul]; exact mul_le_mul hg (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
  push_cast at f1 f2 f3 f4 ⊢
  rw [abs_le] at m1 m2
  exact abs_lt.2 ⟨by linarith [m1.2, m2.1], by linarith [m1.1, m2.2]⟩
end Ogive.Ints
