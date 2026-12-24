import NistP.Inversion.InverseLag
import NistP.Inversion.PackedGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
/-! # Updates by K bits that lag by one batch of n ≤ K divsteps: the numbers -/
namespace NistP.Inversion

/-- The state after i passes. -/
abbrev after (r : Rule) (M X : ℤ) (n i : ℕ) : State := run r (start M X) (n * i)

def Mat.times (k : ℤ) (P : Mat) : Mat := ⟨k * P.u, k * P.v, k * P.q, k * P.r⟩

/-- The matrix P waits, and takes f and g to the state after i passes; d·X = c·f and e·X = c·g modulo M. -/
structure Waits (r : Rule) (M c X : ℤ) (K n i : ℕ) (f g d e : ℤ) (P : Mat) : Prop where
  row_f : 2 ^ K * (after r M X n i).f = P.u * f + P.v * g
  row_g : 2 ^ K * (after r M X n i).g = P.q * f + P.r * g
  td : Tracks M X c f d
  te : Tracks M X c g e
  rows : P.RowsLe (2 ^ K)
  sd : |d| ≤ (i + 2) * M
  se : |e| ≤ (i + 2) * M
  zero : X = 0 → M ∣ d ∧ P.v = 0

variable {r : Rule} {M c X : ℤ} {K n i : ℕ} {f g d e : ℤ} {P : Mat}

theorem Waits.start (h : |c| ≤ 2 * M) : Waits r M c X K n 0 M X 0 c ⟨2 ^ K, 0, 0, 2 ^ K⟩ :=
  ⟨by simp [after, run, Inversion.start], by simp [after, run, Inversion.start], by simp [Tracks], by simp [Tracks, mul_comm], by simp [Mat.RowsLe],
    by have := abs_nonneg c; simp; omega, by simpa using h, fun _ => ⟨dvd_zero _, rfl⟩⟩

theorem after_succ : after r M X n (i + 1) = run (r.drop (n * i)) (after r M X n i) n := by rw [after, Nat.mul_succ, run_add]
theorem after_odd (hM : M % 2 = 1) : (after r M X n i).f % 2 = 1 := run_odd r _ hM _
theorem after_le (hM : M % 2 = 1) (h0 : 0 ≤ X) (hX : X ≤ M) : |(after r M X n i).f| ≤ M ∧ |(after r M X n i).g| ≤ M :=
  run_abs_le r (start M X) hM (by simp only [start]; rw [abs_le]; omega) (by simp only [start]; rw [abs_le]; omega) _
theorem after_y : |(after r M X n i).y| ≤ n * i := by simpa [after, start] using run_y_abs_le r (start M X) (n * i)

/-- The first row of the update of d. -/
theorem Waits.row (h : Waits r M c X K n i f g d e P) (hM : M % 2 = 1) (h0 : 0 ≤ M) {d' j : ℤ} (hj : |j| ≤ 2 ^ K) (hd : 2 ^ K * d' = P.u * d + P.v * e + j * M) :
    Tracks M X c (after r M X n i).f d' ∧ |d'| ≤ (i + 3) * M ∧ (X = 0 → M ∣ d') := by
  have := update_size (j := 0) h0 h.rows.1 h.sd h.se hj hd
  refine ⟨h.td.update (a := 1) (N := K) (k := K) hM h.te h.row_f (by rw [hd]; simp) (by simp), by linarith, fun z => odd_dvd_of_dvd_pow_mul hM K ?_⟩
  rw [hd, (h.zero z).2, zero_mul, add_zero]; exact ((h.zero z).1.mul_left _).add (Dvd.intro_left _ rfl)

/-- STATUS: a pass: the update by P, and the matrix of the next n steps, times 2^(K − n). -/
theorem Waits.pass (h : Waits r M c X K n i f g d e P) (hM : M % 2 = 1) (h0 : 0 ≤ M) (hn : n ≤ K) {d' e' j k : ℤ} (hj : |j| ≤ 2 ^ K) (hk : |k| ≤ 2 ^ K)
    (hd : 2 ^ K * d' = P.u * d + P.v * e + j * M) (he : 2 ^ K * e' = P.q * d + P.r * e + k * M) :
    Waits r M c X K n (i + 1) (after r M X n i).f (after r M X n i).g d' e' ((mat (r.drop (n * i)) (after r M X n i) n).times (2 ^ (K - n))) := by
  obtain ⟨a, b, z⟩ := h.row hM h0 hj hd
  have s := update_size (j := 0) h0 h.rows.2 h.sd h.se hk he
  obtain ⟨m1, m2⟩ := mat_spec (r.drop (n * i)) (after r M X n i) (after_odd hM) n
  obtain ⟨n1, n2⟩ := mat_rowsLe (r.drop (n * i)) (after r M X n i) n
  have p : (2 : ℤ) ^ K = 2 ^ (K - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
  have q : (0 : ℤ) < 2 ^ (K - n) := by positivity
  refine ⟨by rw [after_succ, p]; simp only [Mat.times]; linear_combination 2 ^ (K - n) * m1, by rw [after_succ, p]; simp only [Mat.times]; linear_combination 2 ^ (K - n) * m2, a,
    h.td.update (a := 1) (N := K) (k := K) hM h.te h.row_g (by rw [he]; simp) (by simp), ?_, by push_cast; linarith, by push_cast; linarith, fun x => ⟨z x, ?_⟩⟩
  · simp only [Mat.RowsLe, Mat.times, abs_mul, abs_of_pos q, p, ← mul_add]
    exact ⟨mul_le_mul_of_nonneg_left n1 q.le, mul_le_mul_of_nonneg_left n2 q.le⟩
  · rw [Mat.times, mat_of_g_zero _ _ (run_of_g_zero r (Inversion.start M X) (Nat.zero_le _) x).1, mul_zero]

theorem after_zero (h : (after r M X n i).g = 0) : (after r M X n (i + 1)).g = 0 := (run_of_g_zero r _ (Nat.mul_le_mul_left n i.le_succ) h).1

/-- STATUS: the end, after i passes that have reached f = ±1 or g = 0: the update by P, then d times the sign of f over 2^L. -/
theorem Waits.last {m X scale L : ℕ} [hp : Fact m.Prime] (h : Waits r m c X K n i f g d e P) (odd : m % 2 = 1) (hx : X < m) (hc : (m : ℤ) ∣ c - 2 ^ L * scale)
    (fin : (Int.gcd m X = 1 → (after r m X n i).f = 1 ∨ (after r m X n i).f = -1) ∨ (after r m X n i).g = 0)
    {d' j s z k : ℤ} (hj : |j| ≤ 2 ^ K) (hd : 2 ^ K * d' = P.u * d + P.v * e + j * m) (hs : s = 1 ∨ s = -1)
    (sf : (after r m X n i).f = 1 ∨ (after r m X n i).f = -1 → s = (after r m X n i).f) (hL : 1 ≤ L ∧ L ≤ K ∧ i + 3 ≤ 2 ^ (L - 1))
    (hk : 2 ^ (K - 1) ≤ k ∧ k < 3 * 2 ^ (K - 1)) (hz : 2 ^ K * z = s * 2 ^ (K - L) * d' + k * m) :
    0 ≤ z ∧ z < 2 * m ∧ (z : ZMod m) = scale * (X : ZMod m)⁻¹ := by
  have mp : (0 : ℤ) < m := by omega
  have hM : (m : ℤ) % 2 = 1 := by omega
  obtain ⟨td, sd, z0⟩ := h.row hM mp.le hj hd
  obtain ⟨L, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, K = a + L + 1 := ⟨K - L - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show a + L + 1 - (L + 1) = a by omega] at hL hk hz
  have b : |d'| ≤ 2 ^ L * m := sd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL.2.2) mp.le)
  have A : (0 : ℤ) < 2 ^ a := by positivity
  have b' : |s * 2 ^ a * d'| ≤ 2 ^ (a + L) * m := by
    rw [abs_mul, abs_mul, abs_of_pos A, show |s| = 1 by rcases hs with rfl | rfl <;> rfl, one_mul, pow_add, mul_assoc]; exact mul_le_mul_of_nonneg_left b A.le
  rw [abs_le] at b'
  have k0 := mul_le_mul_of_nonneg_right hk.1 mp.le
  have k1 := mul_lt_mul_of_pos_right hk.2 mp
  have B : (0 : ℤ) < 2 ^ (a + L) := by positivity
  rw [pow_succ] at hz
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have y2 : (m : ℤ) ∣ 2 ^ (L + 1) * z - s * d' := odd_dvd_of_dvd_pow_mul hM a ⟨k, by linear_combination hz⟩
  have cast : ∀ {a : ℤ}, (m : ℤ) ∣ a → (a : ZMod m) = 0 := fun h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  by_cases x0 : X = 0
  · have := cast (odd_dvd_of_dvd_pow_mul (a := z) hM (L + 1) (by convert y2.add ((z0 (by omega)).mul_left s) using 1; ring))
    rw [x0]; simpa using this
  · have gcd : Int.gcd m X = 1 := by
      rw [Int.gcd_natCast_natCast]; exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have unit : (after r m X n i).f = 1 ∨ (after r m X n i).f = -1 := fin.elim (· gcd) fun fin => by
      have := run_gcd r (Inversion.start m X) hM (n * i)
      erw [fin, Int.gcd_zero_right] at this
      replace this : (after r m X n i).f.natAbs = 1 := this.trans gcd
      omega
    rw [← sf unit] at td
    have ss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
    have := cast (odd_dvd_of_dvd_pow_mul (a := z * X - scale) hM (L + 1) (by
      convert ((y2.mul_left X).add (td.mul_left s)).add hc using 1
      linear_combination c * ss))
    have nz : (X : ZMod m) ≠ 0 := fun h => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
    push_cast at this
    rw [eq_mul_inv_iff_mul_eq₀ nz]; exact sub_eq_zero.1 this

end NistP.Inversion
