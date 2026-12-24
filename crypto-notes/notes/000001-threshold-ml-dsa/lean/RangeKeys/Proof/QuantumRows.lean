import RangeKeys.Statement.Quantum
import RangeKeys.Proof.AtRows
/-! # The bound against quantum adversaries at the rows, with numbers -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Solver
open Common ShortLived ShortLived.Rows Finset Real

/-- The root form costs a factor 1.001 and a thousand times the square of the added term. -/
theorem root_le {a y x : ℝ} (h : a ≤ y) (hy : 0 ≤ y) (hx : 0 ≤ x) : (√a + x) ^ 2 ≤ 1.001 * y + 1001 * x ^ 2 := by
  have h1 := sqrt_le_sqrt h
  have h2 := sq_sqrt hy
  have h3 : (√a + x) ^ 2 ≤ (√y + x) ^ 2 := by gcongr
  nlinarith [sq_nonneg (√y - 1000 * x)]
section Gains
variable {k d h o c : ℕ} (hc : k + h + o ≤ c)
include hc
theorem factor_le : (Rules.quantum k d h).factor 1 o (2 ^ 512) ≤ 27 * c ^ 3 / 2 ^ 512 := by
  have e : (k + h + o : ℝ) ≤ c := by exact_mod_cast hc
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ c ^ 3 := by positivity
  simp only [Rules.quantum, Gains.quantum, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  calc _ ≤ (3.15 ^ 2 * (2 * c) ^ 3 / (3 * 2 ^ 512) : ℝ) := by
        gcongr
        · exact pi_lt_d2.le
        · linarith
    _ ≤ _ := by rw [mul_pow]; linarith
theorem collide_le (hd : d ≤ k) : (Rules.quantum k d h).collide 2 o (1 / 2 ^ 512) ≤ 271 * c ^ 3 / 2 ^ 512 := by
  have e : (k + h + o : ℝ) ≤ c := by exact_mod_cast hc
  have e' : (d : ℝ) ≤ k := by exact_mod_cast hd
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ c ^ 3 := by positivity
  simp only [Rules.quantum, Gains.quantum]
  rw [show max (2 * ((2 : ℕ) : ℝ) - 1) 0 = 3 by norm_num, Nat.cast_ofNat]
  have r : √(2 * (3 * d + 2 * h) * (3 * k + 2 * h)) ≤ (4.25 * c : ℝ) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ (2 * (3 * c) * (3 * c) : ℝ) := by gcongr <;> linarith
      _ ≤ _ := by nlinarith [sq_nonneg (c : ℝ)]
  calc _ ≤ ((2 * (4.25 * c) + c) ^ 2 * (3 * c * (1 / 2 ^ 512)) : ℝ) := by gcongr <;> linarith
    _ = 270.75 * c ^ 3 / 2 ^ 512 := by ring
    _ ≤ _ := by linarith
theorem hideX_sq {μ : ℝ} (h0 : 0 ≤ μ) : (Rules.quantum k d h).hideX 1 o μ ^ 2 ≤ 4 * (d * c * μ) := by
  have e : (k : ℝ) ≤ c := by exact_mod_cast (show k ≤ c by omega)
  simp only [Rules.quantum, Gains.quantum]
  rw [mul_pow, sq_sqrt (by positivity), Nat.cast_one, one_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  gcongr
theorem hideE_le {μ : ℝ} (h0 : 0 ≤ μ) : (Rules.quantum k d h).hideE 1 o μ ≤ c * μ := by
  have e : (o + 1 * h : ℝ) ≤ c := by exact_mod_cast (show o + 1 * h ≤ c by omega)
  simp only [Rules.quantum, Gains.quantum, Nat.cast_one]
  gcongr
end Gains
/-- The value of `Setting.lift` at these sizes, for a lattice part of at most `y`. -/
theorem lift_le (G : Setting) (hN : G.N ≤ 128) (hU : G.U ≤ 2 ^ 40) (hΛ : G.Λ ≤ 2 ^ 13) {k d h o c : ℕ} (hc : k + h + o ≤ c)
    (hd : d ≤ k) {x y : ℝ} (hx : x ≤ y) (hy : 0 ≤ y) : G.lift (.quantum k d h) o x ≤
      1.001 * y + (c ^ 3 * (299 / 2 ^ 512) + (d + 1) * c * (4004 / 2 ^ 390) + 1.001 / 2 ^ 271) := by
  have g1 := factor_le (d := d) hc
  have g2 := collide_le hc hd
  have q0 : (1 : ℝ) / q ^ 17 ≤ 1 / 2 ^ 390 := by norm_num [q]
  have g3 : (Rules.quantum k d h).hideX 1 o (1 / q ^ 17) ^ 2 ≤ 4 * (d * c * (1 / 2 ^ 390)) :=
    (hideX_sq hc (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ (Rules.quantum k d h).hideX 1 o (1 / q ^ 17) := by simp only [Rules.quantum, Gains.quantum]; positivity
  have g4 : (Rules.quantum k d h).hideE 1 o (1 / q ^ 17) ≤ c * (1 / 2 ^ 390) := (hideE_le hc (by positivity)).trans (by gcongr)
  have c3 : (G.U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c4 : (G.N : ℝ) ≤ 128 := by exact_mod_cast hN
  have c5 : (G.Λ : ℝ) ≤ 2 ^ 13 := by exact_mod_cast hΛ
  have g5 : ((G.U * G.N * G.Λ) ^ 2 / (2 * q ^ 17) : ℝ) ≤ 1 / 2 ^ 271 :=
    calc _ ≤ ((2 ^ 40 * 128 * 2 ^ 13) ^ 2 / (2 * q ^ 17) : ℝ) := by gcongr
      _ ≤ _ := by norm_num [q]
  have n3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  have n1 : (0 : ℝ) ≤ c := by positivity
  have dc : (0 : ℝ) ≤ d * c := by positivity
  refine (root_le (y := y + (271 * c ^ 3 / 2 ^ 512 + 27 * c ^ 3 / 2 ^ 512 + c * (1 / 2 ^ 390) + 1 / 2 ^ 271))
    (by linarith) (by positivity) g3').trans ?_
  nlinarith
theorem stock_nonneg {G : Setting} (E : Fin G.f ↪ Party G) (𝒜 : Adversary G) (W : Widths) : 0 ≤ stock E 𝒜 W :=
  sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (stmsis_nonneg _)
/-- The value of the bound at the rows, for the gains of a quantum adversary. -/
theorem bound_le {G : Setting} {E w} (hG : G.Fit E w) {r} (hr : G.OnRow r) (hU : G.U ≤ 2 ^ 40) (hΛ : G.Λ ≤ 2 ^ 13)
    (𝒜 : Adversary G) {k d h n m c : ℕ} (hc : k + h + G.extra w n m ≤ c) (hd : d ≤ k) (hc' : c ≤ 2 ^ 256) :
    bound E 𝒜 r.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) w n m (.quantum k d h) ≤ outer 𝒜 m + 1.0051 * stock E 𝒜 r.widths +
      (c ^ 3 * (299 / 2 ^ 512) + (d + 1) * c * (4004 / 2 ^ 390) + 1.002 / 2 ^ 271) := by
  obtain ⟨-, -, -, fac⟩ := rowsFit r hr.1 G.L
  rw [← hr.signer] at fac
  have l : lattice E 𝒜 r.widths (1 / 2 ^ 77) ≤ 1.004 * stock E 𝒜 r.widths := by
    rw [lattice, stock, mul_sum]
    exact sum_le_sum fun τ _ => lattice_le (fac hr.2.2.2.2.2.2) _ (stmsis_nonneg _)
  have p := stock_nonneg E 𝒜 r.widths
  have m1 : m ≤ G.extra w n m := by unfold Setting.extra; nlinarith [Nat.zero_le (2 * G.N * G.Λ + G.N * w), Nat.zero_le n]
  unfold bound
  set o := G.extra w n m
  have c1 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hr.2.2.2.2.2.2.trans (cap_le r hr.1)
  have c2 : (k + h + o : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hc.trans hc'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (G.U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have g : (Rules.quantum k d h).set 2 (4 * G.L + 8 * m + 4 + o) G.L (G.L * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine set_le (d := d) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      push_cast; linarith [show (4 * 4640 + 4 : ℝ) ≤ 2 ^ 256 by norm_num]
    · calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g' : G.U * (Rules.quantum k d h).set 2 (4 * G.L + 8 * m + 4 + o) G.L (G.L * (16 / 2 ^ 1000)) ≤ 2 ^ 40 * (2 * (1 / 2 ^ 361)) :=
    (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)).trans (by gcongr)
  have := lift_le G hG.size.2 hU hΛ hc hd (add_le_add g' l) (by positivity)
  linarith
theorem atRows_of (hQ : Quantumly) : AtRows := by
  intro G E w hG r hr hU hΛ 𝒜 k d h n m c caps hA hc hd hc'
  have fit := (rowsFit r hr.1 G.L).1
  rw [← hr.signer] at fit
  have b := (hQ G E w hG _ _ _ fit 𝒜 k d h n m caps hA).trans (bound_le hG hr hU hΛ _ hc hd hc')
  have p := stock_nonneg E 𝒜.shadow r.widths
  have n3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  have dc : (0 : ℝ) ≤ (d + 1) * c := by positivity
  linarith
end RangeKeys.Solver
