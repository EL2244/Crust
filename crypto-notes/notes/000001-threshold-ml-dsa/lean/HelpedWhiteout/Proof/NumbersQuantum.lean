import HelpedWhiteout.Statement.Quantum
import HelpedWhiteout.Proof.NumbersFigures
import Common.Hops.Main
/-! # The bound for a quantum adversary, and its numbers -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop
set_option exponentiation.threshold 600

theorem unforgeableQuantum_of (h : UnderGains) : UnforgeableQuantum :=
  fun G eS η a1 a2 fit w q d k qS 𝒜 c s => h G eS η a1 a2 fit w qS 𝒜.shadow _ s ((meets _ _ _ _ _).2 𝒜 q d k c)

namespace NumbersQuantum
theorem root_le {a a' x X δ t : ℝ} (d0 : 0 < δ) (t0 : 0 ≤ t) (dt : δ * t = 1) (h : a ≤ a') (h0 : 0 ≤ a') (hx : x ^ 2 ≤ X) :
    (√a + x) ^ 2 ≤ (1 + δ) * a' + (1 + t) * X := by
  have s : √a ^ 2 ≤ a' := (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h) 2).trans_eq (Real.sq_sqrt h0)
  generalize √a = r at s
  have e : (1 + δ) * r ^ 2 + (1 + t) * x ^ 2 - (r + x) ^ 2 = δ * (r - t * x) ^ 2 := by
    linear_combination (2 * r * x - t * x ^ 2) * dt
  have p : 0 ≤ δ * (r - t * x) ^ 2 := by positivity
  have u : (1 + δ) * r ^ 2 ≤ (1 + δ) * a' := mul_le_mul_of_nonneg_left s (by positivity)
  have v : (1 + t) * x ^ 2 ≤ (1 + t) * X := mul_le_mul_of_nonneg_left hx (by positivity)
  linarith
variable {q d h n c : ℕ} {μ : ℝ}
theorem collide_le (hd : d ≤ q) (hc : q + h + n ≤ c) (m0 : 0 ≤ μ) : (Gains.quantum q d h).collide 1 n μ ≤ 9 * c ^ 3 * μ := by
  have hd : (d : ℝ) ≤ q := by exact_mod_cast hd
  have hc : (q : ℝ) + h + n ≤ c := by exact_mod_cast hc
  have i : max (2 * (1 : ℝ) - 1) 0 = 1 := by norm_num
  simp only [Gains.quantum, Nat.cast_one]
  simp only [i, one_mul]
  have q0 : (0 : ℝ) ≤ q := by positivity
  have h0 : (0 : ℝ) ≤ h := by positivity
  have n0 : (0 : ℝ) ≤ n := by positivity
  have r : √(2 * ((d : ℝ) + h) * (q + h)) ≤ 3 / 2 * (q + h) := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc _ ≤ (3 * c) ^ 2 * (c * μ) := by gcongr; linarith
    _ = _ := by ring
theorem factor_le (hc : q + h + n ≤ c) (M : ℕ) : (Gains.quantum q d h).factor 1 n M ≤ 27 * c ^ 3 / M := by
  have hc : (q : ℝ) + h + n ≤ c := by exact_mod_cast hc
  simp only [Gains.quantum, Nat.cast_one, one_mul, mul_one]
  have h0 : (0 : ℝ) ≤ h := by positivity
  have n0 : (0 : ℝ) ≤ n := by positivity
  have p : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have b : Real.pi ^ 2 * (2 * q + (n + h)) ^ 3 ≤ 10 * (2 * c) ^ 3 := by gcongr; linarith
  have c3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  rw [← div_div]
  gcongr
  linarith
theorem hideE_le (hc : q + h + n ≤ c) (m0 : 0 ≤ μ) : (Gains.quantum q d h).hideE 1 n μ ≤ c * μ := by
  have hc : (q : ℝ) + h + n ≤ c := by exact_mod_cast hc
  have q0 : (0 : ℝ) ≤ q := by positivity
  simp only [Gains.quantum, Nat.cast_one, one_mul]
  gcongr; linarith
theorem hideX_le (hc : q + h + n ≤ c) (m0 : 0 ≤ μ) : (Gains.quantum q d h).hideX 1 n μ ^ 2 ≤ 4 * (d * c) * μ := by
  have hc : (q : ℝ) ≤ c := by exact_mod_cast (by omega : q ≤ c)
  simp only [Gains.quantum, Nat.cast_one, one_mul]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ = 4 * (d * q) * μ := by ring
    _ ≤ _ := by gcongr
theorem freshE_le (hc : q + h + n ≤ c) (m0 : 0 ≤ μ) (m : ℕ) : (Gains.quantum q d h).freshE 2 n m μ ≤ 2 * c * m * μ := by
  have hc : (q : ℝ) + h + n ≤ c := by exact_mod_cast hc
  have n0 : (0 : ℝ) ≤ n := by positivity
  simp only [Gains.quantum, Nat.cast_ofNat]
  gcongr; linarith
theorem freshX_le (hc : q + h + n ≤ c) (m0 : 0 ≤ μ) (m : ℕ) : (Gains.quantum q d h).freshX 2 n m μ ^ 2 ≤ 2 * c * m * μ :=
  (Real.sq_sqrt (by positivity)).trans_le (freshE_le (d := d) hc m0 m)

/-- The terms of the sessions, when `c` bounds all hash calls. -/
theorem sessions_le (G : Setting) {w s : ℕ} {x y : ℝ} (hn : n ≤ 2 ^ 64) (hd : d ≤ q) (hc : q + h + Sessions.mine G n w + 2 * s + 1 ≤ c)
    (xy : x ≤ y) (y0 : 0 ≤ y) : Sessions.terms G (1 / 2 ^ 77) n w ((Gains.quantum q d h).under (max · 1) s) x ≤
      1.0003 * y + 37 * c ^ 3 / 2 ^ 512 + (d * c + c) / 2 ^ 300 + 1 / 2 ^ 256 := by
  have n64 : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have kc : (Sessions.mine G n w : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : Sessions.mine G n w + 1 ≤ c)
  have c1 : q + h + (Sessions.mine G n w + 1 * s) ≤ c := by omega
  have c2 : q + h + (Sessions.mine G n w + 2 * s) ≤ c := by omega
  have c0 : (0 : ℝ) ≤ c := by positivity
  have c3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  have dc : (0 : ℝ) ≤ d * c := by positivity
  have cn : (c : ℝ) * n ≤ c * 2 ^ 64 := by gcongr
  have dn : (d * c : ℝ) * n ≤ d * c * 2 ^ 64 := by gcongr
  have nn : (n : ℝ) ^ 2 ≤ (2 ^ 64) ^ 2 := by gcongr
  have kn : ((Sessions.mine G n w : ℝ) + 1) * n ≤ c * 2 ^ 64 := by gcongr
  have f : 2 * (c : ℝ) * n * (1 / 2 ^ 487) ≤ c / 2 ^ 422 := by linarith
  have a1 := (freshE_le (d := d) c2 (μ := 1 / 2 ^ 487) (by positivity) n).trans f
  have a2 := (freshX_le (d := d) c2 (μ := 1 / 2 ^ 487) (by positivity) n).trans f
  have a3 := (hideE_le (d := d) c1 (μ := n / 2 ^ 384) (by positivity)).trans (show _ ≤ (c : ℝ) / 2 ^ 320 by linarith)
  have a4 := (hideX_le (d := d) c1 (μ := n / 2 ^ 384) (by positivity)).trans (show _ ≤ (d * c : ℝ) / 2 ^ 318 by linarith)
  have a5 := factor_le (d := d) c1 (2 ^ 512)
  have a6 := collide_le hd c1 (μ := 1 / 2 ^ 512) (by positivity)
  have a7 : ((Sessions.mine G n w : ℝ) + 1) * n / 2 ^ 512 ≤ c / 2 ^ 448 := by linarith
  have inner := root_le (δ := 1 / 2 ^ 16) (t := 2 ^ 16) (by positivity) (by positivity) (by norm_num) (add_le_add xy a1)
    (by clear * - y0; positivity) a2
  have late := (mul_le_mul_of_nonneg_left (add_le_add_right inner (1 / 2 ^ 500))
    (by positivity : (0 : ℝ) ≤ (1 + 1 / 2 ^ 77) ^ (n + 1))).trans 
    (mul_le_mul_of_nonneg_right (Rows.samplers n64) (by clear * - y0; positivity))
  have outer := root_le (δ := 1 / 2 ^ 16) (t := 2 ^ 16) (by positivity) (by positivity) (by norm_num)
    (add_le_add (add_le_add (add_le_add late a3) a5) a7) (by clear * - y0; positivity) a4
  refine (add_le_add (add_le_add a6 le_rfl) outer).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  linarith
theorem lattice_le (h : (n : ℝ) ≤ 2 ^ 64) (sp : Flurry.splitting 8.9 6 ≤ 1.6094) (x : ℝ) {y : ℝ} (y0 : 0 ≤ y) :
    Nonces.terms (1 / 2 ^ 220) 8.9 6 n x y ≤ 1.000001 / 2 ^ 156 + 1.60941 * (|x| + y) := by
  have r1 : Flurry.rounding n ≤ 1.000001 := Rows.exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have r0 : 1 ≤ Flurry.rounding n := Real.one_le_exp (by positivity)
  have e1 : Real.exp (n / 2 ^ 97) ≤ 1.000001 := Rows.exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have s0 : 0 ≤ Flurry.splitting 8.9 6 := (Real.exp_pos _).le
  have a := le_abs_self x
  have a0 := abs_nonneg x
  unfold Nonces.terms
  generalize Flurry.rounding n = r at *
  generalize |x| = z at *
  have b : r * Flurry.splitting 8.9 6 * (x + r * y) ≤ 1.000001 * 1.6094 * (1.000001 * (z + y)) :=
    calc _ ≤ r * Flurry.splitting 8.9 6 * (1.000001 * (z + y)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ _ := by gcongr
  have c : (n : ℝ) * (1 / 2 ^ 220) ≤ 1 / 2 ^ 156 := by linarith
  refine ((mul_le_mul_of_nonneg_left (add_le_add c b) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right e1 (by positivity))).trans ?_
  linarith
/-- All terms of the game, for lattice terms under `y`. -/
theorem terms_le (G : Setting) {w qS : ℕ} {x y : ℝ} (hN : G.N ≤ 128) (hn : requests G qS ≤ 2 ^ 64) (hd : d ≤ q)
    (hc : hashes G (q + h) qS w ≤ c) (xy : x ≤ y) (y0 : 0 ≤ y) :
    terms G qS w (Gains.quantum q d h)
      (Sessions.terms G (1 / 2 ^ 77) (requests G qS) w ((Gains.quantum q d h).under (max · 1) (qS + 1)) x) ≤
      1.0104 * y + c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 247 + 1 / 2 ^ 184 := by
  have S64 : (qS : ℝ) ≤ 2 ^ 64 := by
    have : qS ≤ 2 ^ 64 := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hn
    exact_mod_cast this
  have N7 : (G.N : ℝ) ≤ 128 := by exact_mod_cast hN
  have wk : 7 * w ≤ Sessions.mine G (requests G qS) w := Nat.le_add_left _ _
  unfold hashes at hc
  have c1 : q + h + (6 * (qS + 1) + 7 * w) ≤ c := by omega
  have c0 : (0 : ℝ) ≤ c := by positivity
  have c3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  have dc : (0 : ℝ) ≤ d * c := by positivity
  have inner := sessions_le (h := h) (c := c) G (w := w) (s := qS + 1) hn hd (by omega) xy y0
  have a1 : (G.N : ℝ) * qS / 2 ^ 256 ≤ 128 * 2 ^ 64 / 2 ^ 256 := by gcongr
  have a2 : (qS : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 64) ^ 2 / 2 ^ 512 := by gcongr
  have a3 := hideE_le (d := d) c1 (μ := 1 / 2 ^ 256) (by positivity)
  have a4 := hideX_le (d := d) c1 (μ := 1 / 2 ^ 256) (by positivity)
  have a5 := collide_le hd c1 (μ := 1 / 2 ^ 512) (by positivity)
  have outer := root_le (δ := 1 / 100) (t := 100) (by positivity) (by positivity) (by norm_num)
    (add_le_add (add_le_add inner a1) a3) (by clear * - y0; positivity) a4
  refine (add_le_add (add_le_add a5 a2) outer).trans ?_
  rw [add_mul (d : ℝ), one_mul]
  linarith
end NumbersQuantum

open NumbersQuantum in
theorem Rows.quantumFigures_of (h : UnforgeableQuantum) (r : Rows.RowsFit) : Rows.QuantumFigures := by
  intro N T f m most C pick h1 h2 h3 h4 h5 G w q d k qS c 𝒜 caps s hc hd hn
  refine (h G _ _ _ _ (r.1 N T f m most C pick h1 h2 h3 h4 h5) w q d k qS 𝒜 caps s).trans ?_
  have y0 : 0 ≤ World.rom.stmsis65 (Sessions.toSis (front 𝒜.shadow)) := ENNReal.toReal_nonneg
  have l := NumbersQuantum.lattice_le (n := requests G qS) (by exact_mod_cast hn) r.2.1
    (World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜.shadow))) y0
  have L0 := add_nonneg (abs_nonneg (World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜.shadow)))) y0
  refine (add_le_add le_rfl (terms_le G h3 hn hd hc l (by positivity))).trans ?_
  linarith
end HelpedWhiteout
