import Rime.Mldsa87.Proof.Commitments.RowSpec
open Rime.Mldsa87
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function Rime.Mldsa87 Rime.Lemmas.OneRound.Lat Real
open scoped ENNReal NNReal
open Rime.Lemmas.Ring (Ix blk)

theorem Block.Fits.a_pos {w : Block} {Vc Vf lam : ℝ} (h : w.Fits Vc Vf lam) : 0 < w.a := by
  obtain ⟨hS, -, hN, -⟩ := h
  unfold Block.a; positivity
theorem Block.Fits.lib {w : Block} {Vc Vf lam : ℝ} (h : w.Fits Vc Vf lam) :
    0 < √Vc ∧ 0 < √w.S ∧ 0 < √w.P ∧ 3 < √Vf ∧ 0 < √w.N ∧ 0 < √w.a ∧ √Vc ^ 2 = √w.S ^ 2 + √w.P ^ 2 ∧
    1 / √w.a ^ 2 = 1 / √w.S ^ 2 + 1 / √w.N ^ 2 ∧ 4 ≤ √w.S ^ 2 - √w.a ^ 2 ∧ 2 ≤ √w.S * √w.P / √Vc := by
  have ha := h.a_pos
  obtain ⟨hS, hP, hN, hc, hconv, hroom, hf, -⟩ := h
  have hc0 : 0 < Vc := by linarith
  refine ⟨sqrt_pos.2 hc0, sqrt_pos.2 hS, sqrt_pos.2 hP, lt_sqrt_of_sq_lt (by linarith), sqrt_pos.2 hN, sqrt_pos.2 ha,
    ?_, ?_, ?_, ?_⟩
  · rw [sq_sqrt hc0.le, sq_sqrt hS.le, sq_sqrt hP.le, hc]
  · rw [sq_sqrt ha.le, sq_sqrt hS.le, sq_sqrt hN.le, Block.a]; field_simp; ring
  · rw [sq_sqrt ha.le, sq_sqrt hS.le]; exact hroom
  · rw [le_div_iff₀ (sqrt_pos.2 hc0), ← sqrt_mul hS.le]
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_sqrt hc0.le]; linarith
theorem Block.Fits.room {w : Block} {Vc Vf lam : ℝ} (h : w.Fits Vc Vf lam) :
    2 ≤ √w.Z ∧ 0 < √w.a ∧ 2 * √w.a ≤ √w.Z * √(√w.a ^ 2 - √w.Z ^ 2) := by
  have ha := h.a_pos
  obtain ⟨-, -, -, -, -, -, -, -, hZ, hr⟩ := h
  refine ⟨le_sqrt_of_sq_le (by linarith), sqrt_pos.2 ha, ?_⟩
  rw [sq_sqrt ha.le, sq_sqrt (by linarith), ← sqrt_mul (by linarith)]
  refine le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_sqrt ha.le]; linarith

theorem given : Given := by
  intro ρ one two h1 h2 hrow
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1.lib
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h2.lib
  refine ⟨⟨one, two, ⟨h1, h2⟩, hrow, ⟨blk 8 7 √ρ.vc1 √ρ.vc2, blk 8 7 √one.S √two.S, blk 8 7 √one.P √two.P,
    blk 8 7 √ρ.vx1 √ρ.vx2, blk 8 7 √one.N √two.N, blk 8 7 √one.a √two.a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ <;> rintro (i | i) <;> assumption

theorem low_iff {wb : ℕ} (h : wb ≤ 32) (ct : Rime.Dig) : low wb ct = true ↔ Rime.le ct ≡ 0 [MOD 2 ^ wb] := by
  have e : Rime.le ct = Rime.le (Rime.B.take 4 ct) + 2 ^ wb * (2 ^ (32 - wb) *
      ∑ i : Fin 60, (ct (Fin.natAdd 4 i)).val * 256 ^ i.val) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h, Finset.mul_sum]
    refine (Fin.sum_univ_add (a := 4) (b := 60) fun i => (ct i).val * 256 ^ i.val).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : 0 + i.val < 64 := by omega
      simp only [Rime.B.take, Rime.B.slice, dif_pos hi, Fin.val_castAdd]
      congr 3; exact Fin.ext (by simp)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_natAdd, pow_add]; ring
  rw [low, decide_eq_true_iff, Nat.ModEq, Nat.zero_mod, e, Nat.add_mul_mod_self_left]
theorem card_le_modEq (k r s : ℕ) (hr : 0 < r) (h : 256 ^ k = r * s) :
    (Finset.univ.filter fun x : Rime.B k => Rime.le x ≡ 0 [MOD r]).card = s := by
  have h1 : (Finset.univ.filter fun x : Rime.B k => Rime.le x ≡ 0 [MOD r]).card =
      ((Finset.range (256 ^ k)).filter fun v => v ≡ 0 [MOD r]).card := by
    refine Finset.card_bij (fun x _ => (finFunctionFinEquiv x : ℕ)) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (finFunctionFinEquiv x).2, ?_⟩
      rw [finFunctionFinEquiv_apply]
      exact (Finset.mem_filter.1 hx).2
    · intro a _ b _ hab
      exact finFunctionFinEquiv.injective (Fin.ext hab)
    · intro v hv
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
      refine ⟨finFunctionFinEquiv.symm ⟨v, Finset.mem_range.1 h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [Rime.le, ← finFunctionFinEquiv_apply, Equiv.apply_symm_apply]
      exact h2
  rw [h1, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hr, h, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hr]
  simp
theorem card_bytes (k : ℕ) : Fintype.card (Rime.B k) = 256 ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
theorem pow_bytes {k w : ℕ} (h : w ≤ 8 * k) : 256 ^ k = 2 ^ w * 2 ^ (8 * k - w) := by
  rw [← pow_add, Nat.add_sub_cancel' h, pow_mul]; rfl
theorem share : Share := by
  intro wb h
  have hN := pow_bytes (k := 64) (w := wb) (by omega)
  have hc := card_le_modEq 64 _ _ (by positivity) hN
  simp only [low_iff h]
  rw [hc, card_bytes, hN]
  generalize 8 * 64 - wb = s
  push_cast
  field_simp

theorem e1_bounds : 1 ≤ Renyi.Resp.e1 (2 ^ (-400 : ℤ)) ∧ Renyi.Resp.e1 (2 ^ (-400 : ℤ)) ≤ exp (1 / 2 ^ 398) := by
  have e : (1 : ℝ) / 2 ^ 398 = 4 * 2 ^ (-400 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, show (400 : ℕ) = 398 + 2 from rfl, pow_add]; field_simp; norm_num
  have h0 : (0 : ℝ) < 2 ^ (-400 : ℤ) := by positivity
  have h1 : (2 : ℝ) ^ (-400 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [e]
  generalize (2 : ℝ) ^ (-400 : ℤ) = x at h0 h1
  have h2 : x ≤ 1 / 2 := by simpa using h1
  unfold Renyi.Resp.e1
  refine ⟨by rw [le_div_iff₀ (by linarith)]; linarith, le_trans ?_ (add_one_le_exp _)⟩
  rw [div_le_iff₀ (by linarith)]; nlinarith
theorem cellFactor_bounds (ρ : Mldsa87.Row) : 1 ≤ (cellFactor ρ : ℝ) ∧ (cellFactor ρ : ℝ) ≤ exp (ρ.K / 2 ^ 398) := by
  obtain ⟨h1, h2⟩ := e1_bounds
  rw [cellFactor, NNReal.coe_pow, Real.coe_toNNReal _ (by linarith), div_eq_mul_one_div, exp_nat_mul]
  exact ⟨one_le_pow₀ h1, pow_le_pow_left₀ (by linarith) h2 _⟩
theorem two_rpow_le : (2 : ℝ) ^ (-98.5 : ℝ) ≤ 3 / 2 ^ 100 := by
  have e : (2 : ℝ) ^ (-98.5 : ℝ) = √8 / 2 ^ 100 := by
    rw [sqrt_eq_rpow, show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← rpow_mul (by norm_num), ← rpow_natCast,
      ← rpow_sub (by norm_num)]
    norm_num
  rw [e]
  gcongr
  exact sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
theorem step_ge (ρ : Mldsa87.Row) (n : ℕ) :
    ((sumFactor ρ : ℝ) * hintFactor ρ * cellFactor ρ ^ (n + 1)) ^ 2 * (1 + 1 / (2 ^ 10 * n)) ≤ step ρ n := by
  obtain ⟨h1, h2⟩ := cellFactor_bounds ρ
  have h3 : (cellFactor ρ : ℝ) ^ (n + 1) ≤ exp ((n + 1 : ℕ) * (ρ.K / 2 ^ 398)) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) h2 _
  rw [step, mul_comm, sumFactor, hintFactor, Real.coe_toNNReal _ (exp_pos _).le, Real.coe_toNNReal _ (exp_pos _).le]
  gcongr
  refine le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h3 (by positivity)) 2) ?_
  rw [← exp_add, ← exp_add, ← exp_nat_mul]
  refine exp_le_exp.2 ?_
  have hm : (0 : ℝ) ≤ ρ.m := Nat.cast_nonneg _
  have hK : (0 : ℝ) ≤ ρ.K := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left two_rpow_le hm
  have h5 : (ρ.K : ℝ) / 2 ^ 238 * 2 ≤ ρ.K / 2 ^ 98 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h6 : ((n + 1 : ℕ) : ℝ) * (ρ.K / 2 ^ 398) * 2 = ρ.K * (n + 1) / 2 ^ 397 := by
    rw [show (398 : ℕ) = 397 + 1 from rfl, pow_succ]; push_cast; field_simp
  have h7 : (ρ.m : ℝ) * (3 / 2 ^ 100) * 2 + ρ.m / 2 ^ 98 * 2 = 7 * ρ.m / 2 ^ 99 := by ring
  rw [← h6, ← h7]
  generalize ((n + 1 : ℕ) : ℝ) * (ρ.K / 2 ^ 398) = s
  push_cast
  linarith
theorem grow_aux {n a b t c : ℝ} {k : ℕ} (hn : n = k) (n1 : 1 ≤ n) (n2 : n ≤ 2 ^ 68) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (t0 : 0 ≤ t) (a1 : a ≤ 1 / 2 ^ 20) (b1 : b ≤ 1 / 2 ^ 20) (t1 : t ≤ 1 / 2 ^ 100) (c0 : 0 ≤ c) (c1 : c ≤ exp t) :
    grow c ((1 + 1 / (2 ^ 10 * n)) * exp (7 * a + b + 2 * (n + 1) * t)) k ≤
      exp ((n + 2) * (8 * a + 2 * b + 4 * n * t) + 1 / 2 ^ 9) := by
  have c3 : c ^ k ≤ exp (n * t) := by
    rw [hn, exp_nat_mul]; exact pow_le_pow_left₀ c0 c1 _
  rw [grow, ← hn]
  obtain ⟨D, hD⟩ : ∃ D, D = 7 * a + b + 2 * (n + 1) * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (2 ^ 10 * n) := ⟨_, rfl⟩
  rw [← hD, ← hy]
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have D1 : D ≤ 1 / 2 ^ 10 := by nlinarith
  have x1 : exp D ≤ 1 + 1.001 * D := by
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := D) (by rw [abs_of_nonneg D0]; linarith))).2
    nlinarith
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have yn : y * n = 1 / 2 ^ 10 := by rw [hy]; field_simp
  have y1 : y ≤ 1 / 2 ^ 10 := by nlinarith
  have x2 : (1 + y) * exp D ≤ exp (y + D) := by
    rw [exp_add]; gcongr; linarith [add_one_le_exp y]
  have x3 : ((1 + y) * exp D - 1) * n ≤ 1 / 2 ^ 10 + 1.002 * n * D := by
    have : (1 + y) * exp D - 1 ≤ y + 1.002 * D := by nlinarith
    nlinarith
  calc _ ≤ exp (n * t) * exp (1 / 2 ^ 10 + 1.002 * n * D) * exp (y + D) := by gcongr
    _ ≤ _ := by
      rw [← exp_add, ← exp_add]
      refine exp_le_exp.2 ?_
      have na := mul_nonneg (sub_nonneg.2 n1) a0
      have nb := mul_nonneg (sub_nonneg.2 n1) b0
      have nt := mul_nonneg (sub_nonneg.2 n1) t0
      have nn := mul_nonneg (sub_nonneg.2 n1) nt
      rw [hD]; nlinarith
theorem div_pow_le {x : ℝ} (h : x ≤ 256) (i j : ℕ) : x / 2 ^ (i + 8 + j) ≤ 1 / 2 ^ i := by
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  rw [div_le_div_iff₀ (by positivity) h2, pow_add, pow_add]
  nlinarith
theorem div_pow_add (x : ℝ) (i j : ℕ) : x / 2 ^ i = 2 ^ j * (x / 2 ^ (i + j)) := by
  rw [pow_add]; field_simp
theorem grow_le (ρ : Mldsa87.Row) {n : ℕ} (hK : ρ.K ≤ 256) (hm : ρ.m ≤ 256) (h1 : 1 ≤ n) (h2 : n ≤ 2 ^ 68) :
    grow (cellFactor ρ) (step ρ n) n ≤ exp (kap ρ n) := by
  obtain ⟨c1, c2⟩ := cellFactor_bounds ρ
  have K2 : (ρ.K : ℝ) ≤ 256 := by exact_mod_cast hK
  have m2 : (ρ.m : ℝ) ≤ 256 := by exact_mod_cast hm
  have h := grow_aux (n := n) (a := ρ.m / 2 ^ 99) (b := ρ.K / 2 ^ 98) (t := ρ.K / 2 ^ 398) rfl (by exact_mod_cast h1)
    (by exact_mod_cast h2) (by positivity) (by positivity) (by positivity) (div_pow_le m2 20 71) (div_pow_le K2 20 70)
    (div_pow_le K2 100 290) (zero_le_one.trans c1) c2
  have e1 : (ρ.K : ℝ) * (n + 1) / 2 ^ 397 = 2 * (n + 1) * (ρ.K / 2 ^ 398) := by
    rw [div_pow_add _ 397 1, mul_div_right_comm, pow_one, mul_comm _ ((n : ℝ) + 1), mul_assoc]
  have e2 : (ρ.K : ℝ) * n / 2 ^ 396 = 4 * n * (ρ.K / 2 ^ 398) := by
    rw [div_pow_add _ 396 2, mul_div_right_comm, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm _ (n : ℝ), mul_assoc]
  rw [step, kap, e1, e2, mul_div_assoc 7, show (ρ.m : ℝ) / 2 ^ 96 = 8 * (ρ.m / 2 ^ 99) by ring,
    show (ρ.K : ℝ) / 2 ^ 97 = 2 * (ρ.K / 2 ^ 98) by ring]
  exact h
end Rime.Lemmas.OneRound.Tok
