import Flurry.Statement.OneTarget
import Flurry.Proof.FiguresQuantum
/-! # One target for all keys: the rows, and the bound in numbers -/
set_option exponentiation.threshold 1100
noncomputable section
open Common
namespace Flurry.OneTarget
open Classical Finset Function Strong Setup ShortLived.Draw
variable {G : Setting} {w : ℕ}

/-! ## The rows -/
theorem table_fits : ∀ e ∈ Rows.table, 25 * 51126272 * e.large + 100 * 73759 < 73759 * 4096 * norm2 e.y1 ∧
    128 * 4096 * 2003 * norm2 e.y2 ≤ 25 * 73728 * 2 ^ 28 := by decide +kernel
theorem keeps (N T U) (C : Finset (Fin N)) : (Rows.setting true N T U C).Keeps 25.28 6 := by
  obtain ⟨⟨a, -, b, c, d, -, e⟩, f⟩ := Rows.keeps true N T U C
  refine ⟨⟨a, by norm_num [Setting.machine], b, c, d, ?_, e⟩, fun D => ⟨?_, (f D).2⟩⟩
  · show 4 ≤ spread [1, 7] ^ 2 - 25.28 ^ 2
    rw [Rows.sq_piece.1]; norm_num
  · obtain ⟨-, -, -, -, w1, -⟩ := Rows.table_ok _ (Rows.entry_mem D)
    show (((Rows.entry D).large : ℕ) : ℝ) / (spread (Rows.entry D).y1 ^ 2 - 4) < 1 / 25.28 ^ 2 - 1 / spread [1, 7] ^ 2
    rw [Rows.sq_piece.1]
    exact (Rows.div_lt w1 (by norm_num) (table_fits _ (Rows.entry_mem D)).1).trans_eq (by norm_num)
theorem splits {M : Machine} (h1 : M.a1 = 25.28) (h2 : M.a2 = 6) : Splits M 25.2 5.6 := by
  have r1 : (2.0095 : ℝ) ≤ √(25.28 ^ 2 - 25.2 ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
  have r2 : (2.15 : ℝ) ≤ √(6 ^ 2 - 5.6 ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
  rw [Splits, h1, h2]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩
theorem caps {N T U} {C : Finset (Fin N)} (h : N ≤ 128) : Caps ((Rows.setting true N T U C).machine 25.28 6) N (2 ^ 28) := by
  intro D
  show (N : ℝ) * (spread (Rows.entry D).y2 ^ 2 - 4) * (1 / 6 ^ 2 - 1 / spread [1, 3] ^ 2) ≤ (2 ^ 28 : ℕ)
  have t : (128 * 4096 * 2003 * norm2 (Rows.entry D).y2 : ℝ) ≤ 25 * 73728 * 2 ^ 28 := by
    exact_mod_cast (table_fits _ (Rows.entry_mem D)).2
  obtain ⟨-, -, -, -, -, w2, -⟩ := Rows.table_ok _ (Rows.entry_mem D)
  have w : (100 : ℝ) ≤ norm2 (Rows.entry D).y2 := by exact_mod_cast w2
  have n : (N : ℝ) ≤ 128 := by exact_mod_cast h
  rw [Rows.sq_piece.2, spread_sq]
  generalize (norm2 (Rows.entry D).y2 : ℝ) = x at *
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right n (show 0 ≤ 4096 / 25 * x - 4 by linarith)]
theorem factor_le {k : ℕ} (hk : k ≤ 2 ^ 40) : atRows.step ^ k * rounding (atRows.cap + 1) ≤ 1 + 1 / 2 ^ 30 := by
  have k40 : (k : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hk
  simp only [Widths.step, atRows, rounding, ← Real.exp_add, ← Real.exp_nat_mul]
  refine (Real.exp_le_exp.2 (show _ ≤ (3 / 2 ^ 32 : ℝ) by push_cast; linarith)).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
theorem rowsFit : RowsFit := ⟨fun N T U C h => ⟨keeps N T U C, splits rfl rfl, caps h⟩, fun _ => factor_le⟩

/-! ## The terms for keys -/
theorem planting {U : ℕ} (h : U ≤ 2 ^ 40) : (U : ℝ) / 2 ^ 190 + U ^ 3 / 2 ^ 15357 ≤ 1 / 2 ^ 150 + 1 / 2 ^ 200 := by
  have U40 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast h
  have p : (2 : ℝ) ^ 320 ≤ 2 ^ 15357 := pow_le_pow_right₀ one_le_two (by norm_num)
  refine add_le_add ((div_le_div_of_nonneg_right U40 (by positivity)).trans_eq (by norm_num)) ?_
  generalize (2 : ℝ) ^ 15357 = y at p
  calc _ ≤ ((2 : ℝ) ^ 40) ^ 3 / 2 ^ 320 := by gcongr
    _ ≤ _ := by norm_num
/-- The terms for keys on the rows, with any upper bounds on the advantages against MLWE-G. -/
theorem keys_le (ℬ : Player G (Many G w)) (hU : G.U ≤ 2 ^ 40) {x : ℕ → ℝ}
    (hx : ∀ τ, |mlweG 25.2 5.6 (toKey 25.28 6 25.2 5.6 Past (wrap ℬ) τ)| ≤ x τ) :
    keyTerms atRows ℬ ≤ 1.0001 * (∑ τ ∈ range G.U, x τ + World.rom.stmsis65 (toSis ℬ)) + 1.001 / 2 ^ 150 := by
  have r0 (v) : 1 ≤ rounding v := Real.one_le_exp (by positivity)
  have s0 (k) : 0 ≤ atRows.step ^ k := pow_nonneg (mul_nonneg (zero_le_one.trans (r0 _)) (zero_le_one.trans (r0 _))) k
  have f (k) (hk : k ≤ G.U) : atRows.step ^ k * rounding (atRows.cap + 1) ≤ 1.0001 :=
    (factor_le (hk.trans hU)).trans (by norm_num)
  have y0 : 0 ≤ World.rom.stmsis65 (toSis ℬ) := ENNReal.toReal_nonneg
  have one : atRows.step ^ G.U ≤ 1.0001 := (le_mul_of_one_le_right (s0 _) (r0 _)).trans (f _ le_rfl)
  have a : ∑ τ ∈ range G.U, atRows.step ^ τ * rounding (atRows.cap + 1) * mlweG 25.2 5.6 (toKey 25.28 6 25.2 5.6 Past (wrap ℬ) τ) ≤
      1.0001 * ∑ τ ∈ range G.U, x τ := by
    rw [mul_sum]
    exact sum_le_sum fun τ hτ => (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hx τ))
      (mul_nonneg (s0 _) (zero_le_one.trans (r0 _)))).trans
      (mul_le_mul_of_nonneg_right (f τ (mem_range.1 hτ).le) ((abs_nonneg _).trans (hx τ)))
  have p := planting hU
  have b : atRows.step ^ G.U * (World.rom.stmsis65 (toSis ℬ) + G.U / 2 ^ 190 + G.U ^ 3 / 2 ^ 15357) ≤
      1.0001 * (World.rom.stmsis65 (toSis ℬ) + (1 / 2 ^ 150 + 1 / 2 ^ 200)) :=
    (mul_le_mul_of_nonneg_left (by rw [add_assoc]; exact add_le_add le_rfl p) (s0 _)).trans
      (mul_le_mul_of_nonneg_right one (by positivity))
  refine (add_le_add a b).trans ?_
  generalize World.rom.stmsis65 (toSis ℬ) = y
  linarith

/-! ## The other terms -/
theorem factors {v : ℕ} (hU : G.U + v ≤ 2 ^ 64) : Real.exp (v / 2 ^ 97) ≤ 1.0005 ∧ (1 + 1 / 2 ^ 77 : ℝ) ^ (G.U + v) ≤ 1.0005 := by
  have v64 : (v : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : v ≤ 2 ^ 64)
  refine ⟨exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith), ?_⟩
  refine (pow_le_pow_left₀ (by positivity) (b := Real.exp (1 / 2 ^ 77)) (by linarith [Real.add_one_le_exp (1 / 2 ^ 77 : ℝ)]) _).trans ?_
  rw [← Real.exp_nat_mul]
  have : ((G.U + v : ℕ) : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hU
  exact exp_small (by positivity) (by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)
theorem inner_le {E : Event G} {𝒜 : Player G (Forgery G)} {v : ℕ} {keys κ point e : ℝ} (wide : G.Wide) (hU : G.U + v ≤ 2 ^ 64)
    (κ0 : 0 ≤ κ) (e0 : 0 ≤ e) (k1 : keys ≤ κ) (hp : point ≤ e) :
    (1 + 1 / 2 ^ 77 : ℝ) ^ (G.U + v) * (point + Real.exp (v / 2 ^ 97) * (deferred E 𝒜 v + keys)) ≤
      1.0005 * (e + 1.0005 * (1 / 2 ^ 156 + κ)) := by
  have v64 : (v : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : v ≤ 2 ^ 64)
  have d : deferred E 𝒜 v ≤ 1 / 2 ^ 156 := by rw [deferred, if_pos wide, div_le_iff₀ (by positivity)]; linarith
  exact (mul_le_mul_of_nonneg_left (add_le_add hp ((mul_le_mul_of_nonneg_left (add_le_add d k1) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (factors hU).1 (by positivity)))) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (factors hU).2 (by positivity))
theorem counted_sum {L a b c d e : ℝ} (S0 : 0 ≤ L) (ha : a ≤ 1 / 2 ^ 257) (hb : b ≤ 1 / 2 ^ 200) (hc : c ≤ 1 / 2 ^ 200)
    (hd : d ≤ 1 / 2 ^ 180) (he : e ≤ 1 / 2 ^ 128) : a + (b + c) + (1 / 2 ^ 200 + 1 / 2 ^ 190 + 1 / 2 ^ 192 + 1 / 2 ^ 257 +
      1.0005 * (1 / 2 ^ 200 + 1.0005 * (1 / 2 ^ 156 + (1.0001 * L + 1.001 / 2 ^ 150))) + d + e) ≤
      1.002 * L + (1 / 2 ^ 128 + 1 / 2 ^ 149) := by
  linarith
/-- The terms for a classical adversary, given a bound on those for keys. -/
theorem terms_counted {E : Event G} {𝒜 : Player G (Forgery G)} {q n₀ qS qD v : ℕ} {keys L : ℝ} (wide : G.Wide) (h3 : G.N ≤ 128)
    (hq : q + mine G (2 * qS) + 7 * w + n₀ ≤ 2 ^ 128) (hS : qS ≤ 2 ^ 64) (hD : qD ≤ 2 ^ 64) (hU : G.U + v ≤ 2 ^ 64) (S0 : 0 ≤ L)
    (k1 : keys ≤ 1.0001 * L + 1.001 / 2 ^ 150) :
    Flurry.terms (1 / 2 ^ 77) E 𝒜 (2 * qS) qD v
      (.of (((Rules.counted q).under id n₀).under id (7 * w)) (mine G (2 * qS)) G.N qD v) keys ≤
      1.002 * L + (1 / 2 ^ 128 + 1 / 2 ^ 149) := by
  have v64 : (v : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : v ≤ 2 ^ 64)
  set m := mine G (2 * qS)
  have hq' : (q : ℝ) + m + 7 * w + n₀ ≤ 2 ^ 128 := by exact_mod_cast hq
  have N7 : (G.N : ℝ) ≤ 128 := by exact_mod_cast h3
  have S64 : (qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hS
  have D64 : (qD : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hD
  have up {x y : ℝ} (h : x ≤ y) (h0 : 0 ≤ y) : (x.toNNReal : ℝ) ≤ y := by rw [Real.coe_toNNReal']; exact max_le h h0
  set s : ℝ := q + m + 7 * w + n₀
  have s0' : 0 ≤ s := by positivity
  have m0 : (m : ℝ) ≤ 2 ^ 128 := by
    have : (0 : ℝ) ≤ q + 7 * w + n₀ := by positivity
    linarith
  set b := Losses.of (((Rules.counted q).under id n₀).under id (7 * w)) m G.N qD v with hb
  have one : ((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ) = s := by push_cast; ring
  have sq : s * (s - 1) / 2 ≤ 2 ^ 255 := by nlinarith
  have b1 : (b.collide : ℝ) ≤ 1 / 2 ^ 257 := up (by
    show (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ)) * (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ) - 1) / 2 *
      (1 / 2 ^ 512) ≤ _
    rw [one]; linarith) (by positivity)
  have b2 : (b.pairE : ℝ) ≤ 1 / 2 ^ 128 := up (by
    show (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ)) * (1 / 2 ^ 256) ≤ _
    rw [one]; calc _ ≤ (2 : ℝ) ^ 128 * (1 / 2 ^ 256) := by gcongr
      _ = _ := by norm_num) (by positivity)
  have b3 : (b.seedE : ℝ) ≤ 1 / 2 ^ 192 := up (by
    show (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ)) * (qD / 2 ^ 384) ≤ _
    rw [one]; calc _ ≤ (2 : ℝ) ^ 128 * (2 ^ 64 / 2 ^ 384) := by gcongr
      _ = _ := by norm_num) (by positivity)
  have b4 : (b.factorE : ℝ) ≤ 1 / 2 ^ 257 := up (by
    show (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ)) * (((1 : ℕ) : ℝ) * q + ((m + 1 * (7 * w) + 1 * n₀ : ℕ) : ℝ) - 1) / 2 /
      ((2 ^ 512 : ℕ) : ℝ) ≤ _
    rw [one, div_le_iff₀ (by positivity)]; push_cast; linarith) (by positivity)
  have b5 : (b.point : ℝ) ≤ 1 / 2 ^ 200 := up (by
    show (((2 : ℕ) : ℝ) * q + ((m + 2 * (7 * w) + 2 * n₀ : ℕ) : ℝ)) * (16 * (G.N + 1) * v / 2 ^ 1000) ≤ _
    have : ((2 : ℕ) : ℝ) * q + ((m + 2 * (7 * w) + 2 * n₀ : ℕ) : ℝ) ≤ 2 ^ 129 := by
      push_cast; have : (0 : ℝ) ≤ m := by positivity
      linarith
    calc _ ≤ (2 : ℝ) ^ 129 * (16 * (128 + 1) * 2 ^ 64 / 2 ^ 1000) := by gcongr
      _ ≤ _ := by norm_num)
    (by positivity)
  have x1 : b.pairX = 0 := Real.toNNReal_zero
  have x2 : (b.seedX : ℝ) + b.factorX = 0 := by rw [show b.seedX = 0 from Real.toNNReal_zero, show b.factorX = 0 from rfl]; simp
  have inner := inner_le (E := E) (𝒜 := 𝒜) wide hU (by positivity) (by positivity) k1 b5
  obtain ⟨t1, t2, t3, t4, t5⟩ := smalls N7 S64 D64 m0
  unfold Flurry.terms
  rw [x2]
  exact (guarded_le (add_le_add (add_le_add (add_le_add (add_le_add t1 t3) b3) b4) inner) (by positivity) x1).trans
    (counted_sum S0 b1 t2 t4 t5 b2)
theorem quantum_sum {L t c3 c dc a b e f g : ℝ} (S0 : 0 ≤ L) (t0 : 0 ≤ t) (h3 : 0 ≤ c3) (c0 : 0 ≤ c) (d0 : 0 ≤ dc) (ha : a ≤ 15 * c3 / 2 ^ 512)
    (hb : b ≤ 1 / 2 ^ 200) (he : e ≤ 1 / 2 ^ 200) (hf : f ≤ 1 / 2 ^ 180) (hg : g ≤ c * (1 / 2 ^ 256)) {y : ℝ}
    (hy : y ≤ 2020 * (dc / 2 ^ 256)) : 1.008 * (t + c * (1 / 2 ^ 256) + (a + (b + e)) + (1 / 2 ^ 200 + c * (1 / 2 ^ 319) + c * (1 / 2 ^ 320) +
      27 * c3 / 2 ^ 512 + 1.0005 * (2 * (1 / 2 ^ 333) + 1.0005 * (1 / 2 ^ 156 + (1.0001 * L + 1.001 / 2 ^ 150))) + f + g)) + y ≤
      1.01 * t + (1.01 * L + (c3 / 2 ^ 506 + (dc + c) / 2 ^ 245 + 3 / 2 ^ 151)) := by
  linarith
/-- The terms for a quantum adversary, given a bound on those for keys. -/
theorem terms_quantum {E : Event G} {𝒜 : Player G (Forgery G)} {q d h n₀ qS qD v c : ℕ} {keys L t : ℝ} (wide : G.Wide)
    (h3 : G.N ≤ 128) (hq : q + h + (mine G (2 * qS) + 7 * w + n₀) ≤ c) (hd : d ≤ q) (hc : c ≤ 2 ^ 256) (hS : qS ≤ 2 ^ 64)
    (hD : qD ≤ 2 ^ 64) (hU : G.U + v ≤ 2 ^ 64) (S0 : 0 ≤ L) (t0 : 0 ≤ t) (k1 : keys ≤ 1.0001 * L + 1.001 / 2 ^ 150) :
    Setup.hashing ((Rules.quantum q d h).under id n₀) (mine G (2 * qS)) (t + Flurry.terms (1 / 2 ^ 77) E 𝒜 (2 * qS) qD v
      (.of (((Rules.quantum q d h).under id n₀).under id (7 * w)) (mine G (2 * qS)) G.N qD v) keys) ≤
      1.01 * t + (1.01 * L + (c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 245 + 3 / 2 ^ 151)) := by
  have v64 : (v : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : v ≤ 2 ^ 64)
  set m := mine G (2 * qS)
  have hN : q + h + (m + 1 * (7 * w) + 1 * n₀) ≤ c := by omega
  have N7 : (G.N : ℝ) ≤ 128 := by exact_mod_cast h3
  have S64 : (qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hS
  have D64 : (qD : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hD
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have up {x y : ℝ} (h : x ≤ y) (h0 : 0 ≤ y) : (x.toNNReal : ℝ) ≤ y := by rw [Real.coe_toNNReal']; exact max_le h h0
  have up2 {x y : ℝ} (h0 : 0 ≤ x) (h : x ^ 2 ≤ y) : (x.toNNReal : ℝ) ^ 2 ≤ y := by rwa [Real.coe_toNNReal _ h0]
  have pos (μ : ℝ) (o) : 0 ≤ (Rules.quantum q d h).hideX 1 o μ := by simp only [Rules.quantum, Gains.quantum]; positivity
  have D320 : (qD : ℝ) / 2 ^ 384 ≤ 1 / 2 ^ 320 := by rw [div_le_iff₀ (by positivity)]; linarith
  set b := Losses.of (((Rules.quantum q d h).under id n₀).under id (7 * w)) m G.N qD v with hb
  have b1 : (b.collide : ℝ) ≤ 15 * c ^ 3 / 2 ^ 512 := up (Nilas.Rows.collide_le hN hd) (by positivity)
  have b2 : (b.pairE : ℝ) ≤ c * (1 / 2 ^ 256) := up (Nilas.Rows.hideE_le (d := d) hN (by positivity)) (by positivity)
  have b3 : (b.seedE : ℝ) ≤ c * (1 / 2 ^ 320) :=
    up ((Nilas.Rows.hideE_le (d := d) hN (by positivity)).trans (mul_le_mul_of_nonneg_left D320 c0)) (mul_nonneg c0 (by norm_num))
  have b4 : (b.factorE : ℝ) ≤ 27 * c ^ 3 / 2 ^ 512 := up (Nilas.Rows.factor_le (d := d) hN) (by positivity)
  have b5 : (b.point : ℝ) ≤ 2 * (1 / 2 ^ 333) := up (by
    refine ShortLived.Rows.set_le (q := q) (d := d) (h := h) (k := 2) (n := m + 2 * (7 * w) + 2 * n₀) (s := 2 ^ 257) ?_
      (by positivity) (by positivity) ?_ (by norm_num)
    · exact_mod_cast (by omega : 2 * q + (m + 2 * (7 * w) + 2 * n₀ + 2 * h) ≤ 2 ^ 257)
    · calc _ ≤ (2 : ℝ) ^ 257 * (16 * (128 + 1) * 2 ^ 64 / 2 ^ 1000) := by gcongr
        _ ≤ _ := by norm_num) (by positivity)
  have x1 : (b.pairX : ℝ) ^ 2 ≤ 4 * (d * c * (1 / 2 ^ 256)) := up2 (pos _ 0) (Nilas.Rows.hideX_sq (d := d) hN (by positivity))
  have x2 : (b.seedX : ℝ) ^ 2 ≤ 4 * (d * c * (1 / 2 ^ 320)) :=
    up2 (pos _ 0) ((Nilas.Rows.hideX_sq (d := d) hN (by positivity)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left D320 (mul_nonneg (Nat.cast_nonneg _) c0)) (by norm_num)))
  have inner := inner_le (E := E) (𝒜 := 𝒜) wide hU (by positivity) (by positivity) k1 b5
  obtain ⟨t1, t2, -, t4, t5⟩ := smalls (m := 0) N7 S64 D64 (by norm_num)
  have t3 : (m : ℝ) * (2 * qS : ℕ) / 2 ^ 384 ≤ c * (1 / 2 ^ 319) := by
    have : (m : ℝ) ≤ c := by exact_mod_cast (by omega : m ≤ c)
    push_cast
    calc _ ≤ (c : ℝ) * (2 * 2 ^ 64) / 2 ^ 384 := by gcongr
      _ = _ := by ring
  unfold Flurry.terms
  have hN' : q + h + (m + 1 * n₀) ≤ c := by omega
  exact (hashing_root (add_le_add (add_le_add (add_le_add (add_le_add t1 t3) b3) b4) inner)
    (by have := pow_nonneg c0 3; linarith) (by positivity) t0 (Nilas.Rows.hideE_le (d := d) hN' (by positivity)) (mul_nonneg c0 (by norm_num))
    (pos _ 0)).trans ((quantum_sum S0 t0 (by positivity) c0 (by positivity) b1 t2 t4 t5 b2
      (beside_three x2 x1 (Nilas.Rows.hideX_sq (d := d) hN' (by positivity)))).trans_eq (by ring))

/-! ## The bound in numbers -/
/-- The classical bound with any upper bounds on the advantages against MLWE-G. -/
theorem counted_of (H : Adversaries) (N T U : ℕ) (C : Finset (Fin N)) (h1 : #C < T) (h2 : T ≤ N) (h3 : N ≤ 128) :
    let G := Rows.setting true N T U C
    ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
    S.Apart → Bounded I K qI → ∀ (w q qS qD v : ℕ) (𝒜 : Adversary G I K w), Moves 𝒜 qS qD v →
    (∀ i, Law.Calls Move.isHash (𝒜 i) q) → q + mine G (2 * qS) + 7 * w + 2 * (qI + 1) * N ^ 2 * (qS + 2) ≤ 2 ^ 128 →
    qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → U + v ≤ 2 ^ 64 → U ≤ 2 ^ 40 → let ℬ := toIdeal S 𝒜
    ∀ x : ℕ → ℝ, (∀ τ, |mlweG 25.2 5.6 (toKey 25.28 6 25.2 5.6 Past (wrap ℬ) τ)| ≤ x τ) →
    chance S 𝒜 ≤ ∑ p ∈ Cᶜ, I.euf World.rom.env (toEuf S 𝒜 p) + ∑ x ∈ pairs G, (K.cca World.rom.env (toKem S 𝒜 x) + failure K) +
      (if 1 < w then World.rom.msis65 (toMsis ℬ) else 0) +
      (1.002 * (∑ τ ∈ range U, x τ + World.rom.stmsis65 (toSis ℬ)) + (1 / 2 ^ 127 + 1 / 2 ^ 149)) := by
  intro G I _ K S qI ap bd w q qS qD v 𝒜 mv c hq hS hD hU hU' ℬ x hx
  obtain ⟨fit, -, wide⟩ := Rows.rowsFit.1 true N T U C h1 h2 (by simp only [Common.q]; omega)
  refine ((H G _ atRows fit (rowsFit.1 N T U C h3) I K S qI ap bd w qS qD v q).1 𝒜 mv c).trans ?_
  have L0 : 0 ≤ ∑ τ ∈ range U, x τ + World.rom.stmsis65 (toSis ℬ) :=
    add_nonneg (sum_nonneg fun τ _ => (abs_nonneg _).trans (hx τ)) ENNReal.toReal_nonneg
  have t0 := twin_nonneg ℬ
  simp only [bound, terms, add_assoc (_ + ∑ x ∈ pairs G, _)]
  exact add_le_add le_rfl ((hashing_counted (add_le_add le_rfl (terms_counted wide h3 hq hS hD hU L0 (keys_le ℬ hU' hx)))
    (by positivity) (by show q + _ + 2 * (qI + 1) * N ^ 2 * (qS + 2) ≤ _; omega)).trans_eq (by ring))
/-- The same for quantum adversaries. -/
theorem quantum_of (H : Adversaries) (N T U : ℕ) (C : Finset (Fin N)) (h1 : #C < T) (h2 : T ≤ N) (h3 : N ≤ 128) :
    let G := Rows.setting true N T U C
    ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
    S.Apart → Bounded I K qI → ∀ (w q d h qS qD v c : ℕ) (𝒜 : Quantum.Attacker _ (Move G I K) Move.Reply (Output G I w)),
    𝒜.Caps Move.isHash 1 q d h → Moves 𝒜.shadow qS qD v → q + h + (mine G (2 * qS) + 7 * w + 2 * (qI + 1) * N ^ 2 * (qS + 2)) ≤ c →
    d ≤ q → c ≤ 2 ^ 256 → qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → U + v ≤ 2 ^ 64 → U ≤ 2 ^ 40 → let ℬ := toIdeal S 𝒜.shadow
    ∀ x : ℕ → ℝ, (∀ τ, |mlweG 25.2 5.6 (toKey 25.28 6 25.2 5.6 Past (wrap ℬ) τ)| ≤ x τ) →
    chance S 𝒜.shadow ≤ ∑ p ∈ Cᶜ, I.euf World.rom.env (toEuf S 𝒜.shadow p) +
      ∑ x ∈ pairs G, (K.cca World.rom.env (toKem S 𝒜.shadow x) + failure K) +
      1.01 * (if 1 < w then World.rom.msis65 (toMsis ℬ) else 0) + (1.01 * (∑ τ ∈ range U, x τ + World.rom.stmsis65 (toSis ℬ)) +
      (c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 245 + 3 / 2 ^ 151)) := by
  intro G I _ K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU hU' ℬ x hx
  obtain ⟨fit, -, wide⟩ := Rows.rowsFit.1 true N T U C h1 h2 (by simp only [Common.q]; omega)
  refine ((H G _ atRows fit (rowsFit.1 N T U C h3) I K S qI ap bd w qS qD v q).2 𝒜 d h caps mv).trans ?_
  simp only [bound, terms, add_assoc (_ + ∑ x ∈ pairs G, _)]
  exact add_le_add le_rfl (terms_quantum wide h3 hq hd hc hS hD hU (add_nonneg (sum_nonneg fun τ _ => (abs_nonneg _).trans (hx τ))
    ENNReal.toReal_nonneg) (twin_nonneg ℬ) (keys_le ℬ hU' hx))
theorem figures_of (H : Adversaries) : Figures := by
  intro N T U C h1 h2 h3 G I _ K S qI ap bd w q qS qD v 𝒜 mv c hq hS hD hU hU' ℬ
  refine (counted_of H N T U C h1 h2 h3 I K S qI ap bd w q qS qD v 𝒜 mv c hq hS hD hU hU' _ fun _ => le_rfl).trans ?_
  rw [← add_assoc]
  exact add_le_add le_rfl (by norm_num)
theorem quantumFigures_of (H : Adversaries) : QuantumFigures := by
  intro N T U C h1 h2 h3 G I _ K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU hU' ℬ
  refine (quantum_of H N T U C h1 h2 h3 I K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU hU' _ fun _ => le_rfl).trans ?_
  rw [← add_assoc, ← add_assoc, ← add_assoc]
  exact add_le_add le_rfl (by norm_num)
end Flurry.OneTarget
