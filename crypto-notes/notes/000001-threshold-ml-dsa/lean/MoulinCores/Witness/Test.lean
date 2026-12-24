import MoulinCores.Proof.Verdict
import MoulinCores.Proof.Coin.Tail
import MoulinCores.Proof.Tests.Consts

/-! # Controls on the verdict

Lemma 3 says that a pass has the chance `p̄ exp θ` for a public number `p̄`. Each control changes one part of the test, and shows that the
chance then leaves this form. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.Negacyclic Finset Real Tests

/-- The chance `b` is `p exp θ` within `1 ± ε_t`. -/
def Follows (p θ b : ℝ) : Prop := p * exp θ * (1 - testError) ≤ b ∧ b ≤ p * exp θ * (1 + testError)
/-- The chance of a pass at `D` under the scale `k`, over a coin `E`. -/
def chance (k : ℕ) (E : PMF ℕ) (known : Pieces Fp) (hidden D : Fp) : ℝ := (E.toOuterMeasure {e | (Kit.mk known hidden e).Passes k D}).toReal
/-- The nonce `x` with the public values `r` and the hidden piece that makes the reply true. -/
def nonceOf (r : Cover) (x s₁ : Vec 5 ℤ) : Nonce := ⟨r, x, (fun i => (cross x s₁ i : Short)) - ∑ U, r.known U - r.reply⟩
/-- The hidden piece of a kit under which the number `T` opens as `D`. -/
def pieceOf (known : Pieces Fp) (T D : Fp) : Fp := D - T - ∑ U, known U

theorem testError_mem : 0 < testError ∧ testError ≤ 1 / 2 ^ 41 := ⟨bits_pos _, bits_le 41 (by norm_num)⟩
theorem farEnd_ge {k : ℕ} (h : Scale k) : 0.1 ≤ farEnd k := by
  have b : bits 16 ≤ 1 / 2 ^ 16 := bits_le 16 (by norm_num)
  unfold farEnd
  rcases h with rfl | rfl | rfl <;> norm_num [level, circle, stepSize] at b ⊢ <;> linarith
theorem step_mem {k : ℕ} (h : Scale k) : 20460 ≤ stepSize k ∧ stepSize k ≤ 30691 := by
  rcases h with rfl | rfl | rfl <;> norm_num [stepSize]
theorem passRate_pos (k : ℕ) (r : Cover) (known : Pieces Fp) (c : Chal) (D : Fp) : 0 < passRate k r known c D := exp_pos _

/-- Lemma 3, read from the public values `r`, `known` and `D`. -/
theorem follows {k : ℕ} (hk : Scale k) {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c) (hν : ShortShift (scale c s₁))
    (r : Cover) (x : Vec 5 ℤ) (known : Pieces Fp) (D : Fp) :
    let θ := logRatio k (scale c s₁) x; let p := passRate k r known c D
    let b := chance k (coin k) known (pieceOf known (statistic k s₁ (nonceOf r x s₁) c) D) D
    (-bits 17 ≤ circle k * slack k r known c D ∧ circle k * slack k r known c D ≤ circle k / 64 + bits 17) ∧
      (-farEnd k ≤ θ → b ≤ p * exp θ * (1 + testError) ∧ (θ ≤ level k - bits 16 → Follows p θ b)) := by
  have := verdict coinTail k s₁ c (nonceOf r x s₁) known (pieceOf known (statistic k s₁ (nonceOf r x s₁) c) D) hk hc hν
    (by simp only [nonceOf]; abel)
  have e : statistic k s₁ (nonceOf r x s₁) c + (Kit.mk known (pieceOf known (statistic k s₁ (nonceOf r x s₁) c) D) 0).mask = D := by
    simp only [Kit.mask, pieceOf]; ring
  simp only [e] at this
  exact ⟨this.1, fun f => ⟨(this.2 f).1, fun t => ⟨(this.2 f).2.1 t, (this.2 f).1⟩⟩⟩

/-- Two chances cannot both follow one public number if their ratio misses the ratio of the tilts. -/
theorem not_both {p p' θ₁ θ₂ τ₁ τ₂ b₁ b₂ : ℝ} (hp : 0 < p) (h₁ : Follows p τ₁ b₁) (h₂ : Follows p τ₂ b₂) (g₁ : Follows p' θ₁ b₁)
    (g₂ : Follows p' θ₂ b₂) : θ₁ - θ₂ + (τ₂ - τ₁) ≤ 1 / 2 ^ 38 := by
  obtain ⟨e0, e1⟩ := testError_mem
  by_contra n
  have a1 : 0 < 1 - testError := by linarith
  have b1 : 0 < b₁ := lt_of_lt_of_le (by positivity) h₁.1
  have b2 : 0 < b₂ := lt_of_lt_of_le (by positivity) h₂.1
  have p0 : 0 < p' := by
    by_contra m
    have : p' * exp θ₁ * (1 + testError) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 m) (exp_pos _).le) (by linarith)
    linarith [g₁.2]
  have k1 := mul_le_mul (g₁.1.trans h₁.2) (h₂.1.trans g₂.2) (by positivity) (by positivity)
  have k2 : exp (θ₁ + τ₂) * (1 - testError) ^ 2 ≤ exp (τ₁ + θ₂) * (1 + testError) ^ 2 := by
    rw [exp_add, exp_add]
    refine le_of_mul_le_mul_left (a := p * p') ?_ (by positivity)
    linarith
  have k3 : exp (θ₁ + τ₂) = exp (τ₁ + θ₂) * exp (θ₁ - θ₂ + (τ₂ - τ₁)) := by rw [← exp_add]; congr 1; ring
  have k4 := add_one_le_exp (θ₁ - θ₂ + (τ₂ - τ₁))
  rw [k3, mul_assoc] at k2
  have k5 := le_of_mul_le_mul_left k2 (exp_pos _)
  have k6 : (1 + 1 / 2 ^ 38) * (1 - testError) ^ 2 ≤ (1 + testError) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) k5
  nlinarith

theorem scale_zero (c : Chal) : scale c (0 : Vec 5 ℤ) = 0 := by funext i; simp [scale, ringMul]
theorem cross_zero_left (s : Vec 5 ℤ) : cross 0 s = 0 := by funext k; simp [cross_apply, mul, elt]
theorem short_zero : ShortShift 0 := ⟨by simp, size_le_iff_abs.2 (by simp)⟩
theorem logRatio_zero (k : ℕ) (x : Vec 5 ℤ) : logRatio k 0 x = 0 := by simp [logRatio]
/-- At the nonce zero, the log-ratio of a shift that is not zero lies below `-2^-35`. -/
theorem logRatio_at_zero {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (h : ν ≠ 0) : logRatio k ν 0 ≤ -(1 / 2 ^ 35) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h1 : 1 ≤ ∑ i, ν i ^ 2 := le_trans (by have : ν i ≠ 0 := hi; nlinarith [sq_pos_of_ne_zero this])
    (single_le_sum (f := fun i => ν i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have h1 : (1 : ℝ) ≤ (∑ i, ν i ^ 2 : ℤ) := by exact_mod_cast h1
  obtain ⟨s0, s1⟩ := step_mem hk
  simp only [logRatio, Pi.zero_apply, zero_mul, sum_const_zero, Int.cast_zero, mul_zero, zero_add]
  generalize ((∑ i, ν i ^ 2 : ℤ) : ℝ) = y at h1 ⊢
  clear hi h
  generalize stepSize k = t at s0 s1 ⊢
  have : t ^ 2 ≤ 30691 ^ 2 := by gcongr
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ## No term in `Γ` -/
/-- The number `⟨c, û⟩`, with no term in `Γ`. -/
def bareStatistic (n : Nonce) (c : Chal) : Fp := ∑ i, c i * n.product i
/-- **Control.** Let the masked number lack its term in `Γ`. For each scale, fit challenge `c` and key with `c s₁ ≠ 0`, and for all public values,
no number `p` gives the chance of a pass at the nonce zero as `p exp θ` both under this key and under the zero key. -/
theorem no_gamma {k : ℕ} (hk : Scale k) {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c) (hν : scale c s₁ ≠ 0) (r : Cover)
    (known : Pieces Fp) (D : Fp) : ¬ ∃ p, ∀ s ∈ [s₁, 0], Follows p (logRatio k (scale c s) 0)
      (chance k (coin k) known (pieceOf known (bareStatistic (nonceOf r 0 s) c) D) D) := by
  rintro ⟨p, hp⟩
  have g₁ := hp s₁ (by simp); have g₂ := hp 0 (by simp)
  have e : nonceOf r 0 s₁ = nonceOf r 0 0 := by simp only [nonceOf, cross_zero_left]
  have e' : bareStatistic (nonceOf r 0 0) c = statistic k 0 (nonceOf r 0 0) c := by simp [bareStatistic, statistic, cross_zero_left]
  rw [e, e'] at g₁; rw [e'] at g₂
  have f := (follows hk hc (scale_zero c ▸ short_zero) r 0 known D).2
  simp only [scale_zero, logRatio_zero] at f g₂
  have l := level_mem hk; have b : bits 16 ≤ 1 / 2 ^ 16 := bits_le 16 (by norm_num)
  have f := (f (by linarith [farEnd_ge hk])).2 (by linarith)
  have := not_both (passRate_pos ..) f f g₂ g₁
  have := logRatio_at_zero hk hν
  linarith

/-! ## No coin -/
/-- **Control.** With any fixed value in place of the coin, the chance of a pass is 0 or 1, and misses `p̄ exp θ` wherever Lemma 3 gives both
of its bounds. -/
theorem no_coin {k : ℕ} (hk : Scale k) {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c) (hν : ShortShift (scale c s₁)) (r : Cover)
    (x : Vec 5 ℤ) (known : Pieces Fp) (hidden D : Fp) (E : ℕ) (top : logRatio k (scale c s₁) x ≤ level k - bits 16) :
    ¬ Follows (passRate k r known c D) (logRatio k (scale c s₁) x) (chance k (pure E) known hidden D) := by
  rintro ⟨lo, hi⟩
  obtain ⟨e0, e1⟩ := testError_mem
  have w := (follows hk hc hν r x known D).1.1
  have p0 := passRate_pos k r known c D
  have : chance k (pure E) known hidden D = 0 ∨ chance k (pure E) known hidden D = 1 := by
    unfold chance
    erw [PMF.toOuterMeasure_pure_apply]
    split_ifs <;> simp
  rcases this with e | e
  · have : 0 < passRate k r known c D * exp (logRatio k (scale c s₁) x) * (1 - testError) := by
      have : 0 < 1 - testError := by linarith
      positivity
    linarith
  · have b16 : bits 16 = 1 / 2 ^ 16 := by exact_mod_cast bits_nat 16
    have b17 : bits 17 = 1 / 2 ^ 17 := by exact_mod_cast bits_nat 17
    have : passRate k r known c D * exp (logRatio k (scale c s₁) x) ≤ exp (-(1 / 2 ^ 17)) := by
      rw [passRate, ← exp_add]; exact exp_le_exp.2 (by linarith)
    have m : exp (-(1 / 2 ^ 17)) * (1 + 1 / 2 ^ 17) ≤ (1 : ℝ) := by
      have := add_one_le_exp (1 / 2 ^ 17 : ℝ)
      calc _ ≤ exp (-(1 / 2 ^ 17)) * exp (1 / 2 ^ 17) := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = 1 := by rw [← exp_add]; simp
    have := exp_pos (-(1 / 2 ^ 17) : ℝ)
    nlinarith

/-! ## Other cells and other coins -/
/-- Inside the range of the test, the window of 33 cells asks the coin to pass a threshold. -/
theorem window_eq {k : ℕ} (hk : Scale k) {y : ℤ} (lo : -(63 * 2 ^ 29) < y) (hi : y < 31 * 2 ^ 35) :
    ((coin k).toOuterMeasure {E | ((E : ℤ) - y) % 2 ^ 41 < 33 * 2 ^ 35}).toReal = ((coin k).toOuterMeasure {E | y ≤ E}).toReal := by
  have sup := (coinTail k hk).1
  refine le_antisymm (Threshold.chance_mono _ fun E hE hs => ?_) (Threshold.chance_mono _ fun E hE hs => ?_) <;>
  · have := sup E hE
    simp only [Set.mem_setOf_eq] at hs ⊢
    omega
/-- A verdict at `D'`, whose first cell lies `m` cells before that of `D`, is the verdict at `D` on a coin that is larger by `m` cells. -/
theorem passes_moved (known : Pieces Fp) (hidden : Fp) (k E m : ℕ) {D D' : Fp} (h : (firstCell k D' + m - firstCell k D) % 64 = 0) :
    (Kit.mk known hidden E).Passes k D' ↔ (Kit.mk known hidden (E + m * 2 ^ 35)).Passes k D := by
  simp only [Kit.Passes, Kit.cell]
  generalize ∑ U, down (known U) + down hidden = r
  generalize firstCell k D = j at h ⊢
  generalize firstCell k D' = j' at h ⊢
  push_cast
  omega
/-- The threshold of the coin for a verdict at `D'`. -/
theorem moved_threshold {k : ℕ} (hk : Scale k) {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c) (hν : ShortShift (scale c s₁)) (r : Cover)
    (x : Vec 5 ℤ) (known : Pieces Fp) (m : ℕ) {D D' : Fp} (h : (firstCell k D' + m - firstCell k D) % 64 = 0) : ∃ (y : ℤ) (δ : ℝ),
    |δ| ≤ 2.95e-13 ∧ (y : ℝ) / 2 ^ 41 = slack k r known c D + (level k - logRatio k (scale c s₁) x) / circle k - m / 64 + δ ∧
    ∀ E : PMF ℕ, chance k E known (pieceOf known (statistic k s₁ (nonceOf r x s₁) c) D) D' =
      (E.toOuterMeasure {e | ((e : ℤ) - y) % 2 ^ 41 < 33 * 2 ^ 35}).toReal := by
  obtain ⟨y, δ, hy, hδ, e⟩ := Threshold.threshold hk s₁ hc (nonceOf r x s₁) known (pieceOf known (statistic k s₁ (nonceOf r x s₁) c) D)
    hν.1 (by simp only [nonceOf]; abel) D (by simp only [Kit.mask, pieceOf]; ring)
  refine ⟨y - m * 2 ^ 35, δ, hδ, ?_, fun E => ?_⟩
  · simp only [nonceOf] at e
    push_cast
    linear_combination e
  · simp only [chance, passes_moved known _ k _ m h, hy]
    congr 2
    ext e
    simp only [Set.mem_setOf_eq]
    push_cast
    rw [show (e : ℤ) + m * 34359738368 - y = e - (y - m * 34359738368) by ring]

/-- Under the coin of the scale `k'`, the chance of a pass follows `θ L'/L` in place of `θ`. -/
theorem other_coin {k k' : ℕ} (hk : Scale k) (hk' : Scale k') {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c) (hν : ShortShift (scale c s₁))
    (r : Cover) (x : Vec 5 ℤ) (known : Pieces Fp) (D : Fp) (far : -farEnd k ≤ logRatio k (scale c s₁) x)
    (top : logRatio k (scale c s₁) x ≤ level k - bits 16) :
    Follows (exp (-(circle k' * (slack k r known c D + level k / circle k)))) (logRatio k (scale c s₁) x * (circle k' / circle k))
      (chance k (coin k') known (pieceOf known (statistic k s₁ (nonceOf r x s₁) c) D) D) := by
  obtain ⟨y, δ, hδ, e, hb⟩ := moved_threshold hk hc hν r x known 0 (D := D) (D' := D) (by simp)
  obtain ⟨s0, s1⟩ := Threshold.slack_mem (k := k) r known hc D
  have L0 := Threshold.circle_pos hk; have L1 := Threshold.circle_le hk
  have M0 := Threshold.circle_pos hk'; have M1 := Threshold.circle_le hk'
  have L2 : 0.47 ≤ circle k := by rcases hk with rfl | rfl | rfl <;> norm_num [circle, stepSize]
  have b16 : bits 16 = 1 / 2 ^ 16 := by exact_mod_cast bits_nat 16
  rw [hb]
  generalize slack k r known c D = σ at e s0 s1 ⊢
  generalize logRatio k (scale c s₁) x = θ at e far top ⊢
  have hd := abs_le.1 hδ
  have t0 : 1 / 2 ^ 16 ≤ (level k - θ) / circle k := by rw [le_div_iff₀ L0]; rw [b16] at top; nlinarith
  have t1 : (level k - θ) / circle k ≤ 30 / 64 - 1 / 2 ^ 16 := by rw [div_le_iff₀ L0]; rw [farEnd, b16] at far; nlinarith
  have y0 : 0 ≤ y := by
    have : (0 : ℝ) ≤ y / 2 ^ 41 := by rw [e]; push_cast; linarith
    have : (0 : ℝ) ≤ y := by linarith
    exact_mod_cast this
  have y1 : y < 31 * 2 ^ 35 := by
    have : (y : ℝ) / 2 ^ 41 < 31 / 64 := by rw [e]; push_cast; linarith
    have : (y : ℝ) < 31 * 2 ^ 35 := by linarith
    exact_mod_cast this
  rw [window_eq hk' (by omega) y1]
  obtain ⟨u, l, -⟩ := Threshold.tail_at coinTail hk' (y := y) (by omega)
  have et : exp (-(y / 2 ^ 41 * circle k')) =
      exp (-(circle k' * (σ + level k / circle k))) * exp (θ * (circle k' / circle k)) * exp (-(circle k' * δ)) := by
    rw [← exp_add, ← exp_add, e]; congr 1; field_simp; ring
  rw [et] at u l
  obtain ⟨x1, x2⟩ := Threshold.exp_small (x := -(circle k' * δ)) (by rw [abs_neg, abs_mul, abs_of_pos M0]; nlinarith [abs_nonneg δ])
  have e0 := Threshold.le_testError
  have pp : 0 < exp (-(circle k' * (σ + level k / circle k))) * exp (θ * (circle k' / circle k)) := by positivity
  refine ⟨le_trans ?_ (l y0), u.trans ?_⟩ <;> rw [mul_assoc _ (exp (-(circle k' * δ)))] <;>
    exact mul_le_mul_of_nonneg_left (by linarith) pp.le

/-- **Control.** Let a key of the scale `k` take a kit whose coin was made for another scale. For two nonces whose log-ratios lie in the range of
Lemma 3 and differ by `2^-30` or more, no number `p` gives both chances of a pass as `p exp θ`. -/
theorem other_scale {k k' : ℕ} (hk : Scale k) (hk' : Scale k') (ne : k ≠ k') {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c)
    (hν : ShortShift (scale c s₁)) (r : Cover) (x x' : Vec 5 ℤ) (known : Pieces Fp) (D : Fp)
    (far : -farEnd k ≤ logRatio k (scale c s₁) x') (gap : logRatio k (scale c s₁) x' + 1 / 2 ^ 30 ≤ logRatio k (scale c s₁) x)
    (top : logRatio k (scale c s₁) x ≤ level k - bits 16) : ¬ ∃ p, ∀ y ∈ [x, x'], Follows p (logRatio k (scale c s₁) y)
      (chance k (coin k') known (pieceOf known (statistic k s₁ (nonceOf r y s₁) c) D) D) := by
  rintro ⟨p, hp⟩
  have g := hp x (by simp); have g' := hp x' (by simp)
  have f := other_coin hk hk' hc hν r x known D (by linarith) top
  have f' := other_coin hk hk' hc hν r x' known D far (by linarith)
  have a := not_both (exp_pos _) f f' g g'
  have a' := not_both (exp_pos _) f' f g' g
  have : circle k' / circle k ≤ 5 / 6 ∨ 6 / 5 ≤ circle k' / circle k := by
    rcases hk with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;> first | exact absurd rfl ne | norm_num [circle, stepSize]
  generalize circle k' / circle k = ρ at a a' this
  rcases this with h | h <;> nlinarith

end MoulinCores.Witness
