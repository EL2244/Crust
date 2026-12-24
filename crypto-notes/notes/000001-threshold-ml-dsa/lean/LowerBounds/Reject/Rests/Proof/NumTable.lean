import LowerBounds.Reject.Rests.Proof.NumCell
/-! # The cells that cover all hard pairs and all lengths of the rests -/
namespace LowerBounds.Reject.Rests.Num
open Real

/-- A level of the largest share: the shape `k`, a lower bound on `b₀²` above the level before, two points under the line of hard
pairs, and cells. -/
structure Level where
  k : ℕ
  base : ℚ
  a : ℚ
  b : ℚ
  a' : ℚ
  b' : ℚ
  cells : List Cell

/-- The cells pass the check at the shape `k` and cover the lengths from `lo` to `top`. -/
def Covers (k : ℕ) (base top : ℚ) : ℚ → List Cell → Prop
  | _, [] => False
  | lo, c :: cs => c.Ok 60 ∧ c.k = k ∧ c.base ≤ base ∧ c.lo ≤ lo ∧ (top ≤ c.top ∨ Covers k base top c.top cs)

instance decCovers (k : ℕ) (base top : ℚ) : ∀ lo cs, Decidable (Covers k base top lo cs)
  | _, [] => isFalse id
  | _, c :: cs => by have := decCovers k base top c.top cs; unfold Covers; infer_instance

/-- The point `(a, b)` lies under the line of hard pairs. -/
def Under (a b : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ a ^ 11 * b ^ 17 ≤ (256 * 49 * 6.3 ^ 2 / 124000 ^ 2) ^ 11 * (256 * 49 * 1.41 ^ 2 / 24500 ^ 2) ^ 17

/-- Above the share `ω`, on either block, the level's bound on `b₀²` holds. -/
def Level.Above (L : Level) (ω : ℚ) : Prop :=
  0 ≤ ω ∧ 0 < L.base ∧ Under L.a L.b ∧ Under L.a' L.b' ∧ 0 ≤ 168 / L.base - 17 / L.b ∧
    0 ≤ (140 / L.base - 11 / L.a) * (1 - 6 * ω) + (168 / L.base - 17 / L.b) * (5 * ω) ∧ 0 ≤ 140 / L.base - 11 / L.a' ∧
    0 ≤ (168 / L.base - 17 / L.b') * (1 - 5 * ω) + (140 / L.base - 11 / L.a') * (6 * ω)

/-- The levels cover all largest shares from `ω` to 1/5. -/
def Steps (lo top : ℚ) : ℚ → List Level → Prop
  | _, [] => False
  | ω, L :: Ls => L.Above ω ∧ Covers L.k L.base top lo L.cells ∧ (1 / 5 ≤ 128 / (49 * L.k : ℚ) ∨ Steps lo top (128 / (49 * L.k)) Ls)

instance decSteps (lo top : ℚ) : ∀ ω Ls, Decidable (Steps lo top ω Ls)
  | _, [] => isFalse id
  | _, L :: Ls => by have := decSteps lo top (128 / (49 * L.k)) Ls; unfold Steps Level.Above Under; infer_instance

/-- The levels for `F` from 2.21 to 2.3. -/
def first : List Level :=
  [⟨25, 0.020277 ^ 2, 3.230676 / 10 ^ 5, 4.160719 / 10 ^ 5, 3.230676 / 10 ^ 5, 4.160719 / 10 ^ 5,
    [⟨8.1, 4.5, 1.5042, 2.21, 2.3, 0.020277 ^ 2, 4.00, 25, 10⟩]⟩,
  ⟨24, 0.0202858 ^ 2, 3.070471 / 10 ^ 5, 4.300004 / 10 ^ 5, 4.444016 / 10 ^ 5, 3.385090 / 10 ^ 5,
    [⟨8.1, 4.5, 1.5042, 2.21, 2.3, 0.0202858 ^ 2, 4.00, 24, 10⟩]⟩,
  ⟨23, 0.0203237 ^ 2, 2.866154 / 10 ^ 5, 4.495929 / 10 ^ 5, 4.686424 / 10 ^ 5, 3.270734 / 10 ^ 5,
    [⟨8.1, 4.5, 1.5042, 2.21, 2.3, 0.0203237 ^ 2, 4.01, 23, 10⟩]⟩,
  ⟨21, 0.020402 ^ 2, 2.651937 / 10 ^ 5, 4.727688 / 10 ^ 5, 4.967301 / 10 ^ 5, 3.149838 / 10 ^ 5,
    [⟨8.1, 4.75, 1.5583, 2.21, 2.3, 0.020402 ^ 2, 4.02, 21, 10⟩]⟩,
  ⟨16, 0.020754 ^ 2, 2.185254 / 10 ^ 5, 5.358478 / 10 ^ 5, 5.693314 / 10 ^ 5, 2.883723 / 10 ^ 5,
    [⟨8.05, 5.75, 1.7493, 2.21, 2.3, 0.020754 ^ 2, 4.07, 16, 10⟩]⟩,
  ⟨13, 0.02524 ^ 2, 0.401170 / 10 ^ 5, 16.046814 / 10 ^ 5, 10.408788 / 10 ^ 5, 1.951647 / 10 ^ 5,
    [⟨8.05, 6.75, 1.9097, 2.21, 2.3, 0.02524 ^ 2, 4.95, 13, 10⟩]⟩]

/-- The levels for `F` from 2.3 to 2.4. -/
def second : List Level :=
  [⟨17, 0.020277 ^ 2, 3.230676 / 10 ^ 5, 4.160719 / 10 ^ 5, 3.230676 / 10 ^ 5, 4.160719 / 10 ^ 5,
    [⟨8.05, 5.5, 1.7049, 2.3, 2.4, 0.020277 ^ 2, 4.05, 17, 10⟩]⟩,
  ⟨13, 0.0226 ^ 2, 0.939622 / 10 ^ 5, 9.251667 / 10 ^ 5, 8.713141 / 10 ^ 5, 2.189630 / 10 ^ 5,
    [⟨8.05, 6.5, 1.8720, 2.3, 2.4, 0.0226 ^ 2, 4.52, 13, 10⟩]⟩]

/-- One level for `F` from 2.4 to `2^40`. -/
def third : List Level :=
  [⟨13, 0.020277 ^ 2, 3.230676 / 10 ^ 5, 4.160719 / 10 ^ 5, 3.230676 / 10 ^ 5, 4.160719 / 10 ^ 5,
    [⟨8.0, 6.5, 1.8720, 2.4, 2.6, 0.020277 ^ 2, 4.12, 13, 10⟩, ⟨7.9, 6.5, 1.8720, 2.6, 4, 0.020277 ^ 2, 4.23, 13, 10⟩,
    ⟨7.1, 6.5, 1.8720, 4, 100, 0.020277 ^ 2, 4.74, 13, 10⟩, ⟨2.5, 8.0, 2.0796, 100, 2 ^ 40, 0.020277 ^ 2, 5.50, 13, 10⟩]⟩]

theorem steps_first : Steps 2.21 2.3 0 first := by decide +kernel
theorem steps_second : Steps 2.3 2.4 0 second := by decide +kernel
theorem steps_third : Steps 2.4 (2 ^ 40) 0 third := by decide +kernel

/-- The cell at `F = 1`. -/
def one : Cell := ⟨8, 8.25, 2.1104, 1, 1, 0.020277 ^ 2, 2.66, 25, 10⟩

/-- The cell at `F = 4`. -/
def four : Cell := ⟨8, 4.5, 1.5042, 4, 4, 0.020277 ^ 2, 5.32, 25, 10⟩

theorem one_ok : one.Ok 16 := by decide +kernel
theorem four_ok : four.Ok 230 := by decide +kernel

theorem Covers.pick {k : ℕ} {base top : ℚ} {F : ℝ} (ht : F ≤ top) : ∀ {lo : ℚ} {cs : List Cell}, Covers k base top lo cs →
    lo ≤ F → ∃ c : Cell, c.Ok 60 ∧ c.k = k ∧ c.base ≤ base ∧ c.lo ≤ F ∧ F ≤ c.top
  | _, [], h, _ => h.elim
  | lo, c :: cs, ⟨h1, h2, h3, h4, h5⟩, hF => by
    by_cases h : F ≤ c.top
    · exact ⟨c, h1, h2, h3, le_trans (by exact_mod_cast h4) hF, h⟩
    · exact Covers.pick ht (h5.resolve_left fun h' => h (ht.trans (by exact_mod_cast h'))) (not_le.1 h).le

theorem Under.line {a b : ℚ} (h : Under a b) {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (hh : Gauss.Hard ρ₂ ρ₁) :
    28 ≤ 11 / a * (256 * 49 * ρ₁ ^ 2 / 124000 ^ 2) + 17 / b * (256 * 49 * ρ₂ ^ 2 / 24500 ^ 2) := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast h.1
  have b0 : (0 : ℝ) < b := by exact_mod_cast h.2.1
  have c : (a : ℝ) ^ 11 * b ^ 17 ≤ (256 * 49 * 6.3 ^ 2 / 124000 ^ 2) ^ 11 * (256 * 49 * 1.41 ^ 2 / 24500 ^ 2) ^ 17 := by
    have := (Rat.cast_le (K := ℝ)).2 h.2.2
    push_cast at this; exact this
  have c' := log_le_log (by positivity) c
  have e : ∀ (r s : ℝ), 0 < r → 0 < s → log (256 * 49 * r ^ 2 / s ^ 2) = log (256 * 49 / s ^ 2) + 2 * log r := fun r s hr hs => by
    rw [mul_div_right_comm, log_mul (by positivity) (by positivity), log_pow]; norm_num
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
    e _ _ (by norm_num) (by norm_num), e _ _ (by norm_num) (by norm_num)] at c'
  have t1 := log_le_sub_one_of_pos (show 0 < 256 * 49 * ρ₁ ^ 2 / 124000 ^ 2 / a by positivity)
  have t2 := log_le_sub_one_of_pos (show 0 < 256 * 49 * ρ₂ ^ 2 / 24500 ^ 2 / b by positivity)
  rw [log_div (by positivity) a0.ne', e _ _ h1 (by norm_num)] at t1
  rw [log_div (by positivity) b0.ne', e _ _ h2 (by norm_num)] at t2
  have line := Gauss.hard_line hh
  push_cast at c'
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc 17]
  linarith

theorem cone {α β A B ω p q : ℝ} (hA : 0 < A) (hB : 0 < B) (hω : 0 ≤ ω) (hp : 0 < p) (hβ : 0 ≤ β)
    (h : 0 ≤ α * (1 - q * ω) + β * (p * ω)) (hw : ω * (p * A + q * B) < B) : 0 ≤ α * A + β * B := by
  rcases le_or_gt 0 α with ha | ha
  · positivity
  rcases hω.eq_or_lt with rfl | h0
  · linarith
  refine nonneg_of_mul_nonneg_right (a := p * ω) ?_ (by positivity)
  nlinarith [mul_nonneg h hB.le, mul_pos (neg_pos.2 ha) (sub_pos.2 hw)]

theorem Level.Above.le {L : Level} {ω : ℚ} (h : L.Above ω) {ρ₁ ρ₂ A B : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (hh : Gauss.Hard ρ₂ ρ₁)
    (hA : A = 256 * 49 * ρ₁ ^ 2 / 124000 ^ 2) (hB : B = 256 * 49 * ρ₂ ^ 2 / 24500 ^ 2) (hw : ω * (5 * A + 6 * B) < max A B) :
    L.base ≤ 5 * A + 6 * B := by
  obtain ⟨w0, b0, u, u', c1, c2, c3, c4⟩ := h
  have A0 : 0 < A := by rw [hA]; positivity
  have B0 : 0 < B := by rw [hB]; positivity
  have b0' : (0 : ℝ) < L.base := by exact_mod_cast b0
  have fin : ∀ a b : ℝ, 28 ≤ 11 / a * A + 17 / b * B → 0 ≤ (140 / L.base - 11 / a) * A + (168 / L.base - 17 / b) * B →
      L.base ≤ 5 * A + 6 * B := fun a b e1 e2 => by
    rw [← one_le_div b0']
    have : (5 * A + 6 * B) / L.base = (140 / L.base * A + 168 / L.base * B) / 28 := by ring
    rw [this]; linarith
  rcases lt_max_iff.1 hw with hw | hw
  · refine fin L.a' L.b' (hA ▸ hB ▸ u'.line h1 h2 hh) ?_
    rw [add_comm]
    exact cone (p := 6) (q := 5) (ω := ω) B0 A0 (by exact_mod_cast w0) (by norm_num) (by exact_mod_cast c3) (by exact_mod_cast c4)
      (by linarith)
  · exact fin L.a L.b (hA ▸ hB ▸ u.line h1 h2 hh)
      (cone (p := 5) (q := 6) (ω := ω) A0 B0 (by exact_mod_cast w0) (by norm_num) (by exact_mod_cast c1) (by exact_mod_cast c2) hw)

theorem Steps.pick {lo top : ℚ} {F ρ₁ ρ₂ A B : ℝ} (hlo : lo ≤ F) (ht : F ≤ top) (h1 : 0 < ρ₁) (h2 : 0 < ρ₂)
    (hh : Gauss.Hard ρ₂ ρ₁) (hA : A = 256 * 49 * ρ₁ ^ 2 / 124000 ^ 2) (hB : B = 256 * 49 * ρ₂ ^ 2 / 24500 ^ 2) :
    ∀ {ω : ℚ} {Ls : List Level}, Steps lo top ω Ls → ω * (5 * A + 6 * B) < max A B →
      ∃ c : Cell, c.Ok 60 ∧ max A B ≤ c.w * (5 * A + 6 * B) ∧ c.base ≤ 5 * A + 6 * B ∧ c.lo ≤ F ∧ F ≤ c.top
  | _, [], h, _ => h.elim
  | ω, L :: Ls, ⟨a, cv, nx⟩, hw => by
    by_cases h : max A B ≤ (128 / (49 * L.k) : ℚ) * (5 * A + 6 * B)
    · obtain ⟨c, c1, c2, c3, c4, c5⟩ := cv.pick ht hlo
      exact ⟨c, c1, by rwa [Cell.w, c2], le_trans (by exact_mod_cast c3) (a.le h1 h2 hh hA hB hw), c4, c5⟩
    · refine Steps.pick hlo ht h1 h2 hh hA hB (nx.resolve_left fun h' => h ?_) (not_le.1 h)
      have A0 : 0 < A := by rw [hA]; positivity
      have B0 : 0 < B := by rw [hB]; positivity
      have : (1 / 5 : ℝ) ≤ (128 / (49 * L.k) : ℚ) := le_of_eq_of_le (by norm_num) ((Rat.cast_le (K := ℝ)).2 h')
      exact le_trans (max_le (by linarith) (by linarith)) (mul_le_mul_of_nonneg_right this (by positivity))

/-- Each hard pair and each `F` from 2.21 to `2^40` lie in a cell that passes the check. -/
theorem exists_cell {F ρ₁ ρ₂ A B : ℝ} (hlo : 2.21 ≤ F) (ht : F ≤ 2 ^ 40) (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (hh : Gauss.Hard ρ₂ ρ₁)
    (hA : A = 256 * 49 * ρ₁ ^ 2 / 124000 ^ 2) (hB : B = 256 * 49 * ρ₂ ^ 2 / 24500 ^ 2) :
    ∃ c : Cell, c.Ok 60 ∧ max A B ≤ c.w * (5 * A + 6 * B) ∧ c.base ≤ 5 * A + 6 * B ∧ c.lo ≤ F ∧ F ≤ c.top := by
  have h0 : ((0 : ℚ) : ℝ) * (5 * A + 6 * B) < max A B := by
    rw [Rat.cast_zero, zero_mul]; exact lt_max_of_lt_left (by rw [hA]; positivity)
  rcases le_total F 2.3 with a | a
  · exact steps_first.pick (by norm_num; linarith) (by norm_num; linarith) h1 h2 hh hA hB h0
  rcases le_total F 2.4 with b | b
  · exact steps_second.pick (by norm_num; linarith) (by norm_num; linarith) h1 h2 hh hA hB h0
  · exact steps_third.pick (by norm_num; linarith) (by push_cast; exact ht) h1 h2 hh hA hB h0

end LowerBounds.Reject.Rests.Num
