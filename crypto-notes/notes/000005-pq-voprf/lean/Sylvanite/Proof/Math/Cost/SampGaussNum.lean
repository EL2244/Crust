import Mathlib
import Meta.Num
/-! The check on the constants of the rejection sampler, in fixed point with 320 bits. -/
set_option exponentiation.threshold 500
namespace Sylvanite.Cost

def one : ℕ := 2 ^ 320
def mulLo (a b : ℕ) : ℕ := a * b / one
def mulHi (a b : ℕ) : ℕ := a * b / one + 1

/-- `a · x ^ n` by squaring with the product `mul`, for `n` of `f` bits. -/
def pw (mul : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, _ => a
  | f + 1, x, a, n => pw mul f (mul x x) (if n % 2 = 0 then a else mul a x) (n / 2)

/-- Entry `i` is within `2^-62` above `γ ^ 2 ^ i`, for `γ` between `lo` and `hi`. -/
def chain : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | lo, hi, c :: cs => decide (hi ≤ c * 2 ^ 256) && decide (c * 2 ^ 256 ≤ lo + 2 ^ 258) &&
      decide (c < 2 ^ 64) && chain (mulLo lo lo) (mulHi hi hi) cs

/-- `lo ≤ (2045/2048)^(1/W) ≤ hi`, the table is right, the box holds all but `2 ^ -(level + 38)` on each side
and is at most 31 widths long. -/
def GaussOk (W b : ℕ) (c : List ℕ) (lo hi : ℕ) : Bool :=
  decide (0 < W) && decide (W < 2 ^ 64) && decide (1 ≤ b) && decide (b ≤ 32) &&
  decide (2 * b - 1 ≤ c.length) && decide (c.length ≤ 64) &&
  decide (2048 * pw mulHi (W.log2 + 1) lo one W ≤ 2045 * one) &&
  decide (2045 * one ≤ 2048 * pw mulLo (W.log2 + 1) hi one W) && chain lo hi c &&
  decide (pw mulHi (2 * b - 1) hi one (2 ^ (2 * b - 2)) ≤ 2 ^ num(282 - level)) && decide (4 ^ b ≤ 2143 * 961 * W)

/-- A number read in fixed point. -/
noncomputable def fx (a : ℕ) : ℝ := a / 2 ^ 320

theorem fx_nonneg (a) : 0 ≤ fx a := by unfold fx; positivity
theorem cast_one : ((one : ℕ) : ℝ) = 2 ^ 320 := by unfold one; rw [Nat.cast_pow]; rfl
theorem fx_one : fx one = 1 := by rw [fx, cast_one]; exact div_self (by positivity)
theorem fx_mono {a b : ℕ} (h : a ≤ b) : fx a ≤ fx b := by unfold fx; gcongr

theorem fx_mulLo (a b) : fx (mulLo a b) ≤ fx a * fx b := by
  have h : ((a * b / one : ℕ) : ℝ) ≤ (a * b : ℕ) / (one : ℕ) := Nat.cast_div_le
  rw [cast_one] at h
  unfold fx mulLo
  calc _ ≤ ((a * b : ℕ) / 2 ^ 320 : ℝ) / 2 ^ 320 := by gcongr
    _ = _ := by push_cast; ring

theorem fx_mulHi (a b) : fx a * fx b ≤ fx (mulHi a b) := by
  have h : a * b ≤ (a * b / one + 1) * one := by
    have := Nat.lt_div_mul_add (a := a * b) (b := one) (by unfold one; positivity)
    nlinarith
  have h' : ((a * b : ℕ) : ℝ) ≤ (mulHi a b : ℕ) * 2 ^ 320 := by
    have := (Nat.cast_le (α := ℝ)).2 h
    rwa [Nat.cast_mul (_ + 1), cast_one] at this
  unfold fx
  calc _ = ((a * b : ℕ) / 2 ^ 320 : ℝ) / 2 ^ 320 := by push_cast; ring
    _ ≤ _ := by gcongr; rwa [div_le_iff₀ (by positivity)]

theorem pow_split (x : ℝ) (n : ℕ) : x ^ n = (if n % 2 = 0 then 1 else x) * (x * x) ^ (n / 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, sq]
  split_ifs with h
  · simp [h]
  · simp [show n % 2 = 1 by omega]

theorem pw_lo (f x a n) (h : n < 2 ^ f) : fx (pw mulLo f x a n) ≤ fx a * fx x ^ n := by
  induction f generalizing x a n with
  | zero => simp [pw, show n = 0 by omega]
  | succ f ih =>
    refine (ih _ _ _ (by omega)).trans ?_
    rw [pow_split (fx x) n, ← mul_assoc]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (fx_nonneg _) (fx_mulLo ..) _)
      (pow_nonneg (fx_nonneg _) _) (mul_nonneg (fx_nonneg _) ?_)
    · split_ifs <;> simp [fx_mulLo]
    · split_ifs <;> simp [fx_nonneg]

theorem pw_hi (f x a n) (h : n < 2 ^ f) : fx a * fx x ^ n ≤ fx (pw mulHi f x a n) := by
  induction f generalizing x a n with
  | zero => simp [pw, show n = 0 by omega]
  | succ f ih =>
    refine le_trans ?_ (ih _ _ _ (by omega))
    rw [pow_split (fx x) n, ← mul_assoc]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (mul_self_nonneg _) (fx_mulHi ..) _)
      (pow_nonneg (mul_self_nonneg _) _) (fx_nonneg _)
    split_ifs <;> simp [fx_mulHi]

/-- The probability that the words pass. -/
noncomputable def acc : List ℕ → ℕ → ℝ
  | [], _ => 1
  | c :: cs, y => (if y % 2 = 0 then 1 else (c : ℝ) / 2 ^ 64) * acc cs (y / 2)

theorem chain_lt {lo hi c} (h : chain lo hi c = true) : ∀ x ∈ c, x < 2 ^ 64 := by
  induction c generalizing lo hi with
  | nil => simp
  | cons c cs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.forall_mem_cons.2 ⟨h.1.2, ih h.2⟩

theorem acc_bounds {lo hi c} (h : chain lo hi c = true) {γ : ℝ} (h1 : fx lo ≤ γ) (h2 : γ ≤ fx hi)
    (h3 : γ ≤ 1) {y : ℕ} (hy : y < 2 ^ c.length) :
    γ ^ y ≤ acc c y ∧ acc c y ≤ γ ^ y + c.length / 2 ^ 62 := by
  induction c generalizing lo hi γ y with
  | nil => simp [acc, show y = 0 by simpa using hy]
  | cons c cs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨a, b⟩, d⟩, e⟩ := h
    have h0 : 0 ≤ γ := (fx_nonneg _).trans h1
    have := fx_nonneg lo
    have := fx_nonneg hi
    obtain ⟨i1, i2⟩ := ih e (γ := γ * γ) ((fx_mulLo ..).trans (by gcongr))
      (le_trans (by gcongr) (fx_mulHi ..)) (by nlinarith) (y := y / 2)
      (by simp [pow_succ] at hy; omega)
    have ec : fx (c * 2 ^ 256) = c / 2 ^ 64 := by unfold fx; push_cast; field_simp; ring
    have c1 : γ ≤ c / 2 ^ 64 := h2.trans (ec ▸ fx_mono a)
    have c2 : (c / 2 ^ 64 : ℝ) ≤ γ + 1 / 2 ^ 62 := by
      have e : fx (lo + 2 ^ 258) = fx lo + 1 / 2 ^ 62 := by unfold fx; push_cast; field_simp; ring
      exact (ec.symm.trans_le (fx_mono b)).trans (e.trans_le (add_le_add h1 le_rfl))
    have c3 : (c / 2 ^ 64 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast d.le
    have g1 : (γ * γ) ^ (y / 2) ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
    have g0 : 0 ≤ (γ * γ) ^ (y / 2) := by positivity
    have n0 : (0 : ℝ) ≤ cs.length / 2 ^ 62 := by positivity
    have el : (((c :: cs).length : ℕ) / 2 ^ 62 : ℝ) = cs.length / 2 ^ 62 + 1 / 2 ^ 62 := by
      simp; ring
    have e0 : (0 : ℝ) ≤ 1 / 2 ^ 62 := by positivity
    rw [pow_split γ y, acc, el]
    generalize (1 / 2 ^ 62 : ℝ) = η at *
    generalize (cs.length / 2 ^ 62 : ℝ) = m at *
    generalize (c / 2 ^ 64 : ℝ) = u at *
    split_ifs
    · constructor <;> linarith
    · constructor
      · gcongr; linarith
      · nlinarith [mul_le_mul_of_nonneg_left i2 (h0.trans c1), mul_le_mul_of_nonneg_right c2 g0,
          mul_le_mul_of_nonneg_right c3 n0, mul_le_mul_of_nonneg_left g1 e0]

/-- What the check gives for the root `β`. -/
theorem GaussOk.spec {W b c lo hi} (h : GaussOk W b c lo hi = true) {β : ℝ} (h0 : 0 ≤ β)
    (hβ : β ^ W = 2045 / 2048) :
    (1 ≤ b ∧ b ≤ 32 ∧ c.length ≤ 64 ∧ 4 ^ b ≤ 2143 * 961 * W ∧ ∀ x ∈ c, x < 2 ^ 64) ∧
    β ^ (2 ^ (b - 1)) ^ 2 ≤ 1 / 2 ^ num(level + 38) ∧
    ∀ y ≤ (2 ^ (b - 1)) ^ 2, β ^ y ≤ acc c y ∧ acc c y ≤ β ^ y + 1 / 2 ^ 56 := by
  simp only [GaussOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w0, -⟩, b1⟩, b2⟩, l1⟩, l2⟩, r1⟩, r2⟩, ch⟩, tl⟩, bx⟩ := h
  have eo := cast_one
  have lo' : fx lo ≤ β := by
    refine le_of_pow_le_pow_left₀ w0.ne' h0 ?_
    have := pw_hi (W.log2 + 1) lo one W Nat.lt_log2_self
    rw [fx_one, one_mul] at this
    rw [hβ]; refine this.trans ?_
    have := (Nat.cast_le (α := ℝ)).2 r1
    push_cast at this; rw [eo] at this
    unfold fx; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hi' : β ≤ fx hi := by
    refine le_of_pow_le_pow_left₀ w0.ne' (fx_nonneg _) ?_
    have := pw_lo (W.log2 + 1) hi one W Nat.lt_log2_self
    rw [fx_one, one_mul] at this
    rw [hβ]; refine le_trans ?_ this
    have := (Nat.cast_le (α := ℝ)).2 r2
    push_cast at this; rw [eo] at this
    unfold fx; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have le1 : β ≤ 1 := le_of_pow_le_pow_left₀ w0.ne' zero_le_one (by rw [hβ]; norm_num)
  have e : (2 ^ (b - 1)) ^ 2 = 2 ^ (2 * b - 2) := by rw [← pow_mul]; congr 1; omega
  refine ⟨⟨b1, b2, l2, bx, chain_lt ch⟩, ?_, fun y hy => ?_⟩
  · have := pw_hi (2 * b - 1) hi one (2 ^ (2 * b - 2)) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [fx_one, one_mul] at this
    rw [e]
    refine (pow_le_pow_left₀ h0 hi' _).trans (this.trans ((fx_mono tl).trans_eq ?_))
    unfold fx; push_cast; field_simp; norm_num
  · have := acc_bounds ch lo' hi' le1 (y := y)
      (hy.trans_lt (e ▸ Nat.pow_lt_pow_right (by norm_num) (by omega)))
    refine ⟨this.1, this.2.trans (add_le_add le_rfl ?_)⟩
    have : (c.length : ℝ) ≤ 64 := by exact_mod_cast l2
    calc _ ≤ (64 / 2 ^ 62 : ℝ) := by gcongr
      _ = _ := by norm_num

end Sylvanite.Cost
