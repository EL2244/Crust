import NistP.Small.Check.Shorten
import Mathlib.Tactic
import Mathlib.Data.Nat.Size
/-! # The first numbers of shorten's pairs do not grow -/
namespace NistP.Small.Shorten
set_option exponentiation.threshold 700

theorem size_eq (x : ℕ) : size x = x.size := by
  unfold size; split
  · simp [*]
  · rename_i h
    exact le_antisymm (Nat.lt_size.2 (Nat.log2_self_le h)) (Nat.size_le.2 Nat.lt_log2_self)
theorem size_le {x k : ℕ} : size x ≤ k ↔ x < 2 ^ k := size_eq x ▸ Nat.size_le
theorem lt_size {x k : ℕ} : k < size x ↔ 2 ^ k ≤ x := size_eq x ▸ Nat.lt_size
theorem size_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := size_le.2 (h.trans_lt (size_le.1 le_rfl))

theorem less_lt (a b : ℕ) : less a b < 2 ^ 576 := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem comb_lt (s x t y : ℕ) : comb s x t y < 2 ^ 576 := less_lt ..
theorem upright_lt (u : ℕ) {a : ℕ} (h : a < 2 ^ 576) : upright u a < 2 ^ 576 := by unfold upright; split; exacts [h, less_lt ..]
theorem upright_less {a b : ℕ} (h : |(a - b : ℤ)| < 2 ^ 574) : upright (less a b) (less a b) < 2 ^ 574 := by
  have := abs_lt.1 h
  unfold upright less; split <;> omega

/-- s a₀ − t b₀ is a₀, −b₀, or small with small factors. -/
def Near (a₀ b₀ s t : ℕ) : Prop := s = 1 ∧ t = 0 ∨ s = 0 ∧ t = 1 ∨ s ≤ 2 ^ 31 ∧ t ≤ 2 ^ 31 ∧ |(s * a₀ - t * b₀ : ℤ)| ≤ 2 ^ 62
theorem Near.le {a₀ b₀ s t : ℕ} (h : Near a₀ b₀ s t) : s ≤ 2 ^ 31 ∧ t ≤ 2 ^ 31 := by rcases h with h | h | h <;> omega

/-- What holds between Euclid's steps from a₀ and b₀ -/
structure Steps (a₀ b₀ a b s₀ s₁ t₀ t₁ : ℕ) : Prop where
  top : b₀ ≤ a₀ ∧ a₀ < 2 ^ 63
  near : Near a₀ b₀ s₀ t₀ ∧ Near a₀ b₀ s₁ t₁
  le : b ≤ a ∧ a < 2 ^ 63
  back : s₁ * a + s₀ * b = b₀ ∧ t₁ * a + t₀ * b = a₀
  sign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (a : ℤ) = ε * (s₀ * a₀ - t₀ * b₀) ∧ (b : ℤ) = -ε * (s₁ * a₀ - t₁ * b₀)

theorem Steps.start {a b : ℕ} (le : b ≤ a) (lt : a < 2 ^ 63) : Steps a b a b 1 0 0 1 :=
  ⟨⟨le, lt⟩, ⟨.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩)⟩, ⟨le, lt⟩, ⟨by simp, by simp⟩, 1, .inl rfl, by simp, by simp⟩

theorem Steps.next {a₀ b₀ a b s₀ s₁ t₀ t₁ : ℕ} (h : Steps a₀ b₀ a b s₀ s₁ t₀ t₁) (hb : 2 ^ 32 ≤ b) :
    s₀ + a / b * s₁ ≤ 2 ^ 31 ∧ t₀ + a / b * t₁ ≤ 2 ^ 31 ∧ Steps a₀ b₀ b (a % b) s₁ (s₀ + a / b * s₁) t₁ (t₀ + a / b * t₁) := by
  obtain ⟨⟨l0, l1⟩, ⟨-, n1⟩, ⟨ba, lt⟩, ⟨ib, ia⟩, ε, hε, za, zb⟩ := h
  have dm := Nat.div_add_mod a b
  have ml := Nat.mod_lt a (show 0 < b by omega)
  have q1 : 1 ≤ a / b := Nat.div_pos ba (by omega)
  generalize a / b = q at *
  generalize a % b = r at *
  have small {x₀ x₁ c : ℕ} (e : x₁ * a + x₀ * b = c) (hc : c < 2 ^ 63) : (x₀ + q * x₁) * b + x₁ * r = c ∧ x₀ + q * x₁ ≤ 2 ^ 31 := by
    have e' : (x₀ + q * x₁) * b + x₁ * r = c := by rw [← e, ← dm]; ring
    exact ⟨e', by by_contra z; have := Nat.mul_le_mul (Nat.le_of_not_le z) hb; omega⟩
  obtain ⟨jb, kb⟩ := small ib (by omega)
  obtain ⟨ja, ka⟩ := small ia l1
  have qb : b ≤ b * q := Nat.le_mul_of_pos_right _ q1
  have zr : (r : ℤ) = ε * (((s₀ + q * s₁ : ℕ) : ℤ) * a₀ - ((t₀ + q * t₁ : ℕ) : ℤ) * b₀) := by
    rw [show (r : ℤ) = a - b * q by rw [← dm]; push_cast; ring, za, zb]; push_cast; ring
  refine ⟨kb, ka, ⟨l0, l1⟩, ⟨n1, .inr (.inr ⟨kb, ka, ?_⟩)⟩, ⟨ml.le, by omega⟩, ⟨jb, ja⟩, -ε, by omega, zb, by rwa [neg_neg]⟩
  generalize ((s₀ + q * s₁ : ℕ) : ℤ) * a₀ - ((t₀ + q * t₁ : ℕ) : ℤ) * b₀ = d at zr
  rcases hε with rfl | rfl <;> rw [abs_le] <;> constructor <;> omega

theorem Steps.factors {a₀ b₀ l : ℕ} (hl : 2 ^ 32 ≤ l + 1) {a b s₀ s₁ t₀ t₁ : ℕ} (h : Steps a₀ b₀ a b s₀ s₁ t₀ t₁) :
    let r := factors l a b s₀ s₁ t₀ t₁; Near a₀ b₀ r.1 r.2.2.1 ∧ Near a₀ b₀ r.2.1 r.2.2.2 := by
  fun_induction Shorten.factors l a b s₀ s₁ t₀ t₁ with
  | case1 a b _ _ _ _ c ih => exact ih (h.next (by omega)).2.2
  | case2 => exact h.near

theorem spread {K a b e f s t : ℤ} (p : 0 < K) (e0 : 0 ≤ e) (e1 : e < K) (f0 : 0 ≤ f) (f1 : f < K) (s0 : 0 ≤ s) (s1 : s ≤ 2 ^ 31) (t0 : 0 ≤ t) (t1 : t ≤ 2 ^ 31) (h : |s * a - t * b| ≤ 2 ^ 62) :
    |s * (K * a + e) - t * (K * b + f)| < K * 2 ^ 63 := by
  obtain ⟨l1, l2⟩ := abs_le.1 h
  have a1 := mul_nonneg s0 e0; have a2 := mul_nonneg t0 f0
  have a3 := mul_le_mul s1 e1.le e0 (by norm_num); have a4 := mul_le_mul t1 f1.le f0 (by norm_num)
  have a5 := mul_le_mul_of_nonneg_left l1 p.le; have a6 := mul_le_mul_of_nonneg_left l2 p.le
  rw [show s * (K * a + e) - t * (K * b + f) = K * (s * a - t * b) + (s * e - t * f) by ring, abs_lt]
  constructor <;> linarith

theorem near_bound {x y k s t : ℕ} (le : y ≤ x) (lt : x < 2 ^ (k + 63)) (n : Near (x / 2 ^ k) (y / 2 ^ k) s t) : |(s * x - t * y : ℤ)| < 2 ^ (k + 63) := by
  rcases n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hs, ht, h⟩
  · simpa using (by exact_mod_cast lt : (x : ℤ) < 2 ^ (k + 63))
  · simpa using (by exact_mod_cast le.trans_lt lt : (y : ℤ) < 2 ^ (k + 63))
  have p := Nat.two_pow_pos k
  have ex := Nat.div_add_mod x (2 ^ k); have ey := Nat.div_add_mod y (2 ^ k)
  have mx := Nat.mod_lt x p; have my := Nat.mod_lt y p
  rw [pow_add]
  zify at ex ey mx my hs ht p
  have nx : (0 : ℤ) ≤ x % 2 ^ k := Int.emod_nonneg _ p.ne'
  have ny : (0 : ℤ) ≤ y % 2 ^ k := Int.emod_nonneg _ p.ne'
  push_cast at h
  have := spread p nx mx ny my (Int.natCast_nonneg s) hs (Int.natCast_nonneg t) ht h
  rwa [ex, ey] at this

/-- The top words fit 63 bits. -/
theorem top_lt {x : ℕ} (h : 63 ≤ size x) : x / 2 ^ (size x - 63) < 2 ^ 63 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact size_le.1 (by omega))
/-- With a long quotient the second number is shorter than the first. -/
theorem long_size {h x y : ℕ} (le : y ≤ x) (long : h < size y) (c : y / 2 ^ (size x - 63) < 2 ^ max (h - (size x - 63)) 32) : size y ≤ size x - 63 + 62 := by
  have s1 := size_mono le
  have : size y ≤ size x - 63 + max (h - (size x - 63)) 32 := size_le.2 (by rw [pow_add, mul_comm]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 c)
  omega

theorem turn_small {h : ℕ} {x : Pairs} (hh : 63 ≤ h) (le : x.u₁ ≤ x.u₀) (lt : x.u₀ < 2 ^ 574) (long : h < size x.u₁) :
    (turn h x).u₀ < 2 ^ 574 ∧ (turn h x).u₁ < 2 ^ 574 ∧ (turn h x).v₀ < 2 ^ 576 ∧ (turn h x).v₁ < 2 ^ 576 := by
  obtain ⟨a, b, c, d⟩ := x
  dsimp only at le lt long
  have s1 := size_mono le
  have s2 := size_le.2 lt
  have p := Nat.two_pow_pos (max (h - (size a - 63)) 32)
  refine ⟨?_, ?_, upright_lt _ (comb_lt ..), upright_lt _ (comb_lt ..)⟩ <;> simp only [turn, comb] <;> refine upright_less ?_ <;> split <;> rename_i q
  iterate 2
    · have sz := long_size le long q
      have yj : b * 2 ^ (size a - 63 + 62 - size b) ≤ a := calc
        _ ≤ 2 ^ size b * 2 ^ (size a - 63 + 62 - size b) := Nat.mul_le_mul_right _ (size_le.1 le_rfl).le
        _ = 2 ^ (size a - 63 + 62) := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := lt_size.1 (by omega)
      rw [factors, ite_eq_right (by omega), less]
      generalize b * 2 ^ _ = z at *
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]
      rw [abs_lt]; constructor <;> omega
    · have n := (Steps.start (Nat.div_le_div_right le) (top_lt (x := a) (by omega))).factors (l := 2 ^ max (h - (size a - 63)) 32 - 1)
        (by have := Nat.pow_le_pow_right two_pos (le_max_right (h - (size a - 63)) 32); omega)
      have kb : (2 : ℤ) ^ (size a - 63 + 63) ≤ 2 ^ 574 := pow_le_pow_right₀ (by decide) (by omega)
      push_cast
      first | exact (near_bound le (size_le.1 (by omega)) n.1).trans_le kb | exact (near_bound le (size_le.1 (by omega)) n.2).trans_le kb

end NistP.Small.Shorten
