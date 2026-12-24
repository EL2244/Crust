import KeyMoves.Bytes.Witness.Suite

/-! # Figures for the terms that are no advantages

Here `Q` is `calls + held`, `S` is the number of slots, and `γ = 2 ^ -256` is the least value that coins of 32 bytes allow (`spread_ge`). No figure is given for a
real KEM or a real signature scheme.

* `string_figures`: the term for strings at 512 and at 256 bits. At 256 bits it reaches 1 at `Q = 2 ^ 126`.
* `rest_figures`: the sum of the terms for ciphertexts, strings and secrets, where `made + S ≤ 2 ^ 40`.
* `rest_void`: the bound says nothing at 256 bits from `Q = 2 ^ 126` on, and nothing at any size from `n² cap = 2 ^ 126` on. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
variable {T : Sorts} {F : Frame T} {γ : ℝ} {calls made held : ℕ}

/-- The term for collisions and guesses of strings. -/
def strings (bits : ℕ) (Q : ℝ) : ℝ := 16 * Q ^ 2 / 2 ^ bits
/-- The terms for ciphertexts, strings and secrets, where `x` bounds `made + S`. -/
def guesses (bits : ℕ) (γ Q x : ℝ) : ℝ := 4 * x * (Q + x) * γ + strings bits Q + 4 * Q / 2 ^ 256
/-- The terms for failures and for equal keys, which the suite fixes. -/
def faults (F : Frame T) : ℝ := 2 * Fintype.card F.Slot * F.suite.capsule.failure + F.n ^ 2 * (twice F.suite.keygen + twice F.suite.linkgen)

theorem card_slot (F : Frame T) : Fintype.card F.Slot = 2 * F.n ^ 2 * F.cap := by simp [Frame.Slot]; ring
theorem faults_nonneg (F : Frame T) : 0 ≤ faults F := by
  have : 0 ≤ F.suite.capsule.failure := ENNReal.toReal_nonneg
  have : 0 ≤ twice F.suite.keygen := ENNReal.toReal_nonneg
  have : 0 ≤ twice F.suite.linkgen := ENNReal.toReal_nonneg
  unfold faults; positivity
theorem toy_faults {b l} (h : F.suite = toy b l) : faults F ≤ F.n ^ 2 * (2 / 2 ^ 256) := by
  rw [faults, h, toy_failure, mul_zero, zero_add]; gcongr; exact toy_twice b l
theorem rest_le (hγ : 0 ≤ γ) {Q x : ℕ} (hQ : calls + held ≤ Q) (hx : made + Fintype.card F.Slot ≤ x) :
    rest F γ calls made held ≤ faults F + guesses F.bits γ Q x := by
  have a : (calls + held : ℝ) ≤ Q := by exact_mod_cast hQ
  have b : (made + Fintype.card F.Slot : ℝ) ≤ x := by exact_mod_cast hx
  have c : (Fintype.card F.Slot : ℝ) ≤ x := by exact_mod_cast le_add_self.trans hx
  simp only [rest, faults, guesses, strings, add_assoc]
  rw [← add_assoc (calls : ℝ)]
  gcongr
/-- A premise `Spread γ` forces `γ ≥ 2 ^ -256` for coins of 32 bytes. -/
theorem spread_ge {S : Suite} (h : S.Spread γ) (c : Fintype.card S.Coins ≤ 2 ^ 256) : 1 / 2 ^ 256 ≤ γ := by
  classical
  obtain ⟨x⟩ := S.has
  refine le_trans ?_ (h 0 (S.enc 0 x).1)
  have : 0 < Fintype.card S.Coins := Fintype.card_pos
  rw [share_eq]
  gcongr
  · exact Nat.one_le_cast.2 (card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ x, rfl⟩⟩)
  · exact_mod_cast c

def StringFigures : Prop :=
  (strings 512 (2 ^ 128) = 1 / 2 ^ 252 ∧ strings 512 (2 ^ 100) = 1 / 2 ^ 308 ∧ strings 512 (2 ^ 64) = 1 / 2 ^ 380) ∧
  (strings 256 (2 ^ 128) = 16 ∧ strings 256 (2 ^ 100) = 1 / 2 ^ 52 ∧ strings 256 (2 ^ 64) = 1 / 2 ^ 124) ∧ ∀ Q ≥ 0, 1 ≤ strings 256 Q ↔ 2 ^ 126 ≤ Q
set_option exponentiation.threshold 600 in
theorem string_figures : StringFigures := by
  refine ⟨by norm_num [strings], by norm_num [strings], fun Q h => ?_⟩
  rw [strings, one_le_div (by positivity), ← pow_le_pow_iff_left₀ (a := 2 ^ 126) (by positivity) h two_ne_zero]
  constructor <;> intro <;> linarith
/-- An entry holds the bits of a string, the logarithm of the bound on `Q`, and the logarithm of the figure. -/
def RestFigures : Prop := ∀ y ∈ [(512, 128, 85), (512, 100, 113), (512, 64, 149), (256, 100, 51), (256, 64, 123)], ∀ (T : Sorts) (F : Frame T) (calls made held : ℕ),
  F.bits = y.1 → calls + held ≤ 2 ^ y.2.1 → made + Fintype.card F.Slot ≤ 2 ^ 40 → rest F (1 / 2 ^ 256) calls made held < faults F + 1 / 2 ^ y.2.2
set_option exponentiation.threshold 600 in
theorem rest_figures : RestFigures := fun y hy T F calls made held e hQ hx => by
  refine (rest_le (by positivity) hQ hx).trans_lt (add_lt_add_right ?_ _)
  rw [e]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> norm_num [guesses, strings]
def RestVoid : Prop := ∀ (T : Sorts) (F : Frame T) (γ : ℝ) (calls made held : ℕ), 1 / 2 ^ 256 ≤ γ →
  (F.bits = 256 ∧ 2 ^ 126 ≤ calls + held ∨ 2 ^ 126 ≤ F.n ^ 2 * F.cap) → 1 ≤ rest F γ calls made held
theorem rest_void : RestVoid := fun T F γ calls made held hγ h => by
  have f := faults_nonneg F
  have g : 0 ≤ γ := le_trans (by positivity) hγ
  have a : 0 ≤ 4 * (made + Fintype.card F.Slot : ℝ) * (calls + held + Fintype.card F.Slot) * γ := by positivity
  have b : 0 ≤ 16 * (calls + held : ℝ) ^ 2 / 2 ^ F.bits := by positivity
  have c : 0 ≤ 4 * (calls + held : ℝ) / 2 ^ 256 := by positivity
  unfold faults at f; unfold rest
  rcases h with ⟨e, h⟩ | h
  · have := (string_figures.2.2 (calls + held) (by positivity)).2 (by exact_mod_cast h)
    rw [strings, ← e] at this; linarith
  · have s : (2 ^ 127 : ℝ) ≤ Fintype.card F.Slot := by rw [card_slot, mul_assoc]; exact_mod_cast (by omega : 2 ^ 127 ≤ 2 * (F.n ^ 2 * F.cap))
    have : 4 * (0 + 2 ^ 127 : ℝ) * (0 + 2 ^ 127) * (1 / 2 ^ 256) ≤ 4 * (made + Fintype.card F.Slot : ℝ) * (calls + held + Fintype.card F.Slot) * γ := by
      gcongr <;> positivity
    linarith

end KeyMoves.Bytes.Witness
