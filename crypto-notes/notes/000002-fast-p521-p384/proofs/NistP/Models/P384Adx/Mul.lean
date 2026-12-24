import NistP.Models.P384Adx.Digits
import NistP.Models.Common.Frame
import NistP.Models.Common.Chars
import NistP.Formulas.Shipped.Odd63Frame161m54s
import NistP.Formulas.Shipped.Odd63Frame159m53s
import NistP.Formulas.Shipped.LadderStartFrame
import NistP.Formulas.Shipped.LadderEndFrame
import NistP.Formulas.Doubling.DblTangent4m4s
import NistP.Formulas.Doubling.DblTangentLast3m3s
import NistP.Formulas.Doubling.DblTangentNegsq4m4s
import NistP.Formulas.Addition.MaddNegTangentHalf10m3s
import NistP.Scalar.WindowSchemes
import NistP.Spec.P384

/-!
# P-384 with 64-bit multiplications: `[k] P` on field elements

A table of the odd multiples up to `63 P` over a common denominator `F` (a frame, see `Common/Frame.lean`), then 63
windows of six doublings and one addition on the curve of that scale. The state `[X, N, Z, L]` has `x = X / Z^2`,
`y = N / (2 Z^3)` and the tangent's numerator `L`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Adx
open NistP.Formulas

section Model
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

/-- The entry `(x F^2, ± 2 y F^3)` for digit `i`; `T = [x₁, u₁, x₃, u₃, .., x₆₃, u₆₃, F]`. -/
def row (T : List R) (k i : Nat) : List R :=
  let u := T.getD (2 * place k i + 1) ((0 : Int) : R)
  [T.getD (2 * place k i) ((0 : Int) : R), if flip k i then -u else u]

/-- Six doublings and one addition on the state `[X, N, Z, L]`; `half` is one half. -/
def window (half : R) (s e : List R) : List R :=
  let d := dbl_tangent_4m4s.prog.eval
  madd_neg_tangent_half_10m3s.prog.eval
    (dbl_tangent_last_3m3s.prog.eval (d (d (d (d (d s))))) ++ e ++ [half])

/-- The state after `j` windows. -/
def state (half : R) (T : List R) (k : Nat) : Nat → List R
  | 0 => ladder_start_frame.prog.eval (row T k 63 ++ [T.getD 64 ((0 : Int) : R)])
  | j + 1 => window half (state half T k j) (row T k (62 - j))

/-- The ladder, given the table. -/
def ladder (half : R) (T : List R) (k : Nat) : List R :=
  ladder_end_frame.prog.eval ((state half T k 63).take 3 ++ [T.getD 64 ((0 : Int) : R), half])

/-- `[k] (x, y)` as `[X, Y, Z]`. -/
def coreMul (half : R) (k : Nat) (x y : R) : List R :=
  ladder half (odd_63_frame_161m54s.prog.eval [x, y]) k

/-- The same with the second program for the table (159M + 53S). -/
def coreMul' (half : R) (k : Nat) (x y : R) : List R :=
  ladder half (odd_63_frame_159m53s.prog.eval [x, y]) k

end Model

/-- `T` holds the odd multiples of `P` over its last element. -/
def TableOk (P : P384.Point) (T : List P384.F) : Prop :=
  ∀ i : ℕ, i < 32 → Rep.jacN ((2 * (i : ℤ) + 1) • P) (T.getD (2 * i) 0) (T.getD (2 * i + 1) 0) (T.getD 64 0)

theorem tableOk_of_list {P : P384.Point} {x1 u1 x3 u3 x5 u5 x7 u7 x9 u9 x11 u11 x13 u13 x15 u15 x17 u17 x19 u19 x21 u21 x23 u23 x25 u25 x27 u27 x29 u29 x31 u31 x33 u33 x35 u35 x37 u37 x39 u39 x41 u41 x43 u43 x45 u45 x47 u47 x49 u49 x51 u51 x53 u53 x55 u55 x57 u57 x59 u59 x61 u61 x63 u63 F : P384.F}
    (h : Rep.jacN (P) x1 u1 F ∧
      Rep.jacN ((3 : ℤ) • P) x3 u3 F ∧
      Rep.jacN ((5 : ℤ) • P) x5 u5 F ∧
      Rep.jacN ((7 : ℤ) • P) x7 u7 F ∧
      Rep.jacN ((9 : ℤ) • P) x9 u9 F ∧
      Rep.jacN ((11 : ℤ) • P) x11 u11 F ∧
      Rep.jacN ((13 : ℤ) • P) x13 u13 F ∧
      Rep.jacN ((15 : ℤ) • P) x15 u15 F ∧
      Rep.jacN ((17 : ℤ) • P) x17 u17 F ∧
      Rep.jacN ((19 : ℤ) • P) x19 u19 F ∧
      Rep.jacN ((21 : ℤ) • P) x21 u21 F ∧
      Rep.jacN ((23 : ℤ) • P) x23 u23 F ∧
      Rep.jacN ((25 : ℤ) • P) x25 u25 F ∧
      Rep.jacN ((27 : ℤ) • P) x27 u27 F ∧
      Rep.jacN ((29 : ℤ) • P) x29 u29 F ∧
      Rep.jacN ((31 : ℤ) • P) x31 u31 F ∧
      Rep.jacN ((33 : ℤ) • P) x33 u33 F ∧
      Rep.jacN ((35 : ℤ) • P) x35 u35 F ∧
      Rep.jacN ((37 : ℤ) • P) x37 u37 F ∧
      Rep.jacN ((39 : ℤ) • P) x39 u39 F ∧
      Rep.jacN ((41 : ℤ) • P) x41 u41 F ∧
      Rep.jacN ((43 : ℤ) • P) x43 u43 F ∧
      Rep.jacN ((45 : ℤ) • P) x45 u45 F ∧
      Rep.jacN ((47 : ℤ) • P) x47 u47 F ∧
      Rep.jacN ((49 : ℤ) • P) x49 u49 F ∧
      Rep.jacN ((51 : ℤ) • P) x51 u51 F ∧
      Rep.jacN ((53 : ℤ) • P) x53 u53 F ∧
      Rep.jacN ((55 : ℤ) • P) x55 u55 F ∧
      Rep.jacN ((57 : ℤ) • P) x57 u57 F ∧
      Rep.jacN ((59 : ℤ) • P) x59 u59 F ∧
      Rep.jacN ((61 : ℤ) • P) x61 u61 F ∧
      Rep.jacN ((63 : ℤ) • P) x63 u63 F) :
    TableOk P [x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15, x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31, x33, u33, x35, u35, x37, u37, x39, u39, x41, u41, x43, u43, x45, u45, x47, u47, x49, u49, x51, u51, x53, u53, x55, u55, x57, u57, x59, u59, x61, u61, x63, u63, F] := by
  obtain ⟨h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25, h27, h29, h31, h33, h35, h37, h39, h41, h43, h45, h47, h49, h51, h53, h55, h57, h59, h61, h63⟩ := h
  intro i hi
  interval_cases i
  · simpa using h1
  all_goals assumption

theorem tableOk {P : P384.Point} {x y : P384.F} (hP : IsAff P x y) :
    TableOk P (odd_63_frame_161m54s.prog.eval [x, y]) := by
  obtain ⟨x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15, x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31, x33, u33, x35, u35, x37, u37, x39, u39, x41, u41, x43, u43, x45, u45, x47, u47, x49, u49, x51, u51, x53, u53, x55, u55, x57, u57, x59, u59, x61, u61, x63, u63, F, e⟩ := odd_63_frame_161m54s.shape x y
  have nz := fun m h0 h => P384.small_smul_ne hP.ne_zero (m := m) h0 h
  have h := odd_63_frame_161m54s.correct two_ne384 three_ne384 ⟨x, y, hP, rfl, rfl⟩ e
    (nz 48 (by norm_num) (by norm_num)) (nz 5 (by norm_num) (by norm_num)) (nz 7 (by norm_num) (by norm_num)) (nz 9 (by norm_num) (by norm_num)) (nz 11 (by norm_num) (by norm_num)) (nz 13 (by norm_num) (by norm_num)) (nz 15 (by norm_num) (by norm_num)) (nz 17 (by norm_num) (by norm_num)) (nz 19 (by norm_num) (by norm_num)) (nz 21 (by norm_num) (by norm_num)) (nz 23 (by norm_num) (by norm_num)) (nz 25 (by norm_num) (by norm_num)) (nz 27 (by norm_num) (by norm_num)) (nz 29 (by norm_num) (by norm_num)) (nz 31 (by norm_num) (by norm_num)) (nz 33 (by norm_num) (by norm_num)) (nz 35 (by norm_num) (by norm_num)) (nz 37 (by norm_num) (by norm_num)) (nz 39 (by norm_num) (by norm_num)) (nz 41 (by norm_num) (by norm_num)) (nz 43 (by norm_num) (by norm_num)) (nz 45 (by norm_num) (by norm_num)) (nz 47 (by norm_num) (by norm_num)) (nz 49 (by norm_num) (by norm_num)) (nz 51 (by norm_num) (by norm_num)) (nz 53 (by norm_num) (by norm_num)) (nz 55 (by norm_num) (by norm_num)) (nz 57 (by norm_num) (by norm_num)) (nz 59 (by norm_num) (by norm_num)) (nz 61 (by norm_num) (by norm_num)) (nz 63 (by norm_num) (by norm_num))
  rw [e]
  exact tableOk_of_list h

theorem tableOk' {P : P384.Point} {x y : P384.F} (hP : IsAff P x y) :
    TableOk P (odd_63_frame_159m53s.prog.eval [x, y]) := by
  obtain ⟨x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15, x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31, x33, u33, x35, u35, x37, u37, x39, u39, x41, u41, x43, u43, x45, u45, x47, u47, x49, u49, x51, u51, x53, u53, x55, u55, x57, u57, x59, u59, x61, u61, x63, u63, F, e⟩ := odd_63_frame_159m53s.shape x y
  have nz := fun m h0 h => P384.small_smul_ne hP.ne_zero (m := m) h0 h
  have h := odd_63_frame_159m53s.correct two_ne384 three_ne384 ⟨x, y, hP, rfl, rfl⟩ e
    (nz 48 (by norm_num) (by norm_num)) (nz 5 (by norm_num) (by norm_num)) (nz 7 (by norm_num) (by norm_num)) (nz 9 (by norm_num) (by norm_num)) (nz 11 (by norm_num) (by norm_num)) (nz 13 (by norm_num) (by norm_num)) (nz 15 (by norm_num) (by norm_num)) (nz 17 (by norm_num) (by norm_num)) (nz 19 (by norm_num) (by norm_num)) (nz 21 (by norm_num) (by norm_num)) (nz 23 (by norm_num) (by norm_num)) (nz 25 (by norm_num) (by norm_num)) (nz 27 (by norm_num) (by norm_num)) (nz 29 (by norm_num) (by norm_num)) (nz 31 (by norm_num) (by norm_num)) (nz 33 (by norm_num) (by norm_num)) (nz 35 (by norm_num) (by norm_num)) (nz 37 (by norm_num) (by norm_num)) (nz 39 (by norm_num) (by norm_num)) (nz 41 (by norm_num) (by norm_num)) (nz 43 (by norm_num) (by norm_num)) (nz 45 (by norm_num) (by norm_num)) (nz 47 (by norm_num) (by norm_num)) (nz 49 (by norm_num) (by norm_num)) (nz 51 (by norm_num) (by norm_num)) (nz 53 (by norm_num) (by norm_num)) (nz 55 (by norm_num) (by norm_num)) (nz 57 (by norm_num) (by norm_num)) (nz 59 (by norm_num) (by norm_num)) (nz 61 (by norm_num) (by norm_num)) (nz 63 (by norm_num) (by norm_num))
  rw [e]
  exact tableOk_of_list h

section Ladder
variable {F : Type} [Field F] [DecidableEq F] {a b : F}

/-- The list is a state `[X, N, Z, L]` for the point `A`. -/
def IsState (A : Pt a b) (s : List F) : Prop := ∃ X N Z L, s = [X, N, Z, L] ∧ Rep.jacL A X N Z L

theorem dbl_state (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {A : Pt a b} {s : List F} (h : IsState A s)
    (hA : (2 : ℤ) • A ≠ 0) : IsState ((-2 : ℤ) • A) (dbl_tangent_4m4s.prog.eval s) := by
  obtain ⟨X, N, Z, L, rfl, h⟩ := h
  obtain ⟨X', N', Z', L', e⟩ := dbl_tangent_4m4s.shape X N Z L
  exact ⟨_, _, _, _, e, dbl_tangent_4m4s.correct h₂ h₃ h e hA⟩

theorem window_state (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {half x u : F} (hh : 2 * half = 1) {A E : Pt a b}
    {s : List F} (h : IsState A s) (hE : Rep.affN E x u) (hA : ∀ j ≤ 6, 2 ^ j • A ≠ 0) (ok : AddOk (2 ^ 6 • A) E) :
    IsState (-(2 ^ 6 • A + E)) (window half s [x, u]) := by
  have h1 := dbl_state h₂ h₃ h fun e => hA 1 (by omega) (by linear_combination (norm := module) (1 : ℤ) • e)
  have h2 := dbl_state h₂ h₃ h1 fun e => hA 2 (by omega) (by linear_combination (norm := module) (-1 : ℤ) • e)
  have h3 := dbl_state h₂ h₃ h2 fun e => hA 3 (by omega) (by linear_combination (norm := module) (1 : ℤ) • e)
  have h4 := dbl_state h₂ h₃ h3 fun e => hA 4 (by omega) (by linear_combination (norm := module) (-1 : ℤ) • e)
  have h5 := dbl_state h₂ h₃ h4 fun e => hA 5 (by omega) (by linear_combination (norm := module) (1 : ℤ) • e)
  obtain ⟨X, N, Z, L, e5, h5⟩ := h5
  obtain ⟨X', N', Z', e6⟩ := dbl_tangent_last_3m3s.shape X N Z L
  have h6 := dbl_tangent_last_3m3s.correct h₂ h₃ h5 e6
    fun e => hA 6 (by omega) (by linear_combination (norm := module) (-1 : ℤ) • e)
  rw [show (-2 : ℤ) • (-2 : ℤ) • (-2 : ℤ) • (-2 : ℤ) • (-2 : ℤ) • (-2 : ℤ) • A = 2 ^ 6 • A by module] at h6
  obtain ⟨X'', N'', Z'', L'', e7⟩ := madd_neg_tangent_half_10m3s.shape X' N' Z' x u half
  have h7 := madd_neg_tangent_half_10m3s.correct h₂ h₃ hh h6 hE e7 ok.ne ok.ne_neg
  refine ⟨_, _, _, _, ?_, by rwa [neg_add']⟩
  simp only [window, e5, e6]; exact e7

omit [DecidableEq F] in
/-- Doubling with `-N^2` in place of `N^2` gives the same values. -/
theorem negsq_eq (X N Z L : F) :
    dbl_tangent_negsq_4m4s.prog.eval [X, N, Z, L] = dbl_tangent_4m4s.prog.eval [X, N, Z, L] := by
  obtain ⟨_, _, _, _, e⟩ := dbl_tangent_negsq_4m4s.shape X N Z L
  obtain ⟨_, _, _, _, e'⟩ := dbl_tangent_4m4s.shape X N Z L
  rw [e, e']
  refine dbl_tangent_negsq_4m4s.lines e ?_
  refine dbl_tangent_4m4s.lines e' ?_
  intros; subst_vars
  simp only [List.cons.injEq, and_true]
  repeat' constructor
  all_goals ring

end Ladder

theorem recode_lt {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) : (recode k).1 < 2 ^ 384 :=
  lt_of_le_of_lt (p384SixAway.safe k h0 hk).le (by decide +kernel)

theorem bits_lt (k i : ℕ) : bits k i < 64 := Nat.mod_lt _ (by omega)

theorem bits_digit (k i : ℕ) : oddDigit ((recode k).1 + 2 ^ 384) (6 * i) 6 = 2 * (bits k i : ℤ) - 63 := by
  have : bitsAt ((recode k).1 + 2 ^ 384) (6 * i + 1) 6 = bits k i := by
    have e : ((recode k).1 + 2 ^ 384) / 2 = halved k := by
      rw [halved, show 2 ^ 384 = 2 ^ 383 * 2 from pow_succ 2 383, Nat.add_mul_div_right _ _ (by omega)]
    rw [bitsAt, bits, Nat.shiftRight_eq_div_pow, pow_succ' 2 (6 * i), ← Nat.div_div_eq_div_mul, pow_mul, e]
    rfl
  rw [oddDigit_eq, this]; ring

theorem place_lt (k i : ℕ) : place k i < 32 := by
  have := bits_lt k i
  unfold place; split <;> omega

theorem bits_place (k i : ℕ) :
    2 * (bits k i : ℤ) - 63 = sgn (decide (bits k i < 32)) * (2 * (place k i : ℤ) + 1) := by
  have := bits_lt k i
  unfold place sgn
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

theorem affN_sgn {F : Type} [Field F] [DecidableEq F] {a b x u : F} {E : Pt a b} (h : Rep.affN E x u) (s : Bool) :
    Rep.affN (sgn s • E) x (if s then -u else u) := by
  cases s
  · simpa [sgn] using h
  · obtain ⟨x', y, h, rfl, rfl⟩ := h
    exact ⟨_, _, by simpa [sgn] using h.neg, rfl, by simp⟩

/-- STATUS: P-384 on 64-bit words: from a table of the odd multiples of a finite point `P`, the ladder gives Jacobian
coordinates of `[k] P` with `Z ≠ 0`, for every `1 ≤ k < n`. -/
theorem ladder_correct {half : P384.F} (hh : 2 * half = 1) {P : P384.Point} (hP : P ≠ 0) {T : List P384.F}
    (hT : TableOk P T) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, ladder half T k = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  have hf : T.getD 64 0 ≠ 0 := (hT 0 (by omega)).over.2
  -- the multiples of `Q` are those of `P`, with the sign of the result, on the curve of the scale
  set Q := frameHom hf (sgn (recode k).2 • P) with hQ
  have oQ : addOrderOf Q = P384.n := by
    rw [hQ, addOrderOf_frameHom, P384.addOrderOf_eq]
    cases (recode k).2 <;> simpa [sgn] using hP
  have hrow : ∀ i, ∃ x u, row T k i = [x, u] ∧ Rep.affN
      (sgn (decide (i % 2 = 0 ∨ i = 63)) • oddDigit ((recode k).1 + 2 ^ 384) (6 * i) 6 • Q) x u := fun i => by
    refine ⟨_, _, rfl, ?_⟩
    have := affN_sgn (affN_frameHom (hT _ (place_lt k i))) (flip k i)
    rw [Int.cast_zero]
    convert this using 1
    rw [bits_digit, bits_place, hQ, flip, sgn_xor, sgn_xor, map_zsmul, map_zsmul]
    module
  have := (p384SixAway.safe k h0 hk).loop (P := Q) oQ (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (fun i s A => IsState (sgn (decide (i % 2 = 1)) • A) s)
    (fun i => state half T k (63 - i)) 63 (fun i hi A h hA ok => ?_) ?_
  · obtain ⟨X, N, Z, L, e, x, y, h, hZ, hX, hN, -⟩ := this
    have h' : Rep.jacN (frameHom hf (k • P)) X N Z := by
      refine ⟨x, y, ?_, hZ, hX, hN⟩
      rw [← smul_of_choice (P384.addOrderOf_eq hP) (p384SixAway.congr k h0 hk), smul_comm, map_zsmul]
      rw [show sgn (decide (0 % 2 = 1)) = 1 from rfl, one_smul] at h
      exact h
    obtain ⟨X', Y', Z', e'⟩ := ladder_end_frame.shape X N Z (T.getD 64 0) half
    refine ⟨X', Y', Z', ?_, ladder_end_frame.correct two_ne384 three_ne384 hh ((jacN_frameHom_iff hf).1 h') e'⟩
    rw [ladder, show state half T k 63 = _ from e, Int.cast_zero]; exact e'
  · obtain ⟨x, u, e, hE⟩ := hrow i
    rw [oddDigit_add_pow (by omega)] at hE
    have par : decide (i % 2 = 0 ∨ i = 63) = decide ((i + 1) % 2 = 1) := decide_eq_decide.2 (by omega)
    rw [par] at hE
    have := window_state two_ne384 three_ne384 hh h hE (fun j hj => by
      rw [smul_comm]; cases decide ((i + 1) % 2 = 1) <;> simpa [sgn] using hA j hj)
      (by rw [smul_comm]; exact ok.sgn_smul _)
    rw [show 63 - i = (63 - (i + 1)) + 1 by omega, state, show 62 - (63 - (i + 1)) = i by omega, e]
    convert this using 1
    have : decide (i % 2 = 1) = !decide ((i + 1) % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [Nat.add_mod, h]
    rw [this, sgn_not]
    change _ • (2 ^ 6 • A + oddDigit (recode k).1 (6 * i) 6 • Q) = _
    module
  · obtain ⟨x, u, e, hE⟩ := hrow 63
    have top : oddDigit ((recode k).1 + 2 ^ 384) (6 * 63) 6 = _ :=
      oddDigit_top (p := 6 * 63) (w := 6) (recode_lt h0 hk) (by omega)
    rw [top] at hE
    obtain ⟨X, N, Z, L, e'⟩ := ladder_start_frame.shape x u (T.getD 64 0)
    refine ⟨X, N, Z, L, by rw [Nat.sub_self, state, e, Int.cast_zero]; exact e', ?_⟩
    have hJ : Rep.jacN _ x u 1 := hE.over.jacN one_ne_zero
    rw [hQ, ← map_zsmul, ← map_zsmul, jacN_frameHom_iff, one_mul] at hJ
    have := (jacL_frameHom_iff hf).2 (ladder_start_frame.correct two_ne384 three_ne384 hJ e')
    rwa [map_zsmul, map_zsmul] at this

/-- STATUS: P-384 on 64-bit words: the field-level model of variable-base multiplication gives Jacobian coordinates of
`[k] P` with `Z ≠ 0`, for every point `P = (x, y)` of the curve and `1 ≤ k < n`. -/
theorem coreMul_correct {half x y : P384.F} (hh : 2 * half = 1) {P : P384.Point} (hP : IsAff P x y)
    {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreMul half k x y = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z :=
  ladder_correct hh hP.ne_zero (tableOk hP) h0 hk

/-- STATUS: The same for the model whose table is made by the second program. -/
theorem coreMul'_correct {half x y : P384.F} (hh : 2 * half = 1) {P : P384.Point} (hP : IsAff P x y)
    {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreMul' half k x y = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z :=
  ladder_correct hh hP.ne_zero (tableOk' hP) h0 hk

/-- The relational form: any sequence of states that follows the steps is the model's. -/
theorem state_unique {half : P384.F} {T : List P384.F} {k : ℕ} (st : ℕ → List P384.F) (m : ℕ)
    (h0 : st 0 = ladder_start_frame.prog.eval (row T k 63 ++ [T.getD 64 ((0 : ℤ) : P384.F)]))
    (hs : ∀ j < m, st (j + 1) = window half (st j) (row T k (62 - j))) : st m = state half T k m := by
  induction m with
  | zero => exact h0
  | succ m ih => rw [hs m (by omega), ih fun j hj => hs j (by omega)]; rfl

end NistP.Models.P384Adx
