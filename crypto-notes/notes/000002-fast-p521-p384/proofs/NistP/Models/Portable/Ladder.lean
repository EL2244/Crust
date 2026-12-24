import NistP.Models.Portable.Digits
import NistP.Models.Common.Chars
import NistP.Scalar.WindowMul
import NistP.Formulas.OverRep
import NistP.Formulas.Shipped.LadderDouble4m4s
import NistP.Formulas.Shipped.LadderDoubleLast3m3s
import NistP.Formulas.Shipped.LadderAdd10m3s
import NistP.Formulas.Shipped.LadderStart1m1s
import NistP.Formulas.Shipped.LadderEnd1m

/-!
# The portable `[k]P`: the ladder over a table of odd multiples

The table is the list `X₁, N₁, X₃, N₃, .., X₆₃, N₆₃, F`; the state is `[X, N, Z, L]` at the scale `F`.
-/
namespace NistP.Models.Portable
open NistP.Formulas

section Model
variable {F : Type} [CommRing F]

/-- The point of the digit `2 w - 63`, negated where `flip`. -/
def entry (T : List F) (flip : Bool) (w : ℕ) : List F :=
  [T.getD (2 * place w) 0,
    if decide (w < 32) ^^ flip then -T.getD (2 * place w + 1) 0 else T.getD (2 * place w + 1) 0]

/-- The first state, from an entry `[x, u]` and the scale. -/
def start (q : List F) (f : F) : List F := q ++ 1 :: ladder_start_1m1s.prog.eval [q.getD 0 0, f]

/-- Six doublings and an addition. -/
def window (half : F) (s q : List F) : List F :=
  ladder_add_10m3s.prog.eval
    (ladder_double_last_3m3s.prog.eval (ladder_double_4m4s.prog.eval^[5] s) ++ q ++ [half])

/-- The state after `j` turns, for the `m + 1` digits of `h` and the first sign `f`. -/
def state (half : F) (T : List F) (h m : ℕ) (f : Bool) : ℕ → List F
  | 0 => start (entry T f (bits h m)) (T.getD 64 0)
  | j + 1 => window half (state half T h m f j) (entry T (flipAt f j) (bits h (m - 1 - j)))

/-- Jacobian coordinates from a state. -/
def finish (half : F) (s : List F) (f : F) : List F :=
  s.getD 0 0 :: ladder_end_1m.prog.eval [s.getD 1 0, s.getD 2 0, f, half]

/-- The ladder for the odd scalar `K`, negated where `minus`. -/
def ladder (half : F) (T : List F) (m K : ℕ) (minus : Bool) : List F :=
  finish half (state half T (halved (6 * (m + 1)) K) m (flipStart m minus) m) (T.getD 64 0)

/-- The relational form: any sequence of states that follows the steps is the model's. -/
theorem state_unique {half : F} {T : List F} {h m : ℕ} {f : Bool} (st : ℕ → List F) (r : ℕ)
    (h0 : st 0 = start (entry T f (bits h m)) (T.getD 64 0))
    (hs : ∀ j < r, st (j + 1) = window half (st j) (entry T (flipAt f j) (bits h (m - 1 - j)))) :
    st r = state half T h m f r := by
  induction r with
  | zero => exact h0
  | succ r ih => rw [hs r (by omega), ih fun j hj => hs j (by omega)]; rfl

end Model

section Steps
variable {F : Type} [Field F] [DecidableEq F] {a b f : F}

/-- The list holds the odd multiples `1 .. 63` of `P` at the scale at its end. -/
def TableOk (P : Pt a b) (T : List F) : Prop :=
  ∀ i : ℕ, i < 32 → Rep.jacN ((2 * (i : ℤ) + 1) • P) (T.getD (2 * i) 0) (T.getD (2 * i + 1) 0) (T.getD 64 0)

def IsState (f : F) (A : Pt a b) (s : List F) : Prop :=
  ∃ X N Z L, s = [X, N, Z, L] ∧ Rep.jacL A X N (Z * f) L

theorem dbl_state (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {A : Pt a b} {s : List F} (h : IsState f A s)
    (hA : (2 : ℤ) • A ≠ 0) : IsState f ((-2 : ℤ) • A) (ladder_double_4m4s.prog.eval s) := by
  obtain ⟨X, N, Z, L, rfl, h⟩ := h
  obtain ⟨X', N', Z', L', e⟩ := ladder_double_4m4s.shape X N Z L
  exact ⟨_, _, _, _, e, ladder_double_4m4s.correct h₂ h₃ h e hA⟩

theorem window_state (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {half x u : F} (hh : 2 * half = 1) {A E : Pt a b}
    {s : List F} (h : IsState f A s) (hE : Rep.jacN E x u f) (hA : ∀ j ≤ 6, 2 ^ j • A ≠ 0)
    (ok : AddOk (2 ^ 6 • A) E) : IsState f (-(2 ^ 6 • A + E)) (window half s [x, u]) := by
  have h1 := dbl_state h₂ h₃ h fun e => hA 1 (by omega) (by linear_combination (norm := module) (1 : ℤ) • e)
  have h2 := dbl_state h₂ h₃ h1 fun e => hA 2 (by omega) (by linear_combination (norm := module) (-1 : ℤ) • e)
  have h3 := dbl_state h₂ h₃ h2 fun e => hA 3 (by omega) (by linear_combination (norm := module) (1 : ℤ) • e)
  have h4 := dbl_state h₂ h₃ h3 fun e => hA 4 (by omega) (by linear_combination (norm := module) (-1 : ℤ) • e)
  have h5 := dbl_state h₂ h₃ h4 fun e => hA 5 (by omega) (by linear_combination (norm := module) (1 : ℤ) • e)
  obtain ⟨X, N, Z, L, e5, h5⟩ := h5
  obtain ⟨X', N', Z', e6⟩ := ladder_double_last_3m3s.shape X N Z L
  have h6 := ladder_double_last_3m3s.correct h₂ h₃ h5 e6 fun e =>
    hA 6 (by omega) (by linear_combination (norm := module) (-1 : ℤ) • e)
  have r6 : (-2 : ℤ) • (-2 : ℤ) • (-2 : ℤ) • (-2 : ℤ) • (-2 : ℤ) • (-2 : ℤ) • A = 2 ^ 6 • A := by module
  rw [r6] at h6
  obtain ⟨X'', N'', Z'', L'', e7⟩ := ladder_add_10m3s.shape X' N' Z' x u half
  have h7 := ladder_add_10m3s.correct h₂ h₃ hh h6 hE e7 ok.ne ok.ne_neg
  refine ⟨X'', N'', Z'', L'', ?_, by rwa [neg_add']⟩
  have : ladder_double_4m4s.prog.eval^[5] s = [X, N, Z, L] := e5
  rw [window, this, e6]; exact e7

theorem bits_lt (h i : ℕ) : bits h i < 64 := Nat.mod_lt _ (by omega)

theorem jacN_sgn {x u : F} {E : Pt a b} (h : Rep.jacN E x u f) (s : Bool) :
    Rep.jacN (sgn s • E) x (if s then -u else u) f := by
  cases s
  · simpa [sgn] using h
  · obtain ⟨x', y, h, hf, rfl, rfl⟩ := h
    exact ⟨_, _, by simpa [sgn] using h.neg, hf, rfl, by simp⟩

theorem entry_ok {P : Pt a b} {T : List F} (hT : TableOk P T) (s : Bool) {w : ℕ} (hw : w < 64) :
    ∃ x u, entry T s w = [x, u] ∧ Rep.jacN (sgn s • (2 * (w : ℤ) - 63) • P) x u (T.getD 64 0) := by
  have hp : place w < 32 := by unfold place; split <;> omega
  have e : 2 * (w : ℤ) - 63 = sgn (decide (w < 32)) * (2 * (place w : ℤ) + 1) := by
    unfold place sgn
    by_cases h : w < 32
    · simp only [h, decide_true, show ¬ 32 ≤ w by omega, ite_true, ite_false]; omega
    · simp only [h, decide_false, show 32 ≤ w by omega, ite_true, Bool.false_eq_true, ite_false]; omega
  refine ⟨_, _, rfl, ?_⟩
  have := jacN_sgn (hT _ hp) (decide (w < 32) ^^ s)
  rwa [sgn_xor, mul_comm, mul_smul, smul_smul (sgn (decide _)), ← e] at this

end Steps

theorem bits_digit (K m i : ℕ) :
    oddDigit (K + 2 ^ (6 * (m + 1))) (6 * i) 6 = 2 * (bits (halved (6 * (m + 1)) K) i : ℤ) - 63 := by
  have : bitsAt (K + 2 ^ (6 * (m + 1))) (6 * i + 1) 6 = bits (halved (6 * (m + 1)) K) i := by
    rw [bitsAt, bits, halved, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul, pow_mul 2 6 i,
      show 6 * (m + 1) = (6 * m + 5) + 1 by omega, pow_succ 2 (6 * m + 5), Nat.add_sub_cancel]
    congr 2; omega
  rw [oddDigit_eq, this]; ring

theorem flipAt_eq (f : Bool) (j : ℕ) : flipAt f j = (f ^^ decide (j % 2 = 1)) := by
  induction j with
  | zero => simp [flipAt]
  | succ j ih =>
    rw [flipAt, ih]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h, Nat.succ_mod_two_eq_one_iff]

/-- STATUS: Portable `[k]P`, the ladder: from a table of the odd multiples of a finite point `P` and a safe odd scalar
`K` of `m + 1` digits it gives Jacobian coordinates of `±K P`. -/
theorem ladder_correct (C : Curve) {half : C.F} (hh : 2 * half = 1) {P : C.Point} (hP : P ≠ 0) {T : List C.F}
    (hT : TableOk P T) {m B K : ℕ} (s : Safe C.n 6 B K) (hn : C.n % 2 = 1) (h1 : B >>> 6 + 2 ^ 7 < C.n)
    (h2 : B + 2 ^ 7 < 3 * C.n) (hK : K < 2 ^ (6 * (m + 1))) (minus : Bool) :
    ∃ X Y Z, ladder half T m K minus = [X, Y, Z] ∧ Rep.jac (sgn minus • (K : ℤ) • P) X Y Z := by
  set f := flipStart m minus with hf
  set h := halved (6 * (m + 1)) K with hh'
  have key := s.loop (C.addOrderOf_eq hP) hn (by omega) h1 h2
    (fun i st A => IsState (T.getD 64 0) (sgn (flipAt f (m - i)) • A) st)
    (fun i => state half T h m f (m - i)) m
    (fun i hi A hs hA ok => by
      obtain ⟨x, u, e, hE⟩ := entry_ok hT (flipAt f (m - (i + 1))) (bits_lt h i)
      rw [← bits_digit, oddDigit_add_pow (by omega)] at hE
      have := window_state C.two_ne' C.three_ne' hh hs hE
        (fun j hj e => hA j hj (by
          rw [smul_comm] at e
          rw [← one_smul ℤ (2 ^ j • A), ← sgn_mul_self (flipAt f (m - (i + 1))), mul_smul, e, zsmul_zero]))
        (by rw [smul_comm]; exact ok.sgn_smul _)
      have e1 : m - i = m - (i + 1) + 1 := by omega
      have e2 : m - 1 - (m - (i + 1)) = i := by omega
      simp only [e1, state, e2, e, flipAt, sgn_not]
      convert this using 1; module)
    (by
      obtain ⟨x, u, e, hE⟩ := entry_ok hT f (bits_lt h m)
      rw [← bits_digit, show 6 * (m + 1) = 6 * m + 6 by omega,
        oddDigit_top (by rwa [show 6 * m + 6 = 6 * (m + 1) by omega]) (by omega)] at hE
      obtain ⟨L, eL⟩ := ladder_start_1m1s.shape x (T.getD 64 0)
      simp only [Nat.sub_self, state, e, flipAt]
      exact ⟨x, u, 1, L, congrArg (fun l => x :: u :: 1 :: l) eL,
        by rw [one_mul]; exact ladder_start_1m1s.correct C.two_ne' C.three_ne' hE eL⟩)
  obtain ⟨X, N, Z, L, e, hs⟩ := key
  have : flipAt f (m - 0) = minus := by
    rw [flipAt_eq, hf, flipStart, Nat.sub_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
  rw [this] at hs
  obtain ⟨Y, Z', e'⟩ := ladder_end_1m.shape N Z (T.getD 64 0) half
  obtain ⟨x, y, a1, a2, a3, a4, -⟩ := hs
  refine ⟨X, Y, Z', ?_, ladder_end_1m.correct C.two_ne' C.three_ne' hh ⟨x, y, a1, a2, a3, a4⟩ e'⟩
  rw [Nat.sub_zero] at e
  rw [ladder, finish, e]; exact congrArg (X :: ·) e'

end NistP.Models.Portable
