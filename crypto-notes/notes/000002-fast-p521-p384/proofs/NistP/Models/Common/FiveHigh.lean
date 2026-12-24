import NistP.Models.Common.Chars
import NistP.Models.Common.Frame
import NistP.Scalar.WindowSchemes

/-!
# P-384: ladders of five-bit windows over `k + n` or `2 n - k`

What the models of eight `[k] P` at once share: the digits, the entries of a table of pairs `(x, 2 y)`, and the
induction over the windows `R ↦ 32 R - E`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.FiveHigh

/-- The odd one of `k + n` and `2 n - k`, with bit 385 set. -/
def high (k : Nat) : Nat := (makeOddHigh params384.n k).1 + 2 ^ 385

/-- The entry `[x, ± 2 y]` of digit `i`, negated if `flip` is set. -/
def digitEntry {F : Type} [CommRing F] (T : List F) (k i : ℕ) (flip : Bool) : List F :=
  let j := oddIndex (high k) (5 * i) 5
  [T.getD (2 * j) 0, if oddNeg (high k) (5 * i) 5 ^^ flip then -T.getD (2 * j + 1) 0 else T.getD (2 * j + 1) 0]

/-- `T` holds the odd multiples up to `31 P` over its element 32. -/
def TableOk (P : P384.Point) (T : List P384.F) : Prop :=
  ∀ i : ℕ, i < 16 → Rep.jacN ((2 * (i : ℤ) + 1) • P) (T.getD (2 * i) 0) (T.getD (2 * i + 1) 0) (T.getD 32 0)

theorem tableOk_of_list {P : P384.Point} {x1 u1 x3 u3 x5 u5 x7 u7 x9 u9 x11 u11 x13 u13 x15 u15 x17 u17 x19 u19 x21 u21 x23 u23 x25 u25 x27 u27 x29 u29 x31 u31 F : P384.F}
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
      Rep.jacN ((31 : ℤ) • P) x31 u31 F) :
    TableOk P [x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15, x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31, F] := by
  obtain ⟨h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25, h27, h29, h31⟩ := h
  intro i hi
  interval_cases i
  · simpa using h1
  all_goals assumption

theorem ladder {P : P384.Point} (hP : P ≠ 0) {T : List P384.F} (hT : TableOk P T) (hf : T.getD 32 0 ≠ 0) {k : ℕ}
    (h0 : 0 < k) (hk : k < P384.n) {σ : Type} (St : Pt _ _ → σ → Prop) (st : ℕ → σ)
    (start : ∀ A u v, digitEntry T k 76 false = [u, v] → Rep.jacN A u v (T.getD 32 0) → St (frameHom hf A) (st 0))
    (step : ∀ j < 76, ∀ A E u v, St A (st j) → digitEntry T k (75 - j) true = [u, v] → Rep.affN E u v →
      (32 : ℤ) • A ≠ 0 → (32 : ℤ) • A ≠ E → (32 : ℤ) • A ≠ -E → St ((32 : ℤ) • A - E) (st (j + 1))) :
    St (frameHom hf (((makeOddHigh params384.n k).1 : ℤ) • P)) (st 76) := by
  have row : ∀ i s, ∃ u v, digitEntry T k i s = [u, v] ∧
      Rep.jacN (sgn s • oddDigit (high k) (5 * i) 5 • P) u v (T.getD 32 0) := fun i s => by
    obtain ⟨d, lt⟩ := oddDigit_index (high k) (5 * i) (w := 5) (by omega)
    refine ⟨_, _, rfl, ?_⟩
    have := hT _ lt
    have ng := this.over.1.neg.jacN hf
    rw [d]
    cases oddNeg (high k) (5 * i) 5 <;> cases s <;> simpa [sgn, -neg_add_rev]
  have safe := p384FiveHigh.safe k h0 hk
  rw [map_zsmul]
  refine safe.loop (P := frameHom hf P) (by rw [addOrderOf_frameHom, P384.addOrderOf_eq hP]; rfl)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (fun _ s A => St A s)
    (fun i => st (76 - i)) 76 (fun i hi A h hA ok => ?_) ?_
  · obtain ⟨u, v, er, hE⟩ := row i true
    rw [high, oddDigit_add_pow (by omega), show sgn true = -1 from rfl, neg_one_zsmul] at hE
    have hE' := affN_frameHom hE
    rw [map_neg, map_zsmul] at hE'
    have e32 : (32 : ℤ) • A = 2 ^ 5 • A := by module
    have := step (76 - (i + 1)) (by omega) A _ u v h (by rwa [show 75 - (76 - (i + 1)) = i by omega]) hE'
      (e32 ▸ hA 5 le_rfl) (e32 ▸ ok.ne_neg) (by rw [neg_neg]; exact e32 ▸ ok.ne)
    rwa [sub_neg_eq_add, e32, show 76 - (i + 1) + 1 = 76 - i by omega] at this
  · obtain ⟨u, v, er, hE⟩ := row 76 false
    have top : oddDigit (high k) (5 * 76) 5 = _ := oddDigit_top (p := 5 * 76) (w := 5)
      (lt_of_le_of_lt safe.le (by decide +kernel)) (by omega)
    rw [top, show sgn false = 1 from rfl, one_smul] at hE
    have := start _ u v er hE
    rwa [map_zsmul] at this

/-- The sign at the end. -/
theorem sign_spec {P : P384.Point} (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) {x y : P384.F}
    (h : IsAff (((makeOddHigh params384.n k).1 : ℤ) • P) x y) :
    IsAff (k • P) x (if (makeOddHigh params384.n k).2 then -y else y) := by
  rw [← smul_of_choice (P384.addOrderOf_eq hP) (p384FiveHigh.congr k h0 hk)]
  change IsAff (sgn (makeOddHigh params384.n k).2 • ((makeOddHigh params384.n k).1 : ℤ) • P) _ _
  cases (makeOddHigh params384.n k).2
  · simpa [sgn] using h
  · simpa [sgn] using h.neg

end NistP.Models.FiveHigh
