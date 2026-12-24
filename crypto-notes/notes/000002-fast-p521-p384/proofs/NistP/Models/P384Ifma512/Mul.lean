import NistP.Models.P384Ifma512.MulLanes
import NistP.Spec.P384

/-!
# P-384, 512-bit IFMA: the model of `[k]P` is right
-/
namespace NistP.Models.P384Ifma512
open NistP.Formulas

section Field
variable {F : Type} [Field F] [DecidableEq F] {a b : F}
variable (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0)
variable {n : ℕ} {P : Pt a b} (hP : addOrderOf P = n) (hn : n % 2 = 1)
include h₂ h₃ hP hn

omit hP hn h₂ h₃ in
theorem jac_cneg {A : Pt a b} {x y z : F} (h : Rep.jac A x y z) (s : Bool) :
    Rep.jac (sgn s • A) x (cneg s y) z := by
  obtain ⟨x, y, h, hz, rfl, rfl⟩ := h
  cases s
  · exact ⟨x, y, by simpa [sgn] using h, hz, rfl, rfl⟩
  · exact ⟨x, -y, by simpa [sgn] using h.neg, hz, rfl, by simp [cneg]⟩

omit hP hn h₂ h₃ in
theorem triple_cneg {A : Pt a b} {x y z : F} (h : Rep.jacTriple18 A x y z) (s : Bool) :
    Rep.jacTriple18 (sgn s • A) x (cneg s y) z := by
  obtain ⟨x, y, h, hz, rfl, rfl⟩ := h
  cases s
  · exact ⟨x, y, by simpa [sgn] using h, hz, rfl, rfl⟩
  · exact ⟨x, -y, by simpa [sgn] using h.neg, hz, rfl, by simp [cneg]⟩

omit hn in
/-- STATUS: If the tables are right, the round of additions gives the point of every window (negated at odd
places) and of the short window, as `(3 x, 18 y)` at the scale `6 q`. -/
theorem entries_ok (big : 4096 < n) {t u : List F} (ht : TableOk P t) (K : ℕ)
    (hu : u = slopes_38_sums_lanes.prog.eval (slopesIn t K)) :
    u.getD 41 0 = u.getD 40 0 ^ 2 ∧
    (∀ w < 38, Rep.jacTriple18 ((sgn (decide (w % 2 = 1)) * oddDigit (K + 2 ^ 384) (pos w) 10) • P)
      (entry t u K w).1 (entry t u K w).2 (6 * u.getD 40 0)) ∧
    Rep.jacTriple18 ((sgn true * oddDigit K 370 4) • P) (shortEntry t u K).1 (shortEntry t u K).2
      (6 * u.getD 40 0) := by
  have il := fun w => oddDigit_index (K + 2 ^ 384) (pos w) (w := 5) (by decide)
  have ih := fun w => oddDigit_index (K + 2 ^ 384) (pos w + 5) (w := 5) (by decide)
  have hL := fun w => (ht (lo K w) (il w).2).1
  have hH := fun w => jac_cneg (ht (hi K w) (ih w).2).2 (differ K w)
  have ok : ∀ w, AddOk ((2 * lo K w + 1 : ℤ) • P) (sgn (differ K w) • (32 * (2 * hi K w + 1) : ℤ) • P) := by
    intro w
    have b1 : lo K w < 16 := (il w).2
    have b2 : hi K w < 16 := (ih w).2
    have := (merge_ok (n := n) (w₁ := 5) (w₂ := 5) (a := 2 * hi K w + 1) (b := 2 * lo K w + 1) (by omega) (by omega)
      (by rw [abs_lt]; omega) (by rw [abs_lt]; omega) (by omega)).symm.sgn_mul false (differ K w)
    rw [smul_smul, ← addOkZ_iff hP]
    simpa [sgn] using this
  have hx := fun w => (Over.sub_ne_zero_iff (hL w).over.2 (hH w).over.1 (hL w).over.1).2
    ⟨sub_ne_zero.2 (ok w).symm.ne, (ok w).symm.add_ne⟩
  obtain ⟨m, m0, e2, e3, eq, eqq, es⟩ := slopes_ok h₂ h₃ _ _ _ _ _ (fun w _ => hx w) hu
  have ef : 6 * u.getD 40 0 = 6 * t.getD 64 0 * m := by rw [eq]; ring
  refine ⟨eqq, fun w hw => ?_, ?_⟩
  · obtain ⟨X, Y, e⟩ := sum_from_slope_tripled_1m1s.shape (u.getD w 0) (t.getD (lo K w) 0 * u.getD 38 0)
      (t.getD (16 + hi K w) 0 * u.getD 38 0) (t.getD (32 + lo K w) 0 * u.getD 39 0)
    have := triple_cneg (sum_from_slope_tripled_1m1s.correct h₂ h₃ (hL w) (hH w) (div_ne_zero m0 (hx w))
      (div_mul_cancel₀ _ (hx w)).symm
      (by rw [div_mul_eq_mul_div, eq_div_iff (hx w)]; exact es w hw)
      (by rw [e2]; ring) (by rw [e2]; ring) (by rw [e3]; ring) e (ok w).ne (ok w).ne_neg) (sign K w)
    rw [smul_smul, ← add_smul, smul_smul] at this
    rw [ef]
    simp only [entry, e, List.getD_cons_zero, List.getD_cons_succ]
    convert this using 2
    rw [show 10 = 5 + 5 from rfl, oddDigit_merge, (il w).1, (ih w).1, sign, differ, sgn_xor, sgn_xor]
    have := sgn_mul_self (oddNeg (K + 2 ^ 384) (pos w) 5)
    simp only [lo, hi]
    linear_combination (-32 * sgn (decide (w % 2 = 1)) * sgn (oddNeg (K + 2 ^ 384) (pos w + 5) 5) *
      (2 * (oddIndex (K + 2 ^ 384) (pos w + 5) 5 : ℤ) + 1)) * this
  · have i := oddDigit_index K 370 (w := 4) (by decide)
    obtain ⟨x, y, h, hz, e1, e4⟩ := (ht (short K) (lt_trans i.2 (by decide))).1
    have : Rep.jacTriple18 ((2 * short K + 1 : ℤ) • P) (t.getD (short K) 0 * u.getD 38 0)
        (t.getD (32 + short K) 0 * u.getD 39 0) (6 * t.getD 64 0 * m) :=
      ⟨x, y, h, mul_ne_zero hz m0, by rw [e1, e2]; ring, by rw [e4, e3]; ring⟩
    have := triple_cneg this (shortSign K)
    rw [smul_smul] at this
    rw [ef]
    simp only [shortEntry]
    convert this using 2
    rw [i.1, shortSign, sgn_not, short, show sgn true = -1 from rfl]; ring

omit hP hn h₂ [DecidableEq F] in
theorem start_holds (ha : a = -3) {A : Pt a b} {e : F × F} {q qq : F} (h : Rep.jacTriple18 A e.1 e.2 (6 * q))
    (hq : qq = q ^ 2) : Holds A (6 * q) (start e qq) := by
  obtain ⟨x, y, h, hz, e1, e2⟩ := h
  exact ⟨x, y, h, mul_ne_zero h₃ hz, by simp only [start, e1]; ring, by simp only [start, e2]; ring,
    by simp only [start, e1, hq, ha]; ring⟩

omit hP hn in
theorem result_jac {A : Pt a b} {q : F} {s : St F} (h : Holds (-A) (6 * q) s) (minus : Bool) :
    Rep.jac (sgn minus • A) (result s q minus).1 (result s q minus).2.1 (result s q minus).2.2 := by
  obtain ⟨x, y, h, hz, e1, e2, -⟩ := h
  have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by norm_num]; exact mul_ne_zero h₂ h₃
  have hz' := mul_ne_zero h6 hz
  cases minus
  · exact ⟨x, -y, by simpa [sgn] using h.neg, fun e => hz' (by
      have e : 36 * -q * s.Z = 0 := e
      linear_combination -e),
      by simp [result, cneg, e1]; ring, by simp [result, cneg, e2]; ring⟩
  · exact ⟨x, y, by simpa [sgn] using h, fun e => hz' (by
      have e : 36 * q * s.Z = 0 := e
      linear_combination e),
      by simp [result, cneg, e1]; ring, by simp [result, cneg, e2]; ring⟩

end Field

theorem two_ne : (2 : P384.F) ≠ 0 := by
  rw [show (2 : P384.F) = (2 : ℕ) from rfl, ne_eq, ZMod.natCast_eq_zero_iff]; decide +kernel
theorem three_ne : (3 : P384.F) ≠ 0 := by
  rw [show (3 : P384.F) = (3 : ℕ) from rfl, ne_eq, ZMod.natCast_eq_zero_iff]; decide +kernel

/-- STATUS: P-384, 512-bit IFMA, relational form: if `t` and `u` are the results of the two programs in lanes and the
states `st` follow the windows, then for `1 ≤ k < n` and a point `P = (x, y)` the result is `[k]P` in Jacobian
coordinates with `Z ≠ 0`. -/
theorem mul_rel {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) {P : P384.Point} {x y : P384.F} (hP : IsAff P x y)
    {K : ℕ} {minus : Bool} (hK : makeOdd params384.n k = (K, minus)) {t u : List P384.F}
    (ht : t = odd_multiples_two_tables_lanes.prog.eval (chainIn (rows x y)))
    (hu : u = slopes_38_sums_lanes.prog.eval (slopesIn t K)) (st : ℕ → St P384.F)
    (s0 : st 0 = add (dbl^[4] (start (entry t u K 37) (u.getD 41 0))) (shortEntry t u K))
    (ss : ∀ j < 37, st (j + 1) = add (dbl^[10] (st j)) (entry t u K (36 - j))) :
    let r := result (st 37) (u.getD 40 0) minus
    Rep.jac (k • P) r.1 r.2.1 r.2.2 := by
  have o := P384.addOrderOf_eq hP.ne_zero
  have hn : P384.n % 2 = 1 := by decide +kernel
  have big : 4096 < P384.n := by decide +kernel
  have sf := safe_makeOdd (w := 10) hn (by decide) h0 hk (by decide +kernel)
  have cg := (makeOdd_spec hn hk).2.2.2
  change makeOdd P384.n k = _ at hK
  rw [hK] at sf cg
  have lt : K < 2 ^ 384 := lt_of_le_of_lt sf.le (by decide +kernel)
  have win := fun p v => sf.window (W := 10) (p := p) (v := v) hn (by decide) le_rfl (by decide +kernel)
    (by decide +kernel)
  obtain ⟨eq, he, hs⟩ := entries_ok two_ne three_ne o big (ht ▸ table_ok two_ne three_ne o hn rfl big hP) K hu
  have top := start_holds three_ne rfl (he 37 (by decide)) eq
  rw [show pos 37 = 374 from rfl, oddDigit_top (p := 374) (w := 10) lt (by decide)] at top
  have inv : ∀ j ≤ 37, Holds ((sgn (decide (j % 2 = 1)) * oddPrefix K (10 * (37 - j))) • P) (6 * u.getD 40 0)
      (st j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have := Holds.window two_ne three_ne o hn 2 top hs (win 370 4 (by decide) (by decide) (by decide))
      rw [s0, oddPrefix_step K 370 4]; exact this
    | succ j ih =>
      intro hj
      have e := he (36 - j) (by omega)
      rw [show pos (36 - j) = 10 * (36 - j) from ite_eq_left (by omega), oddDigit_add_pow (by omega),
        show decide ((36 - j) % 2 = 1) = decide (j % 2 = 1) from decide_eq_decide.2 (by omega)] at e
      have i := ih (by omega)
      rw [show 10 * (37 - j) = 10 * (36 - j) + 10 by omega] at i
      have := Holds.window two_ne three_ne o hn 5 i e (win _ 10 (by decide) le_rfl (by omega))
      rw [ss j (by omega), show 37 - (j + 1) = 36 - j by omega, oddPrefix_step K _ 10,
        show decide ((j + 1) % 2 = 1) = !decide (j % 2 = 1) by
          rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [Nat.add_mod, h]]
      exact this
  have last := inv 37 le_rfl
  rw [show 10 * (37 - 37) = 0 from rfl, oddPrefix_zero sf.odd,
    show sgn (decide (37 % 2 = 1)) = -1 from rfl, neg_one_mul, neg_smul] at last
  have := result_jac two_ne three_ne last minus
  rwa [smul_of_choice (x := (K, minus)) o cg] at this

/-- STATUS: P-384, 512-bit IFMA: the variable-base model gives Jacobian coordinates of `[k]P` with `Z ≠ 0`, for every
`1 ≤ k < n` and every point `P = (x, y)` of the curve. -/
theorem coreMul_correct {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) {P : P384.Point} {x y : P384.F}
    (hP : IsAff P x y) : Rep.jac (k • P) (coreMul k x y).1 (coreMul k x y).2.1 (coreMul k x y).2.2 :=
  mul_rel h0 hk hP rfl rfl rfl (acc _ _ _) rfl fun _ _ => rfl

end NistP.Models.P384Ifma512
