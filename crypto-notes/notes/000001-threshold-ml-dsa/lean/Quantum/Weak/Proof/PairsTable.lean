import Quantum.Weak.Proof.PairsLast
/-! # The bounds on one table, for two passes and for no test -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M M_op M_shift)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) (hit stop : σ → Q → Prop)

theorem M_sub_self (u : S.Basis → ℂ) : M (u - u) = 0 := by simp [M, mass]
theorem ofReal_mul3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (x * y * z) = .ofReal x * .ofReal y * .ofReal z := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hx]

/-- Two passes on one table: the event at w, with the finds at both passes, against the event at w'. -/
theorem pair_table {w w' τ lam : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (hw' : 0 ≤ w') (hw1' : w' < 1) (hτ : 0 < τ) (hl : 0 < lam)
    {φ : Verdict β → ℝ≥0∞} (hφ : ∀ v, φ v ≤ 1) (h0 : φ (.found true) = 0)
    {t : Tree S Q R α} {c ok q d n} (ht : t.Caps c ok q d n) (u s e) :
    fm E val (weak h fin hit stop w t s) φ u e + .ofReal (1 + 1 / τ) * fm E val (weak h fin hit stop w t s) (isFound true) u e +
        .ofReal (1 + 1 / τ) * fm E val (weak h fin hit stop w' t s) (isFound true) u e ≤
      .ofReal (1 + τ) * fm E val (weak h fin hit stop w' t s) φ u e +
        .ofReal ((1 + 1 / τ) * ((1 - w * w') * (lam / (1 - w ^ 2)))) * fm E val (weak h fin hit stop w t s) (isFound true) u e +
        .ofReal ((1 + 1 / τ) * ((1 - w * w') * (1 / (lam * (1 - w' ^ 2))))) * fm E val (weak h fin hit stop w' t s) (isFound true) u e := by
  have a2 : 0 < 1 - w ^ 2 := by nlinarith
  have b2 : 0 < 1 - w' ^ 2 := by nlinarith
  have c0 : 0 < 1 - w * w' := by nlinarith
  have m := mink E val h fin hit stop (w := w) (w' := w') hτ hφ h0 t s u u e
  have iv := pair_inv E val h hit stop hw hw1.le hw' hw1'.le hl ht s u u e
  rw [M_sub_self, zero_add] at iv
  rw [fm_found E val h fin (by nlinarith) hit stop, fm_found E val h fin (by nlinarith) hit stop]
  set W := wt E val h hit (fun s x => hit s x ∨ stop s x) w t u s e
  set W' := wt E val h hit (fun s x => hit s x ∨ stop s x) w' t u s e
  set D := dd E val h hit stop w w' t s u u e
  set K := ENNReal.ofReal (1 + 1 / τ)
  have e1 : .ofReal ((1 + 1 / τ) * ((1 - w * w') * (lam / (1 - w ^ 2)))) * (.ofReal (1 - w ^ 2) * W) =
      K * (.ofReal (1 - w * w') * (.ofReal lam * W)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show (1 + 1 / τ) * ((1 - w * w') * (lam / (1 - w ^ 2))) * (1 - w ^ 2) = (1 + 1 / τ) * (1 - w * w') * lam by field_simp,
      ofReal_mul3 (by positivity) c0.le hl.le]; ring
  have e2 : .ofReal ((1 + 1 / τ) * ((1 - w * w') * (1 / (lam * (1 - w' ^ 2))))) * (.ofReal (1 - w' ^ 2) * W') =
      K * (.ofReal (1 - w * w') * (.ofReal (1 / lam) * W')) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show (1 + 1 / τ) * ((1 - w * w') * (1 / (lam * (1 - w' ^ 2)))) * (1 - w' ^ 2) = (1 + 1 / τ) * (1 - w * w') * (1 / lam) by
        field_simp,
      ofReal_mul3 (by positivity) c0.le (by positivity)]; ring
  rw [add_assoc (ENNReal.ofReal (1 + τ) * _), e1, e2]
  calc fm E val (weak h fin hit stop w t s) φ u e + K * (.ofReal (1 - w ^ 2) * W) + K * (.ofReal (1 - w' ^ 2) * W')
      ≤ (.ofReal (1 + τ) * fm E val (weak h fin hit stop w' t s) φ u e + K * D) + K * (.ofReal (1 - w ^ 2) * W) +
          K * (.ofReal (1 - w' ^ 2) * W') := by gcongr
    _ = .ofReal (1 + τ) * fm E val (weak h fin hit stop w' t s) φ u e +
          K * (D + .ofReal (1 - w ^ 2) * W + .ofReal (1 - w' ^ 2) * W') := by ring
    _ ≤ .ofReal (1 + τ) * fm E val (weak h fin hit stop w' t s) φ u e +
          K * (.ofReal (1 - w * w') * (.ofReal lam * W + .ofReal (1 / lam) * W')) := by gcongr
    _ = _ := by ring

/-- No test against the pass w on one table, both ways, for each β above the depth. -/
theorem last_table {w τ b : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (hτ : 0 < τ) {t : Tree S Q R α} {c ok q d n} (ht : t.Caps c ok q d n)
    (hb : (d : ℝ) < b) {φ : Verdict β → ℝ≥0∞} (hφ : ∀ v, φ v ≤ 1) (h0 : φ (.found true) = 0)
    (u s e) (back : Bool) :
    fm E val (weak h fin hit stop (if back then w else 1) t s) φ u e ≤
      .ofReal (1 + τ) * fm E val (weak h fin hit stop (if back then 1 else w) t s) φ u e +
        .ofReal ((1 + 1 / τ) * (b * ((1 - w) ^ 2 / (1 - w ^ 2)))) * fm E val (weak h fin hit stop w t s) (isFound true) u e := by
  have a2 : 0 < 1 - w ^ 2 := by nlinarith
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have b0 : 0 < b := by linarith
  have hbd : 0 < b - d := by linarith
  have li := last_inv E val h hit stop hw hw1.le b0 ht (a := b / (b - d)) (by positivity)
    (le_of_eq (by rw [one_div_div]; field_simp; ring)) s u u e
  rw [M_sub_self, mul_zero, zero_add] at li
  have m := mink E val h fin hit stop (w := if back then w else 1) (w' := if back then 1 else w) hτ hφ h0 t s u u e
  have dsame : dd E val h hit stop (if back then w else 1) (if back then 1 else w) t s u u e = dd E val h hit stop 1 w t s u u e := by
    cases back
    · rfl
    · exact dd_symm E val h hit stop w 1 t s u u e
  rw [dsame] at m
  rw [fm_found E val h fin (by nlinarith) hit stop]
  have e : .ofReal ((1 + 1 / τ) * (b * ((1 - w) ^ 2 / (1 - w ^ 2)))) * (.ofReal (1 - w ^ 2) *
      wt E val h hit (fun s x => hit s x ∨ stop s x) w t u s e) =
      .ofReal (1 + 1 / τ) * (.ofReal (b * (1 - w) ^ 2) * wt E val h hit (fun s x => hit s x ∨ stop s x) w t u s e) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show (1 + 1 / τ) * (b * ((1 - w) ^ 2 / (1 - w ^ 2))) * (1 - w ^ 2) = (1 + 1 / τ) * (b * (1 - w) ^ 2) by field_simp,
      ENNReal.ofReal_mul (by positivity)]; ring
  rw [e]
  exact m.trans (by gcongr)
end Quantum.Weak
