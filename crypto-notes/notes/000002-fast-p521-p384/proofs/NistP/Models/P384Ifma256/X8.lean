import NistP.Models.Common.FiveHigh
import NistP.Formulas.Shipped.Odd31ListedProducts
import NistP.Formulas.Shipped.Window32WithSquare
import NistP.Formulas.Shipped.LadderStart1m1s
import NistP.Formulas.Shipped.AffineFromScaledInverse

/-!
# P-384 with IFMA on 256-bit registers: eight `[k] P` at once

One scalar a lane; the model is that of one lane, with the state `[X, N, Z, L, N^2]`. The results are affine;
the lanes share one inversion, which is right if no lane's denominator is zero. For the recoding and its sources see
`NistP.Scalar.Recode`, for the shared inversion `NistP.Field.Batch`.
-/
namespace NistP.Models.P384Ifma256.X8
open NistP.Formulas FiveHigh

section Model
variable {F : Type} [CommRing F]

/-- `[x, y]` from `X`, `N = 2 Y` and `Z`. The method puts the factor 4 on the square of the inverse; the values are the
same. -/
def affine (inv : F → F) (X N Z : F) : List F := affine_from_scaled_inverse.prog.eval [inv (2 * Z), 4 * X, 2 * N]

/-- The state after the digits `76` down to `76 - j`. -/
def ladder (T : List F) (k : ℕ) : ℕ → List F
  | 0 =>
    let e := digitEntry T k 76 false
    e ++ 1 :: ladder_start_1m1s.prog.eval [e.getD 0 0, T.getD 32 0] ++ [e.getD 1 0 ^ 2]
  | j + 1 => window_32_with_square.prog.eval (ladder T k j ++ digitEntry T k (75 - j) true)

/-- The denominator of a lane; the lane gets the inverse of twice this. -/
def mulZ (k : ℕ) (x y : F) : F :=
  let T := odd_31_listed_products.prog.eval [x, y]
  (ladder T k 76).getD 2 0 * T.getD 32 0

/-- `[k] (x, y)` in one lane. -/
def laneMul (inv : F → F) (k : ℕ) (x y : F) : List F :=
  let T := odd_31_listed_products.prog.eval [x, y]
  let s := ladder T k 76
  let r := affine inv (s.getD 0 0) (s.getD 1 0) (s.getD 2 0 * T.getD 32 0)
  [r.getD 0 0, if (makeOddHigh params384.n k).2 then -r.getD 1 0 else r.getD 1 0]

end Model

variable {inv : P384.F → P384.F}

theorem affine_of {P : P384.Point} {X N Z : P384.F} (hi : inv (2 * Z) * (2 * Z) = 1) (h : Rep.jacN P X N Z) :
    ∃ x y, affine inv X N Z = [x, y] ∧ IsAff P x y := by
  obtain ⟨x, y, ε⟩ := affine_from_scaled_inverse.shape (inv (2 * Z)) (4 * X) (2 * N)
  obtain ⟨_, _, a, rfl, rfl⟩ := affine_from_scaled_inverse.correct two_ne384 three_ne384 h rfl rfl hi ε
  exact ⟨_, _, ε, a⟩

/-- STATUS: P-384, IFMA on 256-bit registers, eight at once: for every point `P = (x, y)` of the curve and `1 ≤ k < n`, the
denominator of a lane of the variable-base model is not zero, and if `inv` inverts twice the denominator, the lane gives
the affine coordinates of `[k] P`. This is what an inversion shared among the lanes needs. -/
theorem laneMul_shared {P : P384.Point} {x y : P384.F} (hP : IsAff P x y) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    mulZ k x y ≠ 0 ∧ (inv (2 * mulZ k x y) * (2 * mulZ k x y) = 1 →
      ∃ x' y', laneMul inv k x y = [x', y'] ∧ IsAff (k • P) x' y') := by
  obtain ⟨x1, u1, x3, u3, x5, u5, x7, u7, x9, u9, x11, u11, x13, u13, x15, u15, x17, u17, x19, u19, x21, u21, x23, u23, x25, u25, x27, u27, x29, u29, x31, u31, F, e⟩ := odd_31_listed_products.shape x y
  have nz := fun m h0 h => P384.small_smul_ne hP.ne_zero (m := m) h0 h
  have hT := tableOk_of_list (odd_31_listed_products.correct two_ne384 three_ne384 ⟨_, _, hP, rfl, rfl⟩ e
    (nz 24 (by norm_num) (by norm_num)) (nz 5 (by norm_num) (by norm_num)) (nz 7 (by norm_num) (by norm_num)) (nz 9 (by norm_num) (by norm_num)) (nz 11 (by norm_num) (by norm_num)) (nz 13 (by norm_num) (by norm_num)) (nz 15 (by norm_num) (by norm_num)) (nz 17 (by norm_num) (by norm_num)) (nz 19 (by norm_num) (by norm_num)) (nz 21 (by norm_num) (by norm_num)) (nz 23 (by norm_num) (by norm_num)) (nz 25 (by norm_num) (by norm_num)) (nz 27 (by norm_num) (by norm_num)) (nz 29 (by norm_num) (by norm_num)) (nz 31 (by norm_num) (by norm_num)))
  rw [← e] at hT
  rw [laneMul, mulZ]
  generalize odd_31_listed_products.prog.eval [x, y] = T at *
  have hf := (hT 0 (by omega)).over.2
  obtain ⟨X, N, Z, L, es, x', y', h, hZ, hX, hN, -⟩ := FiveHigh.ladder hP.ne_zero hT hf h0 hk
    (fun A s => ∃ X N Z L, s = [X, N, Z, L, N ^ 2] ∧ Rep.jacL A X N Z L) (ladder T k)
    (fun A u v er h => by
      obtain ⟨L, ε⟩ := ladder_start_1m1s.shape u (T.getD 32 0)
      have := ladder_start_1m1s.correct two_ne384 three_ne384 h ε
      rw [← one_mul (T.getD 32 0)] at this
      refine ⟨u, v, 1, L, ?_, (jacL_frameHom_iff hf).2 this⟩
      simp only [ladder, er]
      rw [show [u, v].getD 0 0 = u from rfl, ε]; rfl)
    (fun j _ A E u v ⟨X, N, Z, L, es, h⟩ er hE n₀ n₁ n₂ => by
      obtain ⟨X', N', Z', L', g, ε⟩ := window_32_with_square.shape X N Z L (N ^ 2) u v
      obtain ⟨this, rfl⟩ := window_32_with_square.correct two_ne384 three_ne384 h hE rfl ε n₀ n₁ n₂
      exact ⟨X', N', Z', L', by rw [ladder, es, er]; exact ε, this⟩)
  have j := (jacN_frameHom_iff hf).1 ⟨x', y', h, hZ, hX, hN⟩
  rw [es]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  refine ⟨j.over.2, fun hi => ?_⟩
  obtain ⟨u, v, ea, a⟩ := affine_of hi j
  refine ⟨_, _, rfl, ?_⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, ea]
  exact sign_spec hP.ne_zero h0 hk a

/-- STATUS: P-384, IFMA on 256-bit registers, eight at once: if `inv` inverts every non-zero element, a lane of the
variable-base model gives the affine coordinates of `[k] P`, for every point `P = (x, y)` of the curve and
`1 ≤ k < n`. -/
theorem laneMul_correct (hi : ∀ a ≠ 0, inv a * a = 1) {P : P384.Point} {x y : P384.F} (hP : IsAff P x y) {k : ℕ}
    (h0 : 0 < k) (hk : k < P384.n) : ∃ x' y', laneMul inv k x y = [x', y'] ∧ IsAff (k • P) x' y' :=
  (laneMul_shared hP h0 hk).2 (hi _ (mul_ne_zero two_ne384 (laneMul_shared (inv := inv) hP h0 hk).1))

end NistP.Models.P384Ifma256.X8
