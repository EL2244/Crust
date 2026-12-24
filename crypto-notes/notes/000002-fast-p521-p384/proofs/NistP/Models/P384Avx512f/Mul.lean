import NistP.Models.P384Avx512f.MulTables
import NistP.Models.Common.Frame
import NistP.Formulas.Shipped.WindowEndDouble
import NistP.Formulas.Shipped.WindowEndMinusDouble
import NistP.Scalar.CombData.P384Avx512fMul
import NistP.Scalar.WindowMul

/-!
# P-384 in eight lanes of double-precision floating point: `[k] P` is right
-/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Avx512f
open NistP.Formulas NistP.Sched

variable {P : P384.Point} {tbl : ℕ → List P384.F} {f : P384.F} {k : ℕ}

/-- The multiples of `P` that the tables of the schedule name. -/
noncomputable def multiples (P : P384.Point) (j i : ℕ) : P384.Point := (p384_avx512f_mul.tables.getD j default).entry i • P

private theorem entry_eq : ∀ j < 8, ∀ i < 8,
    (p384_avx512f_mul.tables.getD j default).entry i = (2 * (i : ℤ) + 1) * 2 ^ (48 * lanePoint (pointLane j)) := by decide +kernel

/-- The registers from `15 c` on look up and add column `c`. -/
def IsColumn (U : Schedule) (c : ℕ) : Prop :=
  (∀ j < 8, U.steps[15 * c + j]? = some (.look j (digitTop j c) (digitLow j c))) ∧ IsTree U (15 * c)

instance (U c) : Decidable (IsColumn U c) := by unfold IsColumn; infer_instance

private theorem column_spec (hT : TablesOk P tbl f) {U : Schedule} {c : ℕ} (hc : IsColumn U c)
    (hs : U.Safe (multiples P) (mulSigns k)) :
    ∃ x y z, column tbl k c = [x, y, z] ∧
      Rep.jac (U.reg (multiples P) (mulSigns k) (15 * c + 14)) x y (z * (4 * f)) := by
  obtain ⟨o, e⟩ := tree_spec hs hc.2
  have en : ∀ j < 8, Rep.jac (U.reg (multiples P) (mulSigns k) (15 * c + j)) _ _ f := fun j hj => by
    rw [Schedule.reg_look (hc.1 j hj)]
    refine pick_jac (tab := fun i => (nth (tbl (pointLane j)) (2 * i), nth (tbl (pointLane j)) (2 * i + 1)))
      fun i hi => ?_
    rw [multiples, entry_eq j hj i hi, mul_smul]
    exact hT _ (by unfold pointLane; omega) i hi
  have t' := o.top.ne_neg
  simp only [neg_add'] at t'
  rw [e, column]
  simp only [← add_assoc]
  split
  · obtain ⟨x, y, z, ε⟩ := column_8_one_lane.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have := column_8_one_lane.correct two_ne384 three_ne384 (en 0 (by omega)) (en 1 (by omega))
      (en 2 (by omega)) (en 3 (by omega)) (en 4 (by omega)) (en 5 (by omega)) (en 6 (by omega)) (en 7 (by omega))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε o.o01.ne o.o01.ne_neg o.o23.ne o.o23.ne_neg
      o.o45.ne o.o45.ne_neg o.o67.ne o.o67.ne_neg o.lo o.lo' o.hi o.hi' o.top.ne t'
    exact ⟨x, y, z, ε, by rwa [mul_comm (4 * f) z] at this⟩
  · obtain ⟨x, y, z, ε⟩ := column_8_two_lanes.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have := column_8_two_lanes.correct two_ne384 three_ne384 (en 0 (by omega)) (en 1 (by omega))
      (en 2 (by omega)) (en 3 (by omega)) (en 4 (by omega)) (en 5 (by omega)) (en 6 (by omega)) (en 7 (by omega))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε o.o01.ne o.o01.ne_neg o.o23.ne o.o23.ne_neg
      o.o45.ne o.o45.ne_neg o.o67.ne o.o67.ne_neg o.lo o.lo' o.hi o.hi' o.top.ne t'
    exact ⟨x, y, z, ε, by rwa [mul_comm (4 * f) z] at this⟩

private theorem tangent_spec {A : P384.Point} {x y z g : P384.F} (h : Rep.jac A x y (z * g)) :
    Rep.jacL A x (2 * y) (z * g) (tangent g [x, y, z]) := by
  obtain ⟨L, ε⟩ := tangent_over_frame.shape x z g
  rw [show tangent g [x, y, z] = L from congrArg (nth · 0) ε]
  exact tangent_over_frame.correct two_ne384 three_ne384 h ε

private theorem window_spec {a b : P384.F} {A B : Pt a b} {X N L H C x y z w zz : P384.F}
    (hA : Rep.jacL A X N (H * C) L) (hB : Rep.jac B x y z) (hz : zz = 2 * z * w) (n : (16 : ℤ) • A ≠ 0)
    (o : AddOk ((16 : ℤ) • A) B) :
    ∃ X' N' L' H' C', window [X, N, L, H, C] zz [x, y, z] = [X', N', L', H', C' * w] ∧
      Rep.jacL ((16 : ℤ) • A + B) X' N' (H' * C') L' := by
  have e : (4 : ℤ) • (4 : ℤ) • A = (16 : ℤ) • A := by module
  obtain ⟨X₁, N₁, L₁, Z₁, ε₁⟩ := double_twice_open.shape X N L H C
  have h₁ := double_twice_open.correct two_ne384 three_ne384 hA ε₁ fun h => n (by rw [← e, h, zsmul_zero])
  obtain ⟨X₂, N₂, Z₂, ε₂⟩ := double_twice_last.shape X₁ N₁ L₁ Z₁
  have h₂ := double_twice_last.correct two_ne384 three_ne384 h₁ ε₂ (e ▸ n)
  rw [e] at h₂
  obtain ⟨X', N', L', H', C', ε₃⟩ := add_tangent_open.shape X₂ N₂ Z₂ zz (2 * y) z x
  obtain ⟨h₃, rfl⟩ := add_tangent_open.correct two_ne384 three_ne384 h₂ (hB.over.1.jacN hB.over.2) hz ε₃ o.ne o.ne_neg
  refine ⟨_, _, _, _, _, ?_, h₃⟩
  rw [window, ε₁, ε₂, twice_eq]; exact ε₃

private theorem steps_columns : ∀ c < 12, IsColumn p384_avx512f_mul c := by decide +kernel

private theorem steps_window : ∀ i < 11, (∀ u < 4, p384_avx512f_mul.steps[179 + 5 * i + u + 1]? = some (.dbl (179 + 5 * i + u))) ∧
    p384_avx512f_mul.steps[179 + 5 * i + 5]? = some (.add (179 + 5 * i + 4) (15 * (10 - i) + 14)) := by decide +kernel

private theorem horner_spec (hT : TablesOk P tbl f) (hs : p384_avx512f_mul.Safe (multiples P) (mulSigns k)) :
    ∃ X N L H C, horner (column tbl k) (4 * f) 11 = [X, N, L, H, C] ∧
      Rep.jacN (p384_avx512f_mul.reg (multiples P) (mulSigns k) 234) X N (H * C) := by
  obtain ⟨x, y, z, e, h⟩ := column_spec hT (steps_columns 11 (by omega)) hs
  have hg : 4 * f ≠ 0 := right_ne_zero_of_mul h.over.2
  have all : ∀ i ≤ 11, ∃ X N L H C, horner (column tbl k) (4 * f) i = [X, N, L, H, C * if i = 11 then 4 * f else 1] ∧
      Rep.jacL (frameHom hg (p384_avx512f_mul.reg (multiples P) (mulSigns k) (179 + 5 * i))) X N (H * C) L := by
    intro i
    induction i with
    | zero =>
      refine fun _ => ⟨x, 2 * y, tangent (4 * f) [x, y, z], 1, z, ?_, ?_⟩
      · simp only [horner, e, twice_eq, Int.cast_one]; simp [nth]
      · rw [one_mul]; exact (jacL_frameHom_iff hg).2 (tangent_spec h)
    | succ i ih =>
      intro hi
      obtain ⟨X, N, L, H, C, e, h⟩ := ih (by omega)
      obtain ⟨x, y, z, ec, hc⟩ := column_spec hT (steps_columns (10 - i) (by omega)) hs
      obtain ⟨d, a⟩ := steps_window i (by omega)
      obtain ⟨d0, -⟩ := Schedule.reg_dbl hs (d 0 (by omega)) (by omega)
      obtain ⟨d1, -⟩ := Schedule.reg_dbl hs (d 1 (by omega)) (by omega)
      obtain ⟨d2, -⟩ := Schedule.reg_dbl hs (d 2 (by omega)) (by omega)
      obtain ⟨d3, -⟩ := Schedule.reg_dbl hs (d 3 (by omega)) (by omega)
      obtain ⟨v, o⟩ := Schedule.reg_add hs a (by omega) (by omega)
      have e16 : p384_avx512f_mul.reg (multiples P) (mulSigns k) (179 + 5 * i + 4) =
          (16 : ℤ) • p384_avx512f_mul.reg (multiples P) (mulSigns k) (179 + 5 * i) := by
        simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at *
        rw [d3, d2, d1, d0]; module
      rw [e16] at v o
      have o' : AddOk ((16 : ℤ) • frameHom hg (p384_avx512f_mul.reg (multiples P) (mulSigns k) (179 + 5 * i)))
          (frameHom hg (p384_avx512f_mul.reg (multiples P) (mulSigns k) (15 * (10 - i) + 14))) := by
        rw [← map_zsmul]
        exact ⟨fun e => o.left_ne ((frameHom_eq_zero hg).1 e), fun e => o.right_ne ((frameHom_eq_zero hg).1 e),
          fun e => o.ne (frameHom_injective hg e), fun e => o.ne_neg (frameHom_injective hg (by rw [e, map_neg]))⟩
      obtain ⟨X', N', L', H', C', ew, hw⟩ := window_spec (w := if i + 1 = 11 then 4 * f else 1)
        (zz := if i = 10 then twice z * (4 * f) else twice z) h ((jac_frameHom_iff hg).2 hc)
        (by rw [twice_eq]; by_cases h10 : i = 10 <;> simp [h10]) o'.left_ne o'
      refine ⟨X', N', L', H', C', ?_, ?_⟩
      · rw [horner, e, ec, ite_eq_right (by omega), mul_one]; exact ew
      · rwa [show 179 + 5 * (i + 1) = 179 + 5 * i + 5 by omega, v, map_add, map_zsmul]
  obtain ⟨X, N, L, H, C, e, x', y', h, hZ, hX, hN, -⟩ := all 11 le_rfl
  refine ⟨_, _, _, _, _, e, ?_⟩
  rw [ite_eq_left rfl, ← mul_assoc]
  exact (jacN_frameHom_iff hg).1 ⟨x', y', h, hZ, hX, hN⟩

/-- The lowest column alone. -/
def lowest : Schedule := ⟨p384_avx512f_mul.tables, p384_avx512f_mul.steps.take 15, 14⟩

private theorem lowest_accepts : lowest.accepts params384.n ⟨(special + 2 ^ 384) >>> 1, (special + 2 ^ 384) >>> 1, 0⟩
    { α := 0, β := ((special : ℤ) - params384.n) / 2 } [] = true := by decide +kernel

/-- STATUS: P-384, eight lanes of doubles: from tables of the odd multiples of the points `2 ^ (48 j) P` at one scale, the
columns, Horner's rule and the selection for the one special scalar give Jacobian coordinates of `[k] P` with
`Z ≠ 0` for every `1 ≤ k < n`. -/
theorem fromTables_correct {half : P384.F} (hh : 2 * half = 1) (hP : P ≠ 0) (hT : TablesOk P tbl f) (h0 : 0 < k)
    (hk : k < P384.n) : ∃ X Y Z, fromTables half (4 * f) tbl k = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  obtain ⟨odd, -, -, cong⟩ := makeOdd_spec (n := params384.n) (by decide +kernel) hk
  rw [fromTables, finish]
  by_cases sp : (oddScalar k).1 = special
  · have hx : mulSigns k = (special + 2 ^ 384) >>> 1 := by rw [mulSigns, sp]
    obtain ⟨v, hs⟩ := Schedule.accepts_sound lowest_accepts (P384.addOrderOf_eq hP) (T := multiples P)
      (fun _ _ _ _ => rfl) hx.ge hx.le
    obtain ⟨x, y, z, e, h⟩ := column_spec (c := 0) hT (by decide +kernel) (hs List.not_mem_nil)
    have hA := tangent_spec h
    set A := lowest.reg (multiples P) (mulSigns k) (15 * 0 + 14)
    have e2 : (2 : ℤ) • A = ((oddScalar k).1 : ℤ) • P := by
      rw [show A = _ from v, smul_smul, sp]
      refine zsmul_congr (P384.addOrderOf_eq hP) ⟨-1, ?_⟩
      simp only [Goal.eval, zero_mul, zero_add, neg_zero, ite_self, add_zero]
      decide +kernel
    have n2 : (2 : ℤ) • A ≠ 0 := small_ne hA.choose_spec.choose_spec.1.ne_zero 2
    have ek := smul_of_choice (P384.addOrderOf_eq hP) cong
    rw [← ek, show (makeOdd params384.n k) = oddScalar k from rfl, ← e2, ite_eq_left sp, e]
    simp only [twice_eq, Int.cast_one]
    obtain ⟨X, Y, Z, ε⟩ := window_end_plain.shape (𝔽 := P384.F) _ _ _ _ _ _ half
    refine ⟨X, Y, Z, ε, ?_⟩
    cases hm : (oddScalar k).2 <;> rw [hm] at ε
    · simpa [sgn] using window_end_double.correct two_ne384 three_ne384 hh hA rfl rfl
        (by change 2 * y * (2 * y) * x = _; ring) rfl rfl
        (by change -(2 * y * (2 * y) * (2 * y * (2 * y))) = _; ring) ε n2
    · simpa [sgn] using window_end_minus_double.correct two_ne384 three_ne384 hh hA rfl rfl
        (by change 2 * y * (2 * y) * x = _; ring) rfl rfl
        (by change - -(2 * y * (2 * y) * (2 * y * (2 * y))) = _; ring) ε n2
  · obtain ⟨out, hs⟩ := p384_avx512f_mul.certified.variableBase P384 P (multiples P) hP (fun _ _ _ _ => rfl) k h0 hk
    replace hs : p384_avx512f_mul.Safe (multiples P) (mulSigns k) := hs fun hm => sp (by
      have : mulSigns k = (special + 2 ^ 384) >>> 1 := (List.mem_singleton.1 hm).trans (by decide +kernel)
      have so : special % 2 = 1 := by decide +kernel
      simp only [mulSigns, Nat.shiftRight_eq_div_pow] at this
      change (oddScalar k).1 % 2 = 1 at odd
      omega)
    obtain ⟨X, N, L, H, C, e, h⟩ := horner_spec hT hs
    rw [← out, ite_eq_right sp, e]
    obtain ⟨X', Y', Z', ε⟩ := window_end_plain.shape (𝔽 := P384.F) _ _ _ _ _ _ half
    refine ⟨X', Y', Z', ε, window_end_plain.correct two_ne384 three_ne384 hh ?_ (by simp) ε⟩
    change Rep.jacN (sgn (oddScalar k).2 • p384_avx512f_mul.reg (multiples P) (mulSigns k) 234) X _ (H * C)
    cases (oddScalar k).2
    · simpa [sgn, nth] using h
    · simpa [sgn, nth] using h.over.1.neg.jacN h.over.2

/-- STATUS: P-384, eight lanes of doubles: the field-level model of variable-base multiplication gives Jacobian coordinates
of `[k] P` with `Z ≠ 0`, for every point `P = (x, y)` of the curve and `1 ≤ k < n`. -/
theorem coreMul_correct {half x y : P384.F} (hh : 2 * half = 1) (hP : IsAff P x y) (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreMul half k x y = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  rw [coreMul, frame4, Int.cast_ofNat]
  exact fromTables_correct hh hP.ne_zero (tables_spec hP (follows_run x y)) h0 hk

end NistP.Models.P384Avx512f
