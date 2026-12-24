import NistP.Models.P384Avx2.Common
import NistP.Scalar.CombData.P384Avx2Base

/-!
# P-384 on four lanes of double-precision floating point: the model of `[k]G` is right

The certified schedule `p384_avx2_base` shows that no addition is exceptional.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Avx2
open NistP.Formulas NistP.Sched

private abbrev S := p384_avx2_base

private theorem steps_look : ∀ j < 4, ∀ c < 2, ∀ t < 8,
    S.steps[30 * j + (8 * c + t)]? = some (.look t (top t (2 * j + c)) (low t (2 * j + c))) := by decide +kernel

private theorem steps_tree : ∀ j < 4,
    S.steps[30 * j + 16]? = some (.add (30 * j + 8) (30 * j + 9)) ∧
    S.steps[30 * j + 17]? = some (.add (30 * j + 10) (30 * j + 11)) ∧
    S.steps[30 * j + 18]? = some (.add (30 * j + 12) (30 * j + 13)) ∧
    S.steps[30 * j + 19]? = some (.add (30 * j + 14) (30 * j + 15)) ∧
    S.steps[30 * j + 20]? = some (.add (30 * j + 16) (30 * j + 17)) ∧
    S.steps[30 * j + 21]? = some (.add (30 * j + 18) (30 * j + 19)) ∧
    S.steps[30 * j + 22]? = some (.add (30 * j + 20) (30 * j + 21)) ∧
    S.steps[30 * j + 23]? = some (.add (30 * j + 0) (30 * j + 1)) ∧
    S.steps[30 * j + 24]? = some (.add (30 * j + 2) (30 * j + 3)) ∧
    S.steps[30 * j + 25]? = some (.add (30 * j + 23) (30 * j + 24)) ∧
    S.steps[30 * j + 26]? = some (.add (30 * j + 4) (30 * j + 5)) ∧
    S.steps[30 * j + 27]? = some (.add (30 * j + 6) (30 * j + 7)) ∧
    S.steps[30 * j + 28]? = some (.add (30 * j + 26) (30 * j + 27)) ∧
    S.steps[30 * j + 29]? = some (.col (30 * j + 22) (30 * j + 25) (30 * j + 28)) := by decide +kernel

variable {F : Type*} [Field F] [DecidableEq F] {b : F} {T : ℕ → ℕ → Pt (-3) b} {s : ℕ}

private theorem tree_spec (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) (safe : S.Safe T s) {j : ℕ} (hj : j < 4)
    {e o : ℕ → F × F} (he : ∀ t < 8, IsAff (-S.reg T s (30 * j + t)) (e t).1 (e t).2)
    (ho : ∀ t < 8, IsAff (-S.reg T s (30 * j + (8 + t))) (o t).1 (o t).2) :
    ∃ x n z, lanes_comb_tree.prog.eval (pairs 4 e ++ pairs 4 fun t => ((o t).1, -(o t).2)) = [x, n, z] ∧
      Rep.jacN (S.reg T s (30 * j + 29)) x n z := by
  obtain ⟨s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29⟩ := steps_tree j hj
  obtain ⟨e16, o16⟩ := Schedule.reg_add safe s16 (by omega) (by omega)
  obtain ⟨e17, o17⟩ := Schedule.reg_add safe s17 (by omega) (by omega)
  obtain ⟨e18, o18⟩ := Schedule.reg_add safe s18 (by omega) (by omega)
  obtain ⟨e19, o19⟩ := Schedule.reg_add safe s19 (by omega) (by omega)
  obtain ⟨e20, o20⟩ := Schedule.reg_add safe s20 (by omega) (by omega)
  rw [e16, e17] at e20 o20
  obtain ⟨e21, o21⟩ := Schedule.reg_add safe s21 (by omega) (by omega)
  rw [e18, e19] at e21 o21
  obtain ⟨e22, o22⟩ := Schedule.reg_add safe s22 (by omega) (by omega)
  rw [e20, e21] at e22 o22
  obtain ⟨e23, o23⟩ := Schedule.reg_add safe s23 (by omega) (by omega)
  obtain ⟨e24, o24⟩ := Schedule.reg_add safe s24 (by omega) (by omega)
  obtain ⟨e25, o25⟩ := Schedule.reg_add safe s25 (by omega) (by omega)
  rw [e23, e24] at e25 o25
  obtain ⟨e26, o26⟩ := Schedule.reg_add safe s26 (by omega) (by omega)
  obtain ⟨e27, o27⟩ := Schedule.reg_add safe s27 (by omega) (by omega)
  obtain ⟨e28, o28⟩ := Schedule.reg_add safe s28 (by omega) (by omega)
  rw [e26, e27] at e28 o28
  obtain ⟨e29, oU, oV, oW⟩ := Schedule.reg_col safe s29 (by omega) (by omega) (by omega)
  rw [e22, e25, e28] at e29 oW
  rw [e22, e25] at oU
  rw [e22, e28] at oV
  have he' : ∀ t < 8, Rep.aff (-S.reg T s (30 * j + t)) (e t).1 (e t).2 := fun t ht => ⟨_, _, he t ht, rfl, rfl⟩
  have ho' : ∀ t < 8, Rep.aff (S.reg T s (30 * j + (8 + t))) (o t).1 (-(o t).2) := fun t ht =>
    ⟨_, _, by simpa using (ho t ht).neg, rfl, rfl⟩
  refine (lanes_comb_tree.shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).imp fun x =>
    Exists.imp fun n => Exists.imp fun z ε => ⟨ε, ?_⟩
  have a0 := he' 0 (by decide)
  have n0 : Rep.aff (S.reg T s (30 * j + 8)) _ _ := ho' 0 (by decide)
  have a1 := he' 1 (by decide)
  have n1 : Rep.aff (S.reg T s (30 * j + 9)) _ _ := ho' 1 (by decide)
  have a2 := he' 2 (by decide)
  have n2 : Rep.aff (S.reg T s (30 * j + 10)) _ _ := ho' 2 (by decide)
  have a3 := he' 3 (by decide)
  have n3 : Rep.aff (S.reg T s (30 * j + 11)) _ _ := ho' 3 (by decide)
  have a4 := he' 4 (by decide)
  have n4 : Rep.aff (S.reg T s (30 * j + 12)) _ _ := ho' 4 (by decide)
  have a5 := he' 5 (by decide)
  have n5 : Rep.aff (S.reg T s (30 * j + 13)) _ _ := ho' 5 (by decide)
  have a6 := he' 6 (by decide)
  have n6 : Rep.aff (S.reg T s (30 * j + 14)) _ _ := ho' 6 (by decide)
  have a7 := he' 7 (by decide)
  have n7 : Rep.aff (S.reg T s (30 * j + 15)) _ _ := ho' 7 (by decide)
  rw [e29]
  generalize S.reg T s (30 * j + 0) = p0, S.reg T s (30 * j + 1) = p1, S.reg T s (30 * j + 2) = p2, S.reg T s (30 * j + 3) = p3, S.reg T s (30 * j + 4) = p4, S.reg T s (30 * j + 5) = p5, S.reg T s (30 * j + 6) = p6, S.reg T s (30 * j + 7) = p7, S.reg T s (30 * j + 8) = p8, S.reg T s (30 * j + 9) = p9, S.reg T s (30 * j + 10) = p10, S.reg T s (30 * j + 11) = p11, S.reg T s (30 * j + 12) = p12, S.reg T s (30 * j + 13) = p13, S.reg T s (30 * j + 14) = p14, S.reg T s (30 * j + 15) = p15 at *
  have := lanes_comb_tree.correct h₂ h₃ a0 a1 a2 a3 a4 a5 a6 a7 n0 n1 n2 n3 n4 n5 n6 n7
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε
    (ne_by o23.ne) (ne_by o23.ne_neg)
    (ne_by o24.ne) (ne_by o24.ne_neg)
    (ne_by o26.ne) (ne_by o26.ne_neg)
    (ne_by o27.ne) (ne_by o27.ne_neg)
    (ne_by o16.ne) (ne_by o16.ne_neg)
    (ne_by o17.ne) (ne_by o17.ne_neg)
    (ne_by o18.ne) (ne_by o18.ne_neg)
    (ne_by o19.ne) (ne_by o19.ne_neg)
    (ne_by o20.ne) (ne_by o20.ne_neg)
    (ne_by o21.ne) (ne_by o21.ne_neg)
    (ne_by o22.ne) (ne_by o22.ne_neg)
    (ne_by o25.ne) (ne_by o25.ne_neg)
    (ne_by o28.ne) (ne_by o28.ne_neg)
    (ne_by oU.ne_neg) (ne_by oU.ne)
    (ne_by oV.ne_neg) (ne_by oV.ne)
    (ne_by oW.ne) (ne_by oW.ne_neg)
  convert this using 1
  module

private theorem horner_spec (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) (safe : S.Safe T s) {B : ℕ → List F}
    (hB : ∀ j < 4, ∃ x n z, B j = [x, n, z] ∧ Rep.jacN (S.reg T s (30 * j + 29)) x n z) :
    ∃ X Y Z, finishBase (combHorner B) = [X, Y, Z] ∧ Rep.hom (S.reg T s 125) X Y Z := by
  obtain ⟨x0, n0, z0, e0, r0⟩ := hB 0 (by decide)
  obtain ⟨x1, n1, z1, e1, r1⟩ := hB 1 (by decide)
  obtain ⟨x2, n2, z2, e2, r2⟩ := hB 2 (by decide)
  obtain ⟨x3, n3, z3, e3, r3⟩ := hB 3 (by decide)
  obtain ⟨w2, a1, a2, a3, a4⟩ := window_ok safe (i := 120) (r := 119) (c := 89) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
  obtain ⟨w1, b1, b2, b3, b4⟩ := window_ok safe (i := 122) (r := 121) (c := 59) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
  obtain ⟨w0, c1, c2, c3, c4⟩ := window_ok safe (i := 124) (r := 123) (c := 29) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
  obtain ⟨u1, u2, u3, u4, u5, u6, f3⟩ := lanes_comb_horner_start.shape x3 n3 z3
  have q3 := lanes_comb_horner_start.correct h₂ h₃ r3 f3
  obtain ⟨v1, v2, v3, v4, v5, v6, f2⟩ := lanes_comb_horner_turn.shape u1 u2 u3 u4 u5 u6 x2 n2 z2
  have q2 := lanes_comb_horner_turn.correct h₂ h₃ q3 r2 f2 a1 a2 a3 a4
  rw [← w2] at q2
  obtain ⟨t1, t2, t3, t4, t5, t6, f1⟩ := lanes_comb_horner_turn.shape v1 v2 v3 v4 v5 v6 x1 n1 z1
  have q1 := lanes_comb_horner_turn.correct h₂ h₃ q2 r1 f1 b1 b2 b3 b4
  rw [← w1] at q1
  obtain ⟨m1, m2, m3, m4, f0⟩ := lanes_comb_horner_last.shape t1 t2 t3 t4 t5 t6 x0 n0 z0
  have q0 := lanes_comb_horner_last.correct h₂ h₃ q1 r0 f0 c1 c2 c3 c4
  rw [← w0] at q0
  obtain ⟨x, y, r, hW, g1, g2⟩ := q0
  have : combHorner B = [m1, m2, m3, m4] := by
    rw [combHorner, e0, e1, e2, e3, f3]
    simp only [List.cons_append, List.nil_append, f2, f1, f0]
  rw [this]
  refine ⟨_, _, _, rfl, x, y, r, mul_ne_zero h₂ hW, ?_, ?_⟩
  · show 2 * m3 = x * (2 * m4)
    rw [g1]; ring
  · show m1 - m2 = y * (2 * m4)
    rw [g2]; ring

/-- STATUS: P-384, AVX2: if the eight tables hold the multiples of `H = -G / 2` that the schedule names, the model of the
core `[k]G` gives homogeneous coordinates of `k G` with `Z ≠ 0`, for all `1 ≤ k < n`. -/
theorem coreBase_correct {H : P384.Point} (hH : (-2 : ℤ) • H = P384.G) {tx ty : ℕ → ℕ → P384.F}
    (hT : ∀ m < 8, ∀ i < 32, IsAff ((p384_avx2_base.tables.getD m default).entry i • H) (tx m i) (ty m i))
    {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreBase tx ty k = [X, Y, Z] ∧ Rep.hom (k • P384.G) X Y Z := by
  obtain ⟨res, safe⟩ := Certified.fixedBase P384 p384_avx2_base.certified (-H)
    (fun tab i => (S.tables.getD tab default).entry i • -H) (by rw [← hH]; module) (fun _ _ _ _ => rfl) k h0 hk
  replace safe := safe List.not_mem_nil
  rw [show p384_avx2_base.recoding = .offset offset from rfl] at res safe
  simp only [Recoding.x, Recoding.neg, sgn, Bool.false_eq_true, ite_false, one_smul, Schedule.result_eq,
    show S.out = 125 from rfl] at res safe
  have ent : ∀ j < 4, ∀ c < 2, ∀ t < 8, IsAff
      (-S.reg (fun tab i => (S.tables.getD tab default).entry i • -H) (k + offset) (30 * j + (8 * c + t)))
      (entry tx ty (k + offset) (2 * j + c) t).1 (entry tx ty (k + offset) (2 * j + c) t).2 := by
    intro j hj c hc t ht
    have := look_aff (T := fun tab i => (S.tables.getD tab default).entry i • H) (s := k + offset)
      (t := top t (2 * j + c)) (l := low t (2 * j + c)) (hT t ht)
    rw [Schedule.reg_look (steps_look j hj c hc t ht), entry]
    convert this using 1
    simp only [Schedule.looked]
    split <;> simp
  rw [← res]
  exact horner_spec h₂ h₃ safe fun j hj => tree_spec h₂ h₃ safe hj
    (fun t ht => by simpa using ent j hj 0 (by decide) t ht) (ent j hj 1 (by decide))

end NistP.Models.P384Avx2
