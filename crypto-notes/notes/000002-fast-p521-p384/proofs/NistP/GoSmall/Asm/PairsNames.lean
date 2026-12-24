import NistP.GoSmall.Asm.PairsBridge
/-! # The rounds of the units are the model's formulas -/
namespace NistP.GoSmall.Asm.Pairs
variable {p : ℕ}

theorem double_names {s eta t H v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 : ZMod p} (q0_0 : v0_0 = (H - s - t) * (H - s - t)) (q0_1 : v0_1 = (H - s - t) * (s)) (q0_2 : v0_2 = (H - s) * (H - s)) (q0_3 : v0_3 = (t) * (t))
    (q1_0 : v1_0 = (v0_1) * (v0_0)) (q1_1 : v1_1 = (v0_1 - v0_2) * (eta)) (q1_2 : v1_2 = (v0_1 - v0_2) * (v0_1 - v0_2)) (q1_3 : v1_3 = (v0_1 - v0_2) * (v0_3)) :
    (Trace.ring p).double ((Trace.ring p).plane s eta t H) = ⟨v1_3 - v1_0 - v1_2, v1_2, v1_3 - v1_0, v1_0, v1_1⟩ := by
  subst_vars
  simp only [SmallBase.Ops.double, SmallBase.Ops.plane, Trace.ring, SmallBase.Plane.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem step_names {z e X w b v x n m v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_2 v4_0 v4_1 v4_2 v5_0 v5_1 v5_2 v6_0 v6_1 v6_2 v6_3 v7_0 v7_1 v7_2 v7_3 v8_0 v8_1 v8_2 v8_3 v9_0 v9_1 v9_2 v9_3 : ZMod p}
    (q0_0 : v0_0 = (n) * (e)) (q0_1 : v0_1 = (b - X) * (b - X)) (q0_2 : v0_2 = (0 - m) * (e)) (q1_0 : v1_0 = (v0_0 - v0_2 - w)) (q1_1 : v1_1 = (v0_1 + v0_1)) (q1_2 : v1_2 = (v0_2 + w))
    (q2_0 : v2_0 = (v1_0) * (v1_0)) (q2_1 : v2_1 = (b + X + X) * (v1_1)) (q2_2 : v2_2 = (v1_2) * (b - X)) (q3_0 : v3_0 = (v2_0 - v2_1 - v2_1)) (q3_2 : v3_2 = (v2_2 + v2_2))
    (q4_0 : v4_0 = (v3_0) * (v1_0)) (q4_1 : v4_1 = (v3_0) * (v3_0)) (q4_2 : v4_2 = (v3_2) * (v1_1)) (q5_0 : v5_0 = (v4_0 + v4_2)) (q5_1 : v5_1 = (v4_1)) (q5_2 : v5_2 = (v4_2 + v4_0 + v4_2))
    (q6_0 : v6_0 = (v5_0 + v5_0) * (v3_2)) (q6_1 : v6_1 = (v5_1) * (v3_0)) (q6_2 : v6_2 = (v5_2) * (v1_2)) (q6_3 : v6_3 = (z) * (v5_1)) (q7_0 : v7_0 = (v6_0)) (q7_1 : v7_1 = (v6_1))
    (q7_2 : v7_2 = (v6_2 + v6_2)) (q7_3 : v7_3 = (v6_3)) (q8_0 : v8_0 = (e) * (v7_1)) (q8_1 : v8_1 = (x) * (v7_3)) (q8_2 : v8_2 = (v7_2 + v5_1) * (v5_0)) (q8_3 : v8_3 = (v) * (v7_3))
    (q9_0 : v9_0 = (v8_0)) (q9_1 : v9_1 = (v8_1 + v7_0)) (q9_2 : v9_2 = (v8_2 + v8_2)) (q9_3 : v9_3 = (v8_3)) :
    (Trace.ring p).turn ⟨z, e, X, w, b⟩ m (x, n) v = ⟨v7_3, v9_0, v9_1, v9_2, v9_3⟩ := by
  have a : w - m * e = v1_2 := by rw [q1_2, q0_2]; ring
  have c : n * e - v1_2 = v1_0 := by rw [q1_0, q1_2, q0_0]; ring
  have d : v1_0 * v1_0 - (v1_1 * (b + (X + X)) + v1_1 * (b + (X + X))) = v3_0 := by rw [q3_0, q2_0, q2_1]; ring
  simp only [SmallBase.Ops.turn, SmallBase.Ops.dbl, Trace.ring, ← q0_1, ← q1_1, a, c, d, ← q2_2, ← q3_2, SmallBase.Turn.mk.injEq]
  clear a c d q0_0 q0_1 q0_2 q1_0 q1_1 q1_2 q2_0 q2_1 q2_2 q3_0 q3_2
  subst_vars
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

end NistP.GoSmall.Asm.Pairs
