import NistP.Formulas.DoublingRuns
import NistP.Formulas.Doubling.PlaneExitPoint7m4s
import NistP.Formulas.Common.Tree8
import NistP.Formulas.Common.Column4Prepared31m8s
import NistP.Spec.Twist
import NistP.Spec.P384
import NistP.Spec.P521
import NistP.Formulas.Levels.CoZ
import NistP.Formulas.PublicInput.Programs

/-!
# The main formulas on P-384 and P-521

The theorems of the catalogue hold on every curve. Here their hypotheses are met on any `Curve`, so on P-384 and P-521.
-/
namespace NistP.Formulas.Instances
open PublicInput

variable (C : Curve)

theorem big (k : ℕ) (h0 : 0 < k) (hk : k ≤ 2 ^ 255) : (k : C.F) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h1 := Nat.le_of_dvd h0 h
  have h2 := C.p_lower
  have h3 : 2 ^ 255 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by norm_num) (by have := C.bits_large; omega)
  omega
theorem h2 : (2 : C.F) ≠ 0 := by exact_mod_cast big C 2 (by norm_num) (by norm_num)
theorem h3 : (3 : C.F) ≠ 0 := by exact_mod_cast big C 3 (by norm_num) (by norm_num)

/-- STATUS: On a curve of large prime order with `a = -3`, the entry into the slope plane, `n` doublings there and the exit take
every finite point `P` to `2 ^ n P` in Jacobian coordinates, for every `n`. -/
theorem plane_chain {P : C.Point} {x y : C.F} (h : IsAff P x y) (n : ℕ) :
    let v := planeStep^[n] ((plane_entry_6m5s.prog.eval [x, 2 * y, 1, 3 * x ^ 2 - 3]).take 4)
    ∃ X Y Z q, plane_exit_point_7m4s.prog.eval v = [X, Y, Z, q] ∧ Rep.jac ((2 : ℤ) ^ n • P) X Y Z := by
  intro v
  obtain ⟨e, t, s, eta, D, ε⟩ := plane_entry_6m5s.shape x (2 * y) 1 (3 * x ^ 2 - 3)
  have hL : Rep.jacL P x (2 * y) 1 (3 * x ^ 2 - 3) := ⟨x, y, h, one_ne_zero, by ring, by ring, by ring⟩
  have sm := fun k h0 hk => C.small_multiple_ne_zero h.ne_zero (k := k) h0 hk
  have h0 := plane_entry_6m5s.correct (h2 C) (h3 C) hL ε rfl (sm 2 (by norm_num) (by norm_num))
    (sm 3 (by norm_num) (by norm_num)) (sm 4 (by norm_num) (by norm_num))
  have hp : Plane P ((plane_entry_6m5s.prog.eval [x, 2 * y, 1, 3 * x ^ 2 - 3]).take 4) :=
    ⟨e, t, s, eta, _, by rw [ε]; rfl, h0⟩
  have ho := C.addOrderOf_eq h.ne_zero
  have hn : 3 < C.n := by
    have h2 := C.n_lower
    have h3 : 2 ^ 255 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by norm_num) (by have := C.bits_large; omega)
    omega
  obtain ⟨e', t', s', eta', k', hv, hr⟩ := hp.run_of_prime (h2 C) (h3 C) (ho ▸ C.n_prime) (ho ▸ hn) n
  obtain ⟨X, Y, Z, q, ε'⟩ := plane_exit_point_7m4s.shape e' t' s' eta'
  exact ⟨X, Y, Z, q, by rw [show v = _ from hv]; exact ε', (plane_exit_point_7m4s.correct (h2 C) (h3 C) hr ε').1⟩

example (n : ℕ) := plane_chain P384 P384.G_isAff n
example (n : ℕ) := plane_chain P521 P521.G_isAff n

/-- The doubling in tangent coordinates from the base point. -/
theorem tangent_chain (n : ℕ) : Tangent ((-2 : ℤ) ^ n • C.G)
    (dbl_tangent_4m3s.prog.eval^[n] [(C.gx : C.F), 2 * C.gy, 1, 3 * (C.gx : C.F) ^ 2 - 3]) :=
  Tangent.run (h2 C) (h3 C) ⟨_, _, _, _, rfl, .inr ⟨_, _, C.G_isAff, one_ne_zero, by ring, by ring, by ring⟩⟩ n

/-- `Tangent` determines the point. -/
theorem tangent_unique {P Q : C.Point} {v : List C.F} (hP : Tangent P v) (hQ : Tangent Q v) : P = Q := by
  obtain ⟨X, N, Z, L, rfl, hP⟩ := hP
  obtain ⟨X', N', Z', L', e, hQ⟩ := hQ
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  rcases hP with ⟨rfl, -, hz, -⟩ | ⟨x, y, hP, hz, hx, hy, -⟩ <;>
    rcases hQ with ⟨rfl, -, hz', -⟩ | ⟨x', y', hQ, hz', hx', hy', -⟩
  · rfl
  · exact absurd hz hz'
  · exact absurd hz' hz
  · exact Over.point_eq (h2 C) hz ⟨x, y, hP, hx, hy⟩ ⟨x', y', hQ, hx', hy'⟩

theorem ne_mul (i j : ℤ) (h : i - j ≠ 0) (hb : |i - j| ≤ 2 ^ 255) : i • C.G ≠ j • C.G := fun e =>
  C.zsmul_ne_zero_of_abs_lt C.G_ne_zero h hb (by rw [sub_smul, e, sub_self])

theorem aff_mul (i : ℤ) (h : i ≠ 0) (hb : |i| ≤ 2 ^ 255) : ∃ x y, IsAff (i • C.G) x y :=
  exists_isAff (C.zsmul_ne_zero_of_abs_lt C.G_ne_zero h hb)

/-- The hypotheses of tree-8 hold for `2^i G`, and the result is `255 G`. -/
theorem tree8_witness : ∃ inp X N Z, tree_8.prog.eval inp = [X, N, Z] ∧ Rep.jacN ((255 : ℤ) • C.G) X N Z := by
  obtain ⟨x0, y0, p0⟩ := aff_mul C 1 (by norm_num) (by norm_num)
  obtain ⟨x1, y1, p1⟩ := aff_mul C 2 (by norm_num) (by norm_num)
  obtain ⟨x2, y2, p2⟩ := aff_mul C 4 (by norm_num) (by norm_num)
  obtain ⟨x3, y3, p3⟩ := aff_mul C 8 (by norm_num) (by norm_num)
  obtain ⟨x4, y4, p4⟩ := aff_mul C 16 (by norm_num) (by norm_num)
  obtain ⟨x5, y5, p5⟩ := aff_mul C 32 (by norm_num) (by norm_num)
  obtain ⟨x6, y6, p6⟩ := aff_mul C 64 (by norm_num) (by norm_num)
  obtain ⟨x7, y7, p7⟩ := aff_mul C 128 (by norm_num) (by norm_num)
  obtain ⟨X, N, Z, ε⟩ := tree_8.shape x0 (2 * y0) x1 (2 * y1) x2 (2 * y2) x3 (2 * y3) x4 (2 * y4) x5 (2 * y5) x6 (2 * y6) x7 (2 * y7)
  refine ⟨_, X, N, Z, ε, ?_⟩
  have := tree_8.correct (h2 C) (h3 C) ⟨_, _, p0, rfl, rfl⟩ ⟨_, _, p1, rfl, rfl⟩ ⟨_, _, p2, rfl, rfl⟩ ⟨_, _, p3, rfl, rfl⟩
    ⟨_, _, p4, rfl, rfl⟩ ⟨_, _, p5, rfl, rfl⟩ ⟨_, _, p6, rfl, rfl⟩ ⟨_, _, p7, rfl, rfl⟩ ε
  simp only [← neg_smul, ← add_smul, ← sub_smul] at this
  norm_num only at this
  apply this <;> exact ne_mul C _ _ (by norm_num) (by norm_num)

/-- The hypotheses of the prepared column hold for `G, 2 G, 4 G, 8 G` and `R = 16 G`. -/
theorem column_witness : ∃ inp X N F L0 L1 Z, column_4_prepared_31m8s.prog.eval inp = [X, N, F, L0, L1, Z] ∧
    Rep.jacN ((47 : ℤ) • C.G) X (-N) F := by
  obtain ⟨x0, y0, p0⟩ := aff_mul C 1 (by norm_num) (by norm_num)
  obtain ⟨x1, y1, p1⟩ := aff_mul C 2 (by norm_num) (by norm_num)
  obtain ⟨x2, y2, p2⟩ := aff_mul C 4 (by norm_num) (by norm_num)
  obtain ⟨x3, y3, p3⟩ := aff_mul C 8 (by norm_num) (by norm_num)
  obtain ⟨x, y, p⟩ := aff_mul C 16 (by norm_num) (by norm_num)
  have d (i j : ℤ) {a b c d : C.F} (u : IsAff (i • C.G) a b) (v : IsAff (j • C.G) c d) (e1 : i • C.G ≠ j • C.G)
      (e2 : i • C.G ≠ (-j) • C.G) : a - c ≠ 0 := by
    rw [sub_ne_zero, Ne, u.x_eq_iff v, ← neg_smul]; tauto
  have d0 := d 1 2 p0 p1 (ne_mul C _ _ (by norm_num) (by norm_num)) (ne_mul C _ _ (by norm_num) (by norm_num))
  have d1 := d 4 8 p2 p3 (ne_mul C _ _ (by norm_num) (by norm_num)) (ne_mul C _ _ (by norm_num) (by norm_num))
  obtain ⟨F, hF⟩ : ∃ F, F = (x0 - x1) * (x2 - x3) * 1 := ⟨_, rfl⟩
  obtain ⟨X', N', F', L0', L1', Z', ε⟩ := column_4_prepared_31m8s.shape (x * F ^ 2) (-(2 * y * F ^ 3)) F ((x2 - x3) * 1) ((x0 - x1) * 1)
    x0 y0 x1 y1 x2 y2 x3 y3 (x0 - x1) (x2 - x3)
  refine ⟨_, _, _, _, _, _, _, ε, ?_⟩
  have := column_4_prepared_31m8s.correct (h2 C) (h3 C) ⟨_, _, p0, rfl, rfl⟩ ⟨_, _, p1, rfl, rfl⟩ ⟨_, _, p2, rfl, rfl⟩ ⟨_, _, p3, rfl, rfl⟩
    ⟨_, _, p, by rw [hF]; simp [d0, d1], rfl, by ring⟩ d0 d1 rfl rfl hF ε
  simp only [← neg_smul, ← add_smul, ← sub_smul, smul_smul] at this
  norm_num only at this
  refine (this ?_ ?_ ?_ ?_ ?_ ?_).1 <;> exact ne_mul C _ _ (by norm_num) (by norm_num)

/-- The hypotheses of `rootFreeJac_accept_iff` and `i d = 1` hold together, and the test accepts. -/
theorem rootFree_witness (C : Curve) :
    ∃ (xA f xR x y x' y' i : C.F) (Q : PtF (-3 : C.F) C.b f) (S : C.Point),
      f = rhs (-3 : C.F) C.b xA ∧ IsAff Q (f * xA) (f ^ 2) ∧ IsAff ((1 : ℤ) • Q) x' y' ∧ IsAff S x y ∧
      i * (rootFreeJac f xR (x * 1 ^ 2) (y * 1 ^ 3) 1 (x' * 1 ^ 2) (y' * 1 ^ 3) 1).d = 1 ∧
      (rootFreeJac f xR (x * 1 ^ 2) (y * 1 ^ 3) 1 (x' * 1 ^ 2) (y' * 1 ^ 3) 1).w i ^ 2 = f := by
  have h2 : (2 : C.F) ≠ 0 := by
    intro h
    have h1 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 C.p).1 (by exact_mod_cast h))
    have := C.p_mod_four; omega
  have nz : ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ 2 ^ 255 → k • C.G ≠ 0 := fun k a b => zsmul_ne_zero_of_small C C.G_ne_zero a b
  obtain ⟨x, y, hS⟩ := exists_isAff (nz 2 (by norm_num) (by norm_num))
  obtain ⟨f, hfe⟩ : ∃ f, f = rhs (-3 : C.F) C.b (C.gx : C.F) := ⟨_, rfl⟩
  have hf : f ≠ 0 := hfe ▸ rhs_ne_zero C (C.gx : C.F)
  obtain ⟨Q, hQ⟩ := exists_lift h2 hfe hf
  have hy : y ≠ 0 := by
    intro h; apply rhs_ne_zero C x; have := hS.eqn; rw [h] at this; simp only [rhs]; linear_combination -this
  have hx : x ≠ C.gx := by
    intro h
    rcases (hS.x_eq_iff C.G_isAff).1 h with e | e
    · exact nz 1 (by norm_num) (by norm_num) (by have : (1 : ℤ) • C.G = (2 : ℤ) • C.G - C.G := by module
                                                 rw [this, e, sub_self])
    · exact nz 3 (by norm_num) (by norm_num) (by have : (3 : ℤ) • C.G = (2 : ℤ) • C.G + C.G := by module
                                                 rw [this, e, neg_add_cancel])
  have hd : (rootFreeJac f C.gx (x * 1 ^ 2) (y * 1 ^ 3) 1 (f * C.gx * 1 ^ 2) (f ^ 2 * 1 ^ 3) 1).d ≠ 0 := by
    rw [Ne, rootFreeJac_d_eq_zero h2]
    rintro (h | h | h | h | h | h)
    · exact hf h
    · exact one_ne_zero h
    · exact one_ne_zero h
    · exact hy h
    · exact pow_ne_zero 2 hf h
    · exact hx (mul_left_cancel₀ hf h)
  have hi := inv_mul_cancel₀ hd
  refine ⟨C.gx, f, C.gx, x, y, f * C.gx, f ^ 2, _, Q, _, hfe, hQ, by simpa using hQ, hS, hi, ?_⟩
  have := (rootFreeJac_spec h2 hfe hQ (c := 1) (by simpa using hQ) hS rfl rfl rfl rfl hi).2 C.G C.gy C.gy C.G_isAff
    (by have : (2 : ℤ) • C.G - (1 : ℤ) • C.G = C.G := by module
        rw [this]; exact C.G_isAff)
  rw [this.1, C.G_isAff.eqn]; exact hfe.symm

end NistP.Formulas.Instances
