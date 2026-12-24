import NistP.Formulas.MultiAdd

/-!
# Sums of four points over a common denominator

The polynomials of `MultiAdd` are weighted-homogeneous (x-coordinates have weight 2, y-coordinates 3), so
they may be evaluated on the numerators of points that share a denominator `z`.
-/
namespace NistP

section
variable {R : Type*} [CommRing R] (z x y M N ub vb uc vc ud vd : R)

theorem add4F_scale : add4F (ub * z ^ 2) (vb * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
    = add4F ub vb uc vc ud vd * z ^ 9 := by simp only [add4F]; ring
theorem add4P_scale : add4P (ub * z ^ 2) (vb * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
    = add4P ub vb uc vc ud vd * z ^ 5 := by simp only [add4P]; ring
theorem add4Q_scale : add4Q (ub * z ^ 2) (vb * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
    = add4Q ub vb uc vc ud vd * z ^ 10 := by simp only [add4Q]; ring
theorem add4G_scale : add4G (ub * z ^ 2) (vb * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
    = add4G ub vb uc vc ud vd * z ^ 15 := by
  simp only [add4G, add4F_scale]; generalize add4F ub vb uc vc ud vd = f; ring
theorem add4X_scale :
    add4X (x * z ^ 2) (ub * z ^ 2) (vb * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
      = add4X x ub vb uc vc ud vd * z ^ 20 := by
  simp only [add4X, add4F_scale, add4G_scale, add4P_scale]; ring
theorem add4Y_scale :
    add4Y (y * z ^ 3) (ub * z ^ 2) (vb * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
      = add4Y y ub vb uc vc ud vd * z ^ 30 := by
  simp only [add4Y, add4F_scale, add4G_scale, add4P_scale, add4Q_scale]; ring

theorem dadd2F_scale : dadd2F (M * z ^ 4) (N * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
    = dadd2F M N uc vc ud vd * z ^ 10 := by simp only [dadd2F]; ring
theorem dadd2Q_scale : dadd2Q (M * z ^ 4) (N * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
    = dadd2Q M N uc vc ud vd * z ^ 11 := by simp only [dadd2Q]; ring
theorem dadd2G_scale : dadd2G (M * z ^ 4) (N * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
    = dadd2G M N uc vc ud vd * z ^ 17 := by
  simp only [dadd2G, dadd2F_scale]; ring
theorem dadd2X_scale :
    dadd2X (x * z ^ 2) (M * z ^ 4) (N * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
      = dadd2X x M N uc vc ud vd * z ^ 22 := by
  simp only [dadd2X, dadd2F_scale, dadd2G_scale]; ring
theorem dadd2Y_scale :
    dadd2Y (y * z ^ 3) (M * z ^ 4) (N * z ^ 3) (uc * z ^ 2) (vc * z ^ 3) (ud * z ^ 2) (vd * z ^ 3)
      = dadd2Y y M N uc vc ud vd * z ^ 33 := by
  simp only [dadd2Y, dadd2F_scale, dadd2G_scale, dadd2Q_scale]; ring
end

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- `IsAff.double_add` with the hypotheses and the sum written with integer multiples. -/
theorem IsAff.double_add_zsmul {R T : Pt a b} {x y u v : F} (hR : IsAff R x y) (hT : IsAff T u v)
    (hne : T ≠ R) (h0 : T ≠ (-2 : ℤ) • R) :
    ∃ x' y', IsAff ((2 : ℤ) • R + T) x' y' ∧ x' * daddE x y u v ^ 2 = daddX x y u v ∧
      y' * daddE x y u v ^ 3 = daddY x y u v ∧ daddE x y u v ≠ 0 := by
  rw [two_zsmul]
  refine hR.double_add hT hne fun h => h0 ?_
  rw [neg_smul, two_zsmul]
  exact eq_neg_of_add_eq_zero_right h

section four
variable {A B C D : Pt a b} {x₀ y₀ xb yb xc yc xd yd z X₀ Y₀ Xb Yb Xc Yc Xd Yd ub vb uc vc ud vd : F}
  (hA : IsAff A x₀ y₀) (hB : IsAff B xb yb) (hC : IsAff C xc yc) (hD : IsAff D xd yd)
  (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (hz : z ≠ 0)
  (e₀ : X₀ = x₀ * z ^ 2) (f₀ : Y₀ = y₀ * z ^ 3) (eb : Xb = xb * z ^ 2) (fb : Yb = yb * z ^ 3)
  (ec : Xc = xc * z ^ 2) (fc : Yc = yc * z ^ 3) (ed : Xd = xd * z ^ 2) (fd : Yd = yd * z ^ 3)
  (hub : ub = Xb - X₀) (hvb : vb = Yb - Y₀) (huc : uc = Xc - X₀) (hvc : vc = Yc - Y₀)
  (hud : ud = Xd - X₀) (hvd : vd = Yd - Y₀)
include hA hB hC hD hAB hAC hAD hBC hBD hCD hz e₀ f₀ eb fb ec fc ed fd hub hvb huc hvc hud hvd

theorem IsAff.add_four_scaled (h0 : A + B + C + D ≠ 0) :
    ∃ x y, IsAff (A + B + C + D) x y ∧ z * add4F ub vb uc vc ud vd ≠ 0 ∧
      add4X X₀ ub vb uc vc ud vd = x * (z * add4F ub vb uc vc ud vd) ^ 2 ∧
      add4Y Y₀ ub vb uc vc ud vd = y * (z * add4F ub vb uc vc ud vd) ^ 3 := by
  obtain ⟨x, y, hS, hx, hy, hn⟩ := hA.add_four hB hC hD hAB hAC hAD hBC hBD hCD h0
  subst hub hvb huc hvc hud hvd e₀ f₀ eb fb ec fc ed fd
  simp only [← sub_mul, add4F_scale, add4X_scale, add4Y_scale, ← hx, ← hy]
  exact ⟨x, y, hS, mul_ne_zero hz (mul_ne_zero hn (pow_ne_zero _ hz)), by ring, by ring⟩

theorem IsAff.add_four_zero_scaled (h0 : A + B + C + D = 0) :
    add4X X₀ ub vb uc vc ud vd ≠ 0 ∧ add4F ub vb uc vc ud vd = 0 ∧
      add4Y Y₀ ub vb uc vc ud vd ^ 2 = add4X X₀ ub vb uc vc ud vd ^ 3 := by
  obtain ⟨hn, hx, hy⟩ := hA.add_four_zero hB hC hD hAB hAC hAD hBC hBD hCD h0
  subst hub hvb huc hvc hud hvd e₀ f₀ eb fb ec fc ed fd
  simp only [← sub_mul, add4F_scale, add4X_scale, add4Y_scale, hn, mul_pow, hy]
  exact ⟨mul_ne_zero hx (pow_ne_zero _ hz), zero_mul _, by ring⟩
end four

section two
variable {R A B : Pt a b} {x₀ y₀ xc yc xd yd z X₀ Y₀ Xc Yc Xd Yd M N uc vc ud vd : F}
  (hR : IsAff R x₀ y₀) (hA : IsAff A xc yc) (hB : IsAff B xd yd)
  (hRA : R ≠ A) (hRB : R ≠ B) (hAB : A ≠ B) (hz : z ≠ 0)
  (e₀ : X₀ = x₀ * z ^ 2) (f₀ : Y₀ = y₀ * z ^ 3)
  (ec : Xc = xc * z ^ 2) (fc : Yc = yc * z ^ 3) (ed : Xd = xd * z ^ 2) (fd : Yd = yd * z ^ 3)
  (hM : M = 3 * X₀ ^ 2 + a * z ^ 4) (hN : N = 2 * Y₀)
  (huc : uc = Xc - X₀) (hvc : vc = Yc - Y₀) (hud : ud = Xd - X₀) (hvd : vd = Yd - Y₀)
include hR hA hB hRA hRB hAB hz e₀ f₀ ec fc ed fd hM hN huc hvc hud hvd

theorem IsAff.double_add_two_scaled (h0 : (2 : ℤ) • R + A + B ≠ 0) :
    ∃ x y, IsAff ((2 : ℤ) • R + A + B) x y ∧ z * dadd2F M N uc vc ud vd ≠ 0 ∧
      dadd2X X₀ M N uc vc ud vd = x * (z * dadd2F M N uc vc ud vd) ^ 2 ∧
      dadd2Y Y₀ M N uc vc ud vd = y * (z * dadd2F M N uc vc ud vd) ^ 3 := by
  rw [two_zsmul] at h0 ⊢
  obtain ⟨x, y, hS, hx, hy, hn⟩ := hR.double_add_two hA hB hRA hRB hAB h0
  have hM' : M = (3 * x₀ ^ 2 + a) * z ^ 4 := by rw [hM, e₀]; ring
  have hN' : N = (2 * y₀) * z ^ 3 := by rw [hN, f₀]; ring
  clear hM hN
  subst huc hvc hud hvd e₀ f₀ ec fc ed fd hM' hN'
  simp only [← sub_mul, dadd2F_scale, dadd2X_scale, dadd2Y_scale, ← hx, ← hy]
  exact ⟨x, y, hS, mul_ne_zero hz (mul_ne_zero hn (pow_ne_zero _ hz)), by ring, by ring⟩

theorem IsAff.double_add_two_zero_scaled (h0 : (2 : ℤ) • R + A + B = 0) :
    dadd2X X₀ M N uc vc ud vd ≠ 0 ∧ dadd2F M N uc vc ud vd = 0 ∧
      dadd2Y Y₀ M N uc vc ud vd ^ 2 = dadd2X X₀ M N uc vc ud vd ^ 3 := by
  rw [two_zsmul] at h0
  obtain ⟨hn, hx, hy⟩ := hR.double_add_two_zero hA hB hRA hRB hAB h0
  have hM' : M = (3 * x₀ ^ 2 + a) * z ^ 4 := by rw [hM, e₀]; ring
  have hN' : N = (2 * y₀) * z ^ 3 := by rw [hN, f₀]; ring
  clear hM hN
  subst huc hvc hud hvd e₀ f₀ ec fc ed fd hM' hN'
  simp only [← sub_mul, dadd2F_scale, dadd2X_scale, dadd2Y_scale, hn, mul_pow, hy]
  exact ⟨mul_ne_zero hx (pow_ne_zero _ hz), zero_mul _, by ring⟩
end two

end NistP
