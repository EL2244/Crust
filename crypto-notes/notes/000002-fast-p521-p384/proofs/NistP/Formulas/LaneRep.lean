import NistP.Formulas.OverRep
import NistP.Formulas.Lanes.Repr
import NistP.Formulas.Doubling.Repr

/-!
# The states of the lane schedules and `Over`

For each coordinate system: what it says in terms of `Over` (`.over`) and how it is obtained
(`Over.NAME`). The last part of each statement is twice the tangent's numerator `3 X^2 + a Z^4`.
The systems are changes of variables; sources are cited in the formulas that use them.
-/
namespace NistP

variable {F : Type*} [Field F] {a b : F} {P Q : Pt a b}

namespace Over

/-- The same point over a denominator divided by `t`. -/
theorem unlift {f X N f' X' N' : F} (h : Over P f' X' N') (t : F) (ht : t ≠ 0) (hf : f' = f * t)
    (hX : X' = X * t ^ 2) (hN : N' = N * t ^ 3) : Over P f X N := by
  obtain ⟨x, y, h, eX, eN⟩ := h
  refine ⟨x, y, h, mul_right_cancel₀ (pow_ne_zero 2 ht) ?_, mul_right_cancel₀ (pow_ne_zero 3 ht) ?_⟩
  · rw [← hX, eX, hf]; ring
  · rw [← hN, eN, hf]; ring

theorem unlift_tangent {f X f' X' L₂ L₂' : F} (hL : 2 * (3 * X' ^ 2 + a * f' ^ 4) = L₂') (t : F)
    (ht : t ≠ 0) (hf : f' = f * t) (hX : X' = X * t ^ 2) (h : L₂' = L₂ * t ^ 4) :
    2 * (3 * X ^ 2 + a * f ^ 4) = L₂ := by
  apply mul_right_cancel₀ (pow_ne_zero 4 ht)
  rw [← h, ← hL, hf, hX]; ring

/-- The denominator of `2 R + T` in one step, from the tangent at `R`. -/
theorem den_from_tangent {f X N X₁ N₁ L₂ : F} (hR : Over P f X N) (hT : Over Q f X₁ N₁)
    (hL : 2 * (3 * X ^ 2 + a * f ^ 4) = L₂) :
    2 * (X₁ - X) * L₂ - 2 * N * (N₁ - N) = (N₁ - N) ^ 2 - 4 * (X₁ - X) ^ 2 * (X₁ + 2 * X) := by
  linear_combination hR.eqn - hT.eqn - 2 * (X₁ - X) * hL

/-- The side conditions of `twice_add` from a form with names for the differences `h`, `r` and for the
coordinates `W`, `V` of the second point. -/
theorem twice_letters {X N X₁ N₁ X' N' h r W V E g k : F}
    (hh : h = X₁ - X) (hr : r = N₁ - N) (hW : W = X₁ ∨ W = X + h) (hV : V = N₁ ∨ V = N + r)
    (hE : E = r ^ 2 - 4 * h ^ 2 * (W + 2 * X) ∨ E = r ^ 2 - 4 * h ^ 2 * (3 * W - 2 * h))
    (hk : k = r * E + 4 * h ^ 3 * N)
    (hX : X' = (W * E ^ 2 + 4 * h * N * k) * g ^ 2)
    (hN : N' = (2 * k * (2 * N * (k + 4 * h ^ 3 * N) + E ^ 2) - V * E ^ 3) * g ^ 3) :
    E = (N₁ - N) ^ 2 - 4 * (X₁ - X) ^ 2 * (X₁ + 2 * X) ∧
    k = (N₁ - N) * E + 4 * (X₁ - X) ^ 3 * N ∧
    X' = (X₁ * E ^ 2 + 4 * (X₁ - X) * N * k) * g ^ 2 ∧
    N' = (2 * k * (2 * N * (k + 4 * (X₁ - X) ^ 3 * N) + E ^ 2) - N₁ * E ^ 3) * g ^ 3 := by
  obtain rfl : W = X₁ := by rcases hW with e | e <;> rw [e]; rw [hh]; ring
  obtain rfl : V = N₁ := by rcases hV with e | e <;> rw [e]; rw [hr]; ring
  subst hh hr
  refine ⟨?_, hk, hX, hN⟩
  rcases hE with e | e <;> rw [e]; ring

end Over

section
variable {X Y N Z L U V W H k l t i E ZZ ZZZ : F}

theorem Rep.jacYL.over (h : Rep.jacYL P X Y Z L) :
    Over P Z X (2 * Y) ∧ Z ≠ 0 ∧ 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * L := by
  obtain ⟨x, y, h, hZ, hX, hY, hL⟩ := h
  exact ⟨⟨_, _, h, hX, by rw [hY]; ring⟩, hZ, by rw [hL]⟩

theorem Over.jacYL (h2 : (2 : F) ≠ 0) (h : Over P Z X (2 * Y)) (hZ : Z ≠ 0)
    (hL : 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * L) : Rep.jacYL P X Y Z L := by
  obtain ⟨x, y, h, hX, hY⟩ := h
  exact ⟨x, y, h, hZ, hX, mul_left_cancel₀ h2 (by rw [hY]; ring), (mul_left_cancel₀ h2 hL).symm⟩

theorem Rep.jacUVF.over (h : Rep.jacUVF P X N Z U V E) :
    Over P Z X N ∧ Z ≠ 0 ∧ 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * (U * V - E + N ^ 2) := by
  obtain ⟨x, y, h, hZ, hX, hN, hL⟩ := h
  exact ⟨⟨_, _, h, hX, hN⟩, hZ, by rw [hL]⟩

theorem Over.jacUVF (h2 : (2 : F) ≠ 0) (h : Over P Z X N) (hZ : Z ≠ 0)
    (hL : 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * (U * V - E + N ^ 2)) : Rep.jacUVF P X N Z U V E := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  exact ⟨x, y, h, hZ, hX, hN, (mul_left_cancel₀ h2 hL).symm⟩

theorem Rep.jacUVkl.over (h : Rep.jacUVkl P X N Z U V k l) :
    Over P Z X N ∧ Z ≠ 0 ∧ 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * (U * V - k * l + N ^ 2) := by
  obtain ⟨x, y, h, hZ, hX, hN, hL⟩ := h
  exact ⟨⟨_, _, h, hX, hN⟩, hZ, by rw [hL]⟩

theorem Over.jacUVkl (h2 : (2 : F) ≠ 0) (h : Over P Z X N) (hZ : Z ≠ 0)
    (hL : 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * (U * V - k * l + N ^ 2)) : Rep.jacUVkl P X N Z U V k l := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  exact ⟨x, y, h, hZ, hX, hN, (mul_left_cancel₀ h2 hL).symm⟩

theorem Rep.jacTI.over (h : Rep.jacTI P X N Z t i) :
    Over P Z X N ∧ Z ≠ 0 ∧ 2 * (3 * X ^ 2 + a * Z ^ 4) = t ^ 2 - N ^ 2 + i := by
  obtain ⟨x, y, h, hZ, hX, hN, hL⟩ := h
  exact ⟨⟨_, _, h, hX, hN⟩, hZ, hL.symm⟩

theorem Over.jacTI (_ : (2 : F) ≠ 0) (h : Over P Z X N) (hZ : Z ≠ 0)
    (hL : 2 * (3 * X ^ 2 + a * Z ^ 4) = t ^ 2 - N ^ 2 + i) : Rep.jacTI P X N Z t i := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  exact ⟨x, y, h, hZ, hX, hN, hL.symm⟩

theorem Rep.jacUVI.over (h : Rep.jacUVI P X N Z U V i) :
    Over P Z X N ∧ Z ≠ 0 ∧ 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * U * V + i + 2 * N ^ 2 := by
  obtain ⟨x, y, h, hZ, hX, hN, hL⟩ := h
  exact ⟨⟨_, _, h, hX, hN⟩, hZ, hL.symm⟩

theorem Over.jacUVI (_ : (2 : F) ≠ 0) (h : Over P Z X N) (hZ : Z ≠ 0)
    (hL : 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * U * V + i + 2 * N ^ 2) : Rep.jacUVI P X N Z U V i := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  exact ⟨x, y, h, hZ, hX, hN, hL.symm⟩

theorem Rep.jac3L.over (h : Rep.jac3L P W N Z L) :
    Over P (3 * Z) (3 * W) (27 * N) ∧ Z ≠ 0 ∧ 2 * (3 * (3 * W) ^ 2 + a * (3 * Z) ^ 4) = 162 * L := by
  obtain ⟨x, y, h, hZ, rfl, rfl, rfl⟩ := h
  exact ⟨⟨_, _, h, by ring, by ring⟩, hZ, by ring⟩

theorem Over.jac3L (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h : Over P (3 * Z) (3 * W) (27 * N))
    (hZ : Z ≠ 0) (hL : 2 * (3 * (3 * W) ^ 2 + a * (3 * Z) ^ 4) = 162 * L) : Rep.jac3L P W N Z L := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  have hW : W = 3 * x * Z ^ 2 := mul_left_cancel₀ h3 (by rw [hX]; ring)
  refine ⟨x, y, h, hZ, hW, mul_left_cancel₀ (pow_ne_zero 3 h3) (by linear_combination hN),
    mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero 4 h3)) ?_⟩
  rw [hW] at hL
  linear_combination -hL

theorem Rep.jacLlag.over (h : Rep.jacLlag P X N W H L) :
    Over P (2 * W * H) X N ∧ W * H ≠ 0 ∧ 2 * (3 * X ^ 2 + a * (2 * W * H) ^ 4) = 2 * L := by
  obtain ⟨x, y, h, hW, hH, hX, hN, hL⟩ := h
  exact ⟨⟨_, _, h, hX, hN⟩, mul_ne_zero hW hH, by rw [hL, hX]; ring⟩

theorem Over.jacLlag (h2 : (2 : F) ≠ 0) (h : Over P (2 * W * H) X N) (hZ : W * H ≠ 0)
    (hL : 2 * (3 * X ^ 2 + a * (2 * W * H) ^ 4) = 2 * L) : Rep.jacLlag P X N W H L := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  refine ⟨x, y, h, left_ne_zero_of_mul hZ, right_ne_zero_of_mul hZ, hX, hN, mul_left_cancel₀ h2 ?_⟩
  rw [← hL, hX]; ring

private theorem root (h0 : ZZ ≠ 0) (h : ZZ ^ 3 = ZZZ ^ 2) : ∃ z, z ≠ 0 ∧ ZZ = z ^ 2 ∧ ZZZ = z ^ 3 := by
  have e2 : ZZ = (ZZZ / ZZ) ^ 2 := by field_simp; exact h
  refine ⟨ZZZ / ZZ, fun h' => h0 (by rw [e2, h']; ring), e2, ?_⟩
  rw [pow_succ, ← e2]; field_simp

theorem Rep.xnzz.over (h : Rep.xnzz P X N ZZ ZZZ) :
    ∃ z, ZZ = z ^ 2 ∧ ZZZ = z ^ 3 ∧ Over P z X N ∧ z ≠ 0 := by
  obtain ⟨x, y, h, h0, hc, hX, hN⟩ := h
  obtain ⟨z, hz, rfl, rfl⟩ := root h0 hc
  exact ⟨z, rfl, rfl, ⟨_, _, h, hX, hN⟩, hz⟩

theorem Over.xnzz (h : Over P Z X N) (hZ : Z ≠ 0) (e2 : ZZ = Z ^ 2) (e3 : ZZZ = Z ^ 3) :
    Rep.xnzz P X N ZZ ZZZ := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  subst e2 e3
  exact ⟨x, y, h, pow_ne_zero 2 hZ, by ring, hX, hN⟩

theorem Rep.xyzz.over (h : Rep.xyzz P X Y ZZ ZZZ) :
    ∃ z, ZZ = z ^ 2 ∧ ZZZ = z ^ 3 ∧ Over P z X (2 * Y) ∧ z ≠ 0 := by
  obtain ⟨x, y, h, h0, hc, hX, hY⟩ := h
  obtain ⟨z, hz, rfl, rfl⟩ := root h0 hc
  exact ⟨z, rfl, rfl, ⟨_, _, h, hX, by rw [hY]; ring⟩, hz⟩

theorem Over.xyzz (h2 : (2 : F) ≠ 0) (h : Over P Z X (2 * Y)) (hZ : Z ≠ 0) (e2 : ZZ = Z ^ 2)
    (e3 : ZZZ = Z ^ 3) : Rep.xyzz P X Y ZZ ZZZ := by
  obtain ⟨x, y, h, hX, hY⟩ := h
  subst e2 e3
  exact ⟨x, y, h, pow_ne_zero 2 hZ, by ring, hX, mul_left_cancel₀ h2 (by rw [hY]; ring)⟩

theorem Rep.xnzzUVF.over (h : Rep.xnzzUVF P X N ZZ ZZZ U V E) :
    ∃ z, ZZ = z ^ 2 ∧ ZZZ = z ^ 3 ∧ Over P z X N ∧ z ≠ 0 ∧
      2 * (3 * X ^ 2 + a * z ^ 4) = 2 * (U * V - E + N ^ 2) := by
  obtain ⟨x, y, h, h0, hc, hX, hN, hL⟩ := h
  obtain ⟨z, hz, rfl, rfl⟩ := root h0 hc
  exact ⟨z, rfl, rfl, ⟨_, _, h, hX, hN⟩, hz, by rw [hL]; ring⟩

theorem Over.xnzzUVF (h2 : (2 : F) ≠ 0) (h : Over P Z X N) (hZ : Z ≠ 0) (e2 : ZZ = Z ^ 2)
    (e3 : ZZZ = Z ^ 3) (hL : 2 * (3 * X ^ 2 + a * Z ^ 4) = 2 * (U * V - E + N ^ 2)) :
    Rep.xnzzUVF P X N ZZ ZZZ U V E := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  subst e2 e3
  exact ⟨x, y, h, pow_ne_zero 2 hZ, by ring, hX, hN, mul_left_cancel₀ h2 (by rw [← hL]; ring)⟩

theorem Over.overCube (h : Over P Z X N) (hZ : Z ≠ 0) (hU : U = X * Z) (hW : W = Z ^ 3) :
    Rep.overCube P U N W := by
  obtain ⟨x, y, h, hX, hN⟩ := h
  subst hU hW
  exact ⟨x, y, h, pow_ne_zero 3 hZ, by rw [hX]; ring, hN⟩

end

section
variable [DecidableEq F] {D L G X z U n B f X₁ N₁ L₂ s k : F}

private theorem y_ne {x y : F} (h : IsAff P x y) (hz : z ≠ 0) (hL : 2 * y * L = (3 * x ^ 2 + a) * z) :
    2 * y ≠ 0 := by
  intro h0
  have : 3 * x ^ 2 + a = 0 := by
    apply mul_right_cancel₀ hz; rw [← hL, h0]; ring
  exact h.tangent_ne h0 this

/-- A doubling begun: minus the double is there after one product, with its tangent. -/
theorem Rep.begun.over (h : Rep.begun P D L G X z) :
    Over (-(P + P)) z X (2 * L * D + G) ∧ z ≠ 0 ∧
      2 * (3 * X ^ 2 + a * z ^ 4) = 2 * (D ^ 2 + L * (2 * L * D + G)) := by
  obtain ⟨x, y, h, hz, rfl, hL, rfl, rfl⟩ := h
  have hy := y_ne h hz hL
  obtain ⟨l, rfl⟩ : ∃ l, L = l * z := ⟨L / z, by field_simp⟩
  have hl : l * (2 * y) = 3 * x ^ 2 + a := mul_right_cancel₀ hz (by linear_combination hL)
  refine ⟨⟨_, _, (h.double hy hl).neg, by ring, by ring⟩, hz, ?_⟩
  linear_combination (-2 * z ^ 4) * hl

theorem Over.begun (h2 : (2 : F) ≠ 0) (h : Over P f X₁ N₁) (hL : 2 * (3 * X₁ ^ 2 + a * f ^ 4) = L₂)
    (s k : F) (hk : k ≠ 0) (hz : z ≠ 0) (ez : k * z = f * N₁ * s) (eL : 2 * k * L = L₂ * s)
    (eG : k ^ 3 * G = N₁ ^ 4 * s ^ 3) (eD : k ^ 2 * (L ^ 2 - D) = 3 * X₁ * N₁ ^ 2 * s ^ 2)
    (eX : k ^ 2 * (L ^ 2 - X) = 2 * X₁ * N₁ ^ 2 * s ^ 2) : Rep.begun P D L G X z := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w, s = k * w := ⟨s / k, by field_simp⟩
  obtain rfl : z = f * (2 * y * f ^ 3) * w := mul_left_cancel₀ hk (by rw [ez]; ring)
  refine ⟨x, y, h, hz, mul_left_cancel₀ (pow_ne_zero 3 hk) (by rw [eG]; ring),
    mul_left_cancel₀ (mul_ne_zero h2 hk) ?_, mul_left_cancel₀ (pow_ne_zero 2 hk) ?_,
    mul_left_cancel₀ (pow_ne_zero 2 hk) ?_⟩
  · linear_combination (2 * y) * eL - (2 * y * k * w) * hL
  · linear_combination -eD
  · linear_combination -eX

/-- The scaled state with a doubling begun: the double is there after one product. -/
theorem Rep.aheadSq.over (h2 : (2 : F) ≠ 0) (h : Rep.aheadSq P U n B G z) :
    Over (P + P) (3 * z) (12 * (B - U)) (-(108 * (2 * U * n + 8 * G))) ∧ z ≠ 0 := by
  obtain ⟨x, y, h, hz, hL, rfl, hU, hG⟩ := h
  have hL' : 2 * y * (-(2 * n)) = (3 * x ^ 2 + a) * z := by linear_combination -hL
  have hy := y_ne h hz hL'
  obtain ⟨l, hn⟩ : ∃ l, -(2 * n) = l * z := ⟨-(2 * n) / z, by field_simp⟩
  have hl : l * (2 * y) = 3 * x ^ 2 + a := mul_right_cancel₀ hz (by linear_combination hL' - 2 * y * hn)
  refine ⟨⟨_, _, h.double hy hl, ?_, ?_⟩, hz⟩
  · linear_combination (-6) * hU + 9 * (-(2 * n) + l * z) * hn
  · linear_combination (-108 * n) * hU - 54 * hG
      + (162 * x * z ^ 2 - 54 * ((2 * n) ^ 2 - 2 * n * (l * z) + (l * z) ^ 2)) * hn

theorem Over.aheadSq (h2 : (2 : F) ≠ 0) (h : Over P f X₁ N₁) (hL : 2 * (3 * X₁ ^ 2 + a * f ^ 4) = L₂)
    (s k : F) (hk : k ≠ 0) (hz : z ≠ 0) (ez : k * z = f * N₁ * s) (en : 4 * k * n = -(L₂ * s))
    (eB : B = n ^ 2) (eU : k ^ 2 * (2 * U + 4 * B) = 3 * X₁ * N₁ ^ 2 * s ^ 2)
    (eG : 32 * k ^ 3 * G = N₁ ^ 4 * s ^ 3) : Rep.aheadSq P U n B G z := by
  obtain ⟨x, y, h, rfl, rfl⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w, s = k * w := ⟨s / k, by field_simp⟩
  obtain rfl : z = f * (2 * y * f ^ 3) * w := mul_left_cancel₀ hk (by rw [ez]; ring)
  refine ⟨x, y, h, hz, mul_left_cancel₀ hk ?_, eB, mul_left_cancel₀ (pow_ne_zero 2 hk) ?_,
    mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero 3 hk)) ?_⟩
  · linear_combination y * en + (y * k * w) * hL
  · linear_combination eU
  · linear_combination eG

end

end NistP
