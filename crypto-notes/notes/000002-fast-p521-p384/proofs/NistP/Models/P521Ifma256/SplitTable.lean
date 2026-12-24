import NistP.Formulas.Doubling.PlaneMultiples4p7m1s
import NistP.Models.Link.Lemmas
/-!
# The odd multiples up to 31 P over one known denominator, from four states of the slope plane, a = -3

`P` and `3 P` are read off the first state; `Q`, `2 Q`, `3 Q` and `4 Q` off the fourth, taken times `n0` (in the chain of doublings `Q = 8 P`).  `J` brings the first two over the denominator `Z` of
the others.  `Z` is not known, but its cube and fourth power are, so the sums come out over `F = -Z ^ 4 E g / 9`, where `E` is the product of the eight differences of x-coordinates and `g` is any factor.
-/
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace NistP.Formulas.split_table
open NistP.Link.Lemmas

variable {𝔽 : Type*}

def prog : Slp where
  nIn := 11
  lines := [
    .add (.add (.var 2) (.var 0)) (.var 1),  -- H0 = (s0 + e0) + t0
    .add (.var 1) (.var 11),  -- l0 = t0 + H0
    .mul (.var 1) (.var 2),  -- a0 = t0 s0
    .mul (.var 1) (.var 11),  -- b0 = t0 H0
    .mul (.var 3) (.var 8),  -- s = n0 s3
    .mul (.var 3) (.var 7),  -- t = n0 t3
    .mul (.var 3) (.add (.add (.var 8) (.var 6)) (.var 7)),  -- H = n0 ((s3 + e3) + t3)
    .mul (.var 3) (.var 9),  -- h = n0 n3
    .mul (.mul (.var 0) (.var 4)) (.mul (.var 5) (.var 9)),  -- J = (e0 e1) (e2 n3)
    .sq (.var 19),  -- JJ = J^2
    .mul (.var 20) (.var 19),  -- JJJ = JJ J
    .add (.sq (.var 12)) (.smul 4 (.var 13)),  -- u1 = l0^2 + (4 a0)
    .sub (.var 22) (.smul 12 (.var 14)),  -- u3 = u1 - (12 b0)
    .mul (.var 22) (.var 20),  -- X1 = u1 JJ
    .mul (.var 23) (.var 20),  -- X3 = u3 JJ
    .mul (.mul (.var 14) (.var 2)) (.var 21),  -- Y1 = (b0 s0) JJJ
    .mul (.mul (.var 0) (.var 14)) (.var 21),  -- Y3 = (e0 b0) JJJ
    .add (.var 16) (.var 17),  -- l = t + H
    .sub (.sub (.var 17) (.var 15)) (.var 16),  -- e = (H - s) - t
    .mul (.var 15) (.var 16),  -- p = s t
    .mul (.var 16) (.var 17),  -- q = t H
    .mul (.var 29) (.var 15),  -- r = e s
    .sq (.var 28),  -- ll = l^2
    .add (.var 33) (.smul 4 (.var 30)),  -- X8 = ll + (4 p)
    .sub (.var 34) (.smul 12 (.var 31)),  -- X24 = X8 - (12 q)
    .sub (.var 33) (.smul 8 (.var 30)),  -- X16 = ll - (8 p)
    .sub (.var 36) (.smul 12 (.var 32)),  -- X32 = X16 - (12 r)
    .mul (.var 15) (.var 31),  -- Y8 = s q
    .mul (.var 30) (.var 16),  -- Y16 = p t
    .mul (.var 29) (.var 31),  -- Y24 = e q
    .sub (.mul (.var 32) (.sub (.smul 2 (.var 15)) (.var 28))) (.var 39),  -- Y32 = (r ((2 s) - l)) - Y16
    .mul (.mul (.sq (.var 18)) (.var 18)) (.var 8),  -- z3 = (h^2 h) s3
    .sub (.sq (.var 34)) (.smul 24 (.mul (.var 28) (.var 38))),  -- z4 = X8^2 - (24 (l Y8))
    .sub (.var 34) (.var 24),  -- d8_1 = X8 - X1
    .sub (.var 34) (.var 25),  -- d8_3 = X8 - X3
    .sub (.var 36) (.var 24),  -- d16_1 = X16 - X1
    .sub (.var 36) (.var 25),  -- d16_3 = X16 - X3
    .sub (.var 35) (.var 24),  -- d24_1 = X24 - X1
    .sub (.var 35) (.var 25),  -- d24_3 = X24 - X3
    .sub (.var 37) (.var 24),  -- d32_1 = X32 - X1
    .sub (.var 37) (.var 25),  -- d32_3 = X32 - X3
    .mul (.var 44) (.var 45),  -- E1_0 = d8_1 d8_3
    .mul (.var 46) (.var 47),  -- E1_1 = d16_1 d16_3
    .mul (.var 48) (.var 49),  -- E1_2 = d24_1 d24_3
    .mul (.var 50) (.var 51),  -- E1_3 = d32_1 d32_3
    .mul (.var 52) (.var 53),  -- E2_0 = E1_0 E1_1
    .mul (.var 54) (.var 55),  -- E2_1 = E1_2 E1_3
    .mul (.var 56) (.var 57),  -- E = E2_0 E2_1
    .neg (.mul (.mul (.var 43) (.var 58)) (.var 10)),  -- F = -((z4 E) g)
    .mul (.var 42) (.var 10),  -- c0 = z3 g
    .smul 864 (.var 60),  -- c = 864 c0
    .mul (.var 61) (.var 58),  -- T = c E
    .mul (.mul (.smul 2 (.var 60)) (.var 58)) (.var 62),  -- T2 = ((2 c0) E) T
    .mul (.var 63) (.var 62),  -- T3 = T2 T
    .mul (.var 61) (.var 57),  -- o2_0 = c E2_1
    .mul (.var 61) (.var 56),  -- o2_1 = c E2_0
    .mul (.var 65) (.var 53),  -- o1_0 = o2_0 E1_1
    .mul (.var 65) (.var 52),  -- o1_1 = o2_0 E1_0
    .mul (.var 66) (.var 55),  -- o1_2 = o2_1 E1_3
    .mul (.var 66) (.var 54),  -- o1_3 = o2_1 E1_2
    .mul (.var 67) (.var 45),  -- o0_0 = o1_0 d8_3
    .mul (.var 67) (.var 44),  -- o0_1 = o1_0 d8_1
    .mul (.var 68) (.var 47),  -- o0_2 = o1_1 d16_3
    .mul (.var 68) (.var 46),  -- o0_3 = o1_1 d16_1
    .mul (.var 69) (.var 49),  -- o0_4 = o1_2 d24_3
    .mul (.var 69) (.var 48),  -- o0_5 = o1_2 d24_1
    .mul (.var 70) (.var 51),  -- o0_6 = o1_3 d32_3
    .mul (.var 70) (.var 50),  -- o0_7 = o1_3 d32_1
    .mul (.var 24) (.var 63),  -- x1 = X1 T2
    .mul (.var 25) (.var 63),  -- x3 = X3 T2
    .mul (.var 34) (.var 63),  -- x8 = X8 T2
    .mul (.var 35) (.var 63),  -- x24 = X24 T2
    .mul (.var 36) (.var 63),  -- x16 = X16 T2
    .mul (.var 37) (.var 63),  -- x32 = X32 T2
    .neg (.mul (.var 26) (.var 64)),  -- y1 = -(Y1 T3)
    .neg (.mul (.var 27) (.var 64)),  -- y3 = -(Y3 T3)
    .mul (.add (.var 38) (.var 26)) (.var 71),  -- m7 = (Y8 + Y1) o0_0
    .sub (.sq (.var 87)) (.add (.var 81) (.var 79)),  -- x7 = m7^2 - (x8 + x1)
    .add (.mul (.var 87) (.sub (.var 88) (.var 79))) (.var 85),  -- y7 = (m7 (x7 - x1)) + y1
    .mul (.sub (.var 38) (.var 26)) (.var 71),  -- m9 = (Y8 - Y1) o0_0
    .sub (.sq (.var 90)) (.add (.var 81) (.var 79)),  -- x9 = m9^2 - (x8 + x1)
    .sub (.mul (.var 90) (.sub (.var 91) (.var 79))) (.var 85),  -- y9 = (m9 (x9 - x1)) - y1
    .mul (.add (.var 38) (.var 27)) (.var 72),  -- m5 = (Y8 + Y3) o0_1
    .sub (.sq (.var 93)) (.add (.var 81) (.var 80)),  -- x5 = m5^2 - (x8 + x3)
    .add (.mul (.var 93) (.sub (.var 94) (.var 80))) (.var 86),  -- y5 = (m5 (x5 - x3)) + y3
    .mul (.sub (.var 38) (.var 27)) (.var 72),  -- m11 = (Y8 - Y3) o0_1
    .sub (.sq (.var 96)) (.add (.var 81) (.var 80)),  -- x11 = m11^2 - (x8 + x3)
    .sub (.mul (.var 96) (.sub (.var 97) (.var 80))) (.var 86),  -- y11 = (m11 (x11 - x3)) - y3
    .mul (.add (.var 39) (.var 26)) (.var 73),  -- m15 = (Y16 + Y1) o0_2
    .sub (.sq (.var 99)) (.add (.var 83) (.var 79)),  -- x15 = m15^2 - (x16 + x1)
    .add (.mul (.var 99) (.sub (.var 100) (.var 79))) (.var 85),  -- y15 = (m15 (x15 - x1)) + y1
    .mul (.sub (.var 39) (.var 26)) (.var 73),  -- m17 = (Y16 - Y1) o0_2
    .sub (.sq (.var 102)) (.add (.var 83) (.var 79)),  -- x17 = m17^2 - (x16 + x1)
    .sub (.mul (.var 102) (.sub (.var 103) (.var 79))) (.var 85),  -- y17 = (m17 (x17 - x1)) - y1
    .mul (.add (.var 39) (.var 27)) (.var 74),  -- m13 = (Y16 + Y3) o0_3
    .sub (.sq (.var 105)) (.add (.var 83) (.var 80)),  -- x13 = m13^2 - (x16 + x3)
    .add (.mul (.var 105) (.sub (.var 106) (.var 80))) (.var 86),  -- y13 = (m13 (x13 - x3)) + y3
    .mul (.sub (.var 39) (.var 27)) (.var 74),  -- m19 = (Y16 - Y3) o0_3
    .sub (.sq (.var 108)) (.add (.var 83) (.var 80)),  -- x19 = m19^2 - (x16 + x3)
    .sub (.mul (.var 108) (.sub (.var 109) (.var 80))) (.var 86),  -- y19 = (m19 (x19 - x3)) - y3
    .mul (.add (.var 40) (.var 26)) (.var 75),  -- m23 = (Y24 + Y1) o0_4
    .sub (.sq (.var 111)) (.add (.var 82) (.var 79)),  -- x23 = m23^2 - (x24 + x1)
    .add (.mul (.var 111) (.sub (.var 112) (.var 79))) (.var 85),  -- y23 = (m23 (x23 - x1)) + y1
    .mul (.sub (.var 40) (.var 26)) (.var 75),  -- m25 = (Y24 - Y1) o0_4
    .sub (.sq (.var 114)) (.add (.var 82) (.var 79)),  -- x25 = m25^2 - (x24 + x1)
    .sub (.mul (.var 114) (.sub (.var 115) (.var 79))) (.var 85),  -- y25 = (m25 (x25 - x1)) - y1
    .mul (.add (.var 40) (.var 27)) (.var 76),  -- m21 = (Y24 + Y3) o0_5
    .sub (.sq (.var 117)) (.add (.var 82) (.var 80)),  -- x21 = m21^2 - (x24 + x3)
    .add (.mul (.var 117) (.sub (.var 118) (.var 80))) (.var 86),  -- y21 = (m21 (x21 - x3)) + y3
    .mul (.sub (.var 40) (.var 27)) (.var 76),  -- m27 = (Y24 - Y3) o0_5
    .sub (.sq (.var 120)) (.add (.var 82) (.var 80)),  -- x27 = m27^2 - (x24 + x3)
    .sub (.mul (.var 120) (.sub (.var 121) (.var 80))) (.var 86),  -- y27 = (m27 (x27 - x3)) - y3
    .mul (.add (.var 41) (.var 26)) (.var 77),  -- m31 = (Y32 + Y1) o0_6
    .sub (.sq (.var 123)) (.add (.var 84) (.var 79)),  -- x31 = m31^2 - (x32 + x1)
    .add (.mul (.var 123) (.sub (.var 124) (.var 79))) (.var 85),  -- y31 = (m31 (x31 - x1)) + y1
    .mul (.add (.var 41) (.var 27)) (.var 78),  -- m29 = (Y32 + Y3) o0_7
    .sub (.sq (.var 126)) (.add (.var 84) (.var 80)),  -- x29 = m29^2 - (x32 + x3)
    .add (.mul (.var 126) (.sub (.var 127) (.var 80))) (.var 86)  -- y29 = (m29 (x29 - x3)) + y3
  ]
  outs := [79, 85, 80, 86, 94, 95, 88, 89, 91, 92, 97, 98, 106, 107, 100, 101, 103, 104, 109, 110, 118, 119, 112, 113, 115, 116, 121, 122, 127, 128, 124, 125, 59]

section
variable [Add 𝔽] [Sub 𝔽] [Neg 𝔽] [Mul 𝔽] [IntCast 𝔽]

theorem lines {e0 t0 s0 n0 e1 e2 e3 t3 s3 n3 g x1 y1 x3 y3 x5 y5 x7 y7 x9 y9 x11 y11 x13 y13 x15 y15 x17 y17 x19 y19 x21 y21 x23 y23 x25 y25 x27 y27 x29 y29 x31 y31 F : 𝔽}
    (ε : prog.eval [e0, t0, s0, n0, e1, e2, e3, t3, s3, n3, g] = [x1, y1, x3, y3, x5, y5, x7, y7, x9, y9, x11, y11, x13, y13, x15, y15, x17, y17, x19, y19, x21, y21, x23, y23, x25, y25, x27, y27, x29, y29, x31, y31, F]) {Γ : Prop}
    (κ :
      ∀ H0, H0 = ((s0 + e0) + t0) →
      ∀ l0, l0 = (t0 + H0) →
      ∀ a0, a0 = (t0 * s0) →
      ∀ b0, b0 = (t0 * H0) →
      ∀ s, s = (n0 * s3) →
      ∀ t, t = (n0 * t3) →
      ∀ H, H = (n0 * ((s3 + e3) + t3)) →
      ∀ h, h = (n0 * n3) →
      ∀ J, J = ((e0 * e1) * (e2 * n3)) →
      ∀ JJ, JJ = (J * J) →
      ∀ JJJ, JJJ = (JJ * J) →
      ∀ u1, u1 = ((l0 * l0) + (((4 : ℤ) : 𝔽) * a0)) →
      ∀ u3, u3 = (u1 - (((12 : ℤ) : 𝔽) * b0)) →
      ∀ X1, X1 = (u1 * JJ) →
      ∀ X3, X3 = (u3 * JJ) →
      ∀ Y1, Y1 = ((b0 * s0) * JJJ) →
      ∀ Y3, Y3 = ((e0 * b0) * JJJ) →
      ∀ l, l = (t + H) →
      ∀ e, e = ((H - s) - t) →
      ∀ p, p = (s * t) →
      ∀ q, q = (t * H) →
      ∀ r, r = (e * s) →
      ∀ ll, ll = (l * l) →
      ∀ X8, X8 = (ll + (((4 : ℤ) : 𝔽) * p)) →
      ∀ X24, X24 = (X8 - (((12 : ℤ) : 𝔽) * q)) →
      ∀ X16, X16 = (ll - (((8 : ℤ) : 𝔽) * p)) →
      ∀ X32, X32 = (X16 - (((12 : ℤ) : 𝔽) * r)) →
      ∀ Y8, Y8 = (s * q) →
      ∀ Y16, Y16 = (p * t) →
      ∀ Y24, Y24 = (e * q) →
      ∀ Y32, Y32 = ((r * ((((2 : ℤ) : 𝔽) * s) - l)) - Y16) →
      ∀ z3, z3 = (((h * h) * h) * s3) →
      ∀ z4, z4 = ((X8 * X8) - (((24 : ℤ) : 𝔽) * (l * Y8))) →
      ∀ d8_1, d8_1 = (X8 - X1) →
      ∀ d8_3, d8_3 = (X8 - X3) →
      ∀ d16_1, d16_1 = (X16 - X1) →
      ∀ d16_3, d16_3 = (X16 - X3) →
      ∀ d24_1, d24_1 = (X24 - X1) →
      ∀ d24_3, d24_3 = (X24 - X3) →
      ∀ d32_1, d32_1 = (X32 - X1) →
      ∀ d32_3, d32_3 = (X32 - X3) →
      ∀ E1_0, E1_0 = (d8_1 * d8_3) →
      ∀ E1_1, E1_1 = (d16_1 * d16_3) →
      ∀ E1_2, E1_2 = (d24_1 * d24_3) →
      ∀ E1_3, E1_3 = (d32_1 * d32_3) →
      ∀ E2_0, E2_0 = (E1_0 * E1_1) →
      ∀ E2_1, E2_1 = (E1_2 * E1_3) →
      ∀ E, E = (E2_0 * E2_1) →
      ∀ τF, τF = (-((z4 * E) * g)) →
      ∀ c0, c0 = (z3 * g) →
      ∀ c, c = (((864 : ℤ) : 𝔽) * c0) →
      ∀ T, T = (c * E) →
      ∀ T2, T2 = (((((2 : ℤ) : 𝔽) * c0) * E) * T) →
      ∀ T3, T3 = (T2 * T) →
      ∀ o2_0, o2_0 = (c * E2_1) →
      ∀ o2_1, o2_1 = (c * E2_0) →
      ∀ o1_0, o1_0 = (o2_0 * E1_1) →
      ∀ o1_1, o1_1 = (o2_0 * E1_0) →
      ∀ o1_2, o1_2 = (o2_1 * E1_3) →
      ∀ o1_3, o1_3 = (o2_1 * E1_2) →
      ∀ o0_0, o0_0 = (o1_0 * d8_3) →
      ∀ o0_1, o0_1 = (o1_0 * d8_1) →
      ∀ o0_2, o0_2 = (o1_1 * d16_3) →
      ∀ o0_3, o0_3 = (o1_1 * d16_1) →
      ∀ o0_4, o0_4 = (o1_2 * d24_3) →
      ∀ o0_5, o0_5 = (o1_2 * d24_1) →
      ∀ o0_6, o0_6 = (o1_3 * d32_3) →
      ∀ o0_7, o0_7 = (o1_3 * d32_1) →
      ∀ τx1, τx1 = (X1 * T2) →
      ∀ τx3, τx3 = (X3 * T2) →
      ∀ x8, x8 = (X8 * T2) →
      ∀ x24, x24 = (X24 * T2) →
      ∀ x16, x16 = (X16 * T2) →
      ∀ x32, x32 = (X32 * T2) →
      ∀ τy1, τy1 = (-(Y1 * T3)) →
      ∀ τy3, τy3 = (-(Y3 * T3)) →
      ∀ m7, m7 = ((Y8 + Y1) * o0_0) →
      ∀ τx7, τx7 = ((m7 * m7) - (x8 + τx1)) →
      ∀ τy7, τy7 = ((m7 * (τx7 - τx1)) + τy1) →
      ∀ m9, m9 = ((Y8 - Y1) * o0_0) →
      ∀ τx9, τx9 = ((m9 * m9) - (x8 + τx1)) →
      ∀ τy9, τy9 = ((m9 * (τx9 - τx1)) - τy1) →
      ∀ m5, m5 = ((Y8 + Y3) * o0_1) →
      ∀ τx5, τx5 = ((m5 * m5) - (x8 + τx3)) →
      ∀ τy5, τy5 = ((m5 * (τx5 - τx3)) + τy3) →
      ∀ m11, m11 = ((Y8 - Y3) * o0_1) →
      ∀ τx11, τx11 = ((m11 * m11) - (x8 + τx3)) →
      ∀ τy11, τy11 = ((m11 * (τx11 - τx3)) - τy3) →
      ∀ m15, m15 = ((Y16 + Y1) * o0_2) →
      ∀ τx15, τx15 = ((m15 * m15) - (x16 + τx1)) →
      ∀ τy15, τy15 = ((m15 * (τx15 - τx1)) + τy1) →
      ∀ m17, m17 = ((Y16 - Y1) * o0_2) →
      ∀ τx17, τx17 = ((m17 * m17) - (x16 + τx1)) →
      ∀ τy17, τy17 = ((m17 * (τx17 - τx1)) - τy1) →
      ∀ m13, m13 = ((Y16 + Y3) * o0_3) →
      ∀ τx13, τx13 = ((m13 * m13) - (x16 + τx3)) →
      ∀ τy13, τy13 = ((m13 * (τx13 - τx3)) + τy3) →
      ∀ m19, m19 = ((Y16 - Y3) * o0_3) →
      ∀ τx19, τx19 = ((m19 * m19) - (x16 + τx3)) →
      ∀ τy19, τy19 = ((m19 * (τx19 - τx3)) - τy3) →
      ∀ m23, m23 = ((Y24 + Y1) * o0_4) →
      ∀ τx23, τx23 = ((m23 * m23) - (x24 + τx1)) →
      ∀ τy23, τy23 = ((m23 * (τx23 - τx1)) + τy1) →
      ∀ m25, m25 = ((Y24 - Y1) * o0_4) →
      ∀ τx25, τx25 = ((m25 * m25) - (x24 + τx1)) →
      ∀ τy25, τy25 = ((m25 * (τx25 - τx1)) - τy1) →
      ∀ m21, m21 = ((Y24 + Y3) * o0_5) →
      ∀ τx21, τx21 = ((m21 * m21) - (x24 + τx3)) →
      ∀ τy21, τy21 = ((m21 * (τx21 - τx3)) + τy3) →
      ∀ m27, m27 = ((Y24 - Y3) * o0_5) →
      ∀ τx27, τx27 = ((m27 * m27) - (x24 + τx3)) →
      ∀ τy27, τy27 = ((m27 * (τx27 - τx3)) - τy3) →
      ∀ m31, m31 = ((Y32 + Y1) * o0_6) →
      ∀ τx31, τx31 = ((m31 * m31) - (x32 + τx1)) →
      ∀ τy31, τy31 = ((m31 * (τx31 - τx1)) + τy1) →
      ∀ m29, m29 = ((Y32 + Y3) * o0_7) →
      ∀ τx29, τx29 = ((m29 * m29) - (x32 + τx3)) →
      ∀ τy29, τy29 = ((m29 * (τx29 - τx3)) + τy3) →
      x1 = τx1 → y1 = τy1 → x3 = τx3 → y3 = τy3 → x5 = τx5 → y5 = τy5 → x7 = τx7 → y7 = τy7 → x9 = τx9 → y9 = τy9 → x11 = τx11 → y11 = τy11 → x13 = τx13 → y13 = τy13 → x15 = τx15 → y15 = τy15 → x17 = τx17 → y17 = τy17 → x19 = τx19 → y19 = τy19 → x21 = τx21 → y21 = τy21 → x23 = τx23 → y23 = τy23 → x25 = τx25 → y25 = τy25 → x27 = τx27 → y27 = τy27 → x29 = τx29 → y29 = τy29 → x31 = τx31 → y31 = τy31 → F = τF → Γ) : Γ :=
  Slp.elimF prog ε (by kernel_exact κ)

end

variable [Field 𝔽] [DecidableEq 𝔽]

theorem four (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0) {a b e t s k H l : 𝔽} {P : Pt a b} (π : Rep.plane P e t s k) (hH : H = s + e + t) (hl : l = t + H) :
    Rep.jac P (3 * (l * l + 4 * (s * t))) (108 * (s * (t * H))) (6 * k) ∧
    Rep.jac ((2 : ℤ) • P) (3 * (l * l - 8 * (s * t))) (108 * (s * t * t)) (6 * k) ∧
    Rep.jac ((3 : ℤ) • P) (3 * (l * l + 4 * (s * t) - 12 * (t * H))) (108 * (e * (t * H))) (6 * k) ∧
    Rep.jac ((4 : ℤ) • P) (3 * (l * l - 8 * (s * t) - 12 * (e * s))) (108 * (e * s * (2 * s - l) - s * t * t)) (6 * k) := by
  obtain ⟨_, _, _, _, _, _, _, _, ε⟩ := plane_multiples_4p_7m1s.shape (e + t) t s
  obtain ⟨p1, p2, p3, p4⟩ := plane_multiples_4p_7m1s.correct h₂ h₃ π rfl ε rfl
  refine plane_multiples_4p_7m1s.lines ε fun _ _ _ _ _ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 => ?_
  subst hl hH c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  exact ⟨jac_same p1 (by ring) (by ring) rfl, jac_same p2 (by ring) (by ring) rfl, jac_same p3 (by ring) (by ring) rfl, jac_same p4 (by ring) (by ring) rfl⟩

/-- The chord from the denominator `Z` to `-Z t`. -/
theorem sum_over (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0) {a b XA YA XB YB Z t c u x y F : 𝔽} {A B : Pt a b}
    (hA : Rep.jac A (3 * XA) (108 * YA) Z) (hB : Rep.jac B (3 * XB) (108 * YB) Z) (ht : t ≠ 0) (hF : F = -(Z * t))
    (hc : 36 * t = (XB - XA) * c) (hu : u = (YB - YA) * c) (hx : x = u * u - 3 * (XB + XA) * t ^ 2)
    (hy : y = u * (x - 3 * XA * t ^ 2) + 108 * YA * t ^ 3) : Rep.jac (B + A) x y F := by
  obtain ⟨i, hi⟩ : ∃ i : 𝔽, 108 * i = 1 :=
    ⟨_, mul_inv_cancel₀ (by rw [show (108 : 𝔽) = 2 ^ 2 * 3 ^ 3 by norm_num]; exact mul_ne_zero (pow_ne_zero 2 h₂) (pow_ne_zero 3 h₃))⟩
  have hz := mul_ne_zero hA.over.2 ht
  obtain ⟨x', y', h, ex, ey⟩ := (Over.chord h₂ hA.over.1 hB.over.1 (-(c * i)) t (2 * u) (X := x) (N := -(2 * y)) hz rfl
    (by linear_combination 3 * i * hc - t * hi) (by linear_combination 2 * hu - 2 * (YB - YA) * c * hi)
    (by linear_combination 4 * hx) (by linear_combination (-2) * hy)).1
  exact ⟨x', y', add_comm A B ▸ h, hF ▸ neg_ne_zero.2 hz, by rw [hF]; linear_combination ex,
    mul_left_cancel₀ h₂ (by rw [hF]; linear_combination -ey)⟩

theorem diff_over (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0) {a b XA YA XB YB Z t c u x y F : 𝔽} {A B : Pt a b}
    (hA : Rep.jac A (3 * XA) (108 * YA) Z) (hB : Rep.jac B (3 * XB) (108 * YB) Z) (ht : t ≠ 0) (hF : F = -(Z * t))
    (hc : 36 * t = (XB - XA) * c) (hu : u = (YB + YA) * c) (hx : x = u * u - 3 * (XB + XA) * t ^ 2)
    (hy : y = u * (x - 3 * XA * t ^ 2) - 108 * YA * t ^ 3) : Rep.jac (B - A) x y F := by
  rw [sub_eq_add_neg]
  exact sum_over h₂ h₃ (YA := -YA) (jac_neg (jac_same hA rfl (by ring) rfl)) hB ht hF hc (by rw [hu]; ring) hx (by rw [hy]; ring)

/-- STATUS: from states of the slope plane for `P` and `Q` whose scales are related as those of a state and its third successor, the program gives
`P`, `3 P` and the sums and differences of these with `Q`, `2 Q`, `3 Q`, `4 Q` (of the last the differences only) over one denominator,
if `g ≠ 0` and `j Q ≠ ± P`, `j Q ≠ ± 3 P` for `j = 1, .., 4`. -/
theorem correct (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0)
    {b e0 t0 s0 n0 e1 e2 e3 t3 s3 n3 g k0 k3 x1 y1 x3 y3 x5 y5 x7 y7 x9 y9 x11 y11 x13 y13 x15 y15 x17 y17 x19 y19 x21 y21 x23 y23 x25 y25 x27 y27 x29 y29 x31 y31 F : 𝔽}
    {P Q : Pt (-3 : 𝔽) b}
    (π_P : Rep.planeEta P e0 t0 s0 n0 k0)
    (π_Q : Rep.planeEta Q e3 t3 s3 n3 k3)
    (ν_0 : g ≠ 0)
    (ω_0 : n0 * k3 = k0 * e0 * e1 * e2 * n3)
    (ε : prog.eval [e0, t0, s0, n0, e1, e2, e3, t3, s3, n3, g] = [x1, y1, x3, y3, x5, y5, x7, y7, x9, y9, x11, y11, x13, y13, x15, y15, x17, y17, x19, y19, x21, y21, x23, y23, x25, y25, x27, y27, x29, y29, x31, y31, F])
    (ξ_0 : Q ≠ P)
    (ξ_1 : Q ≠ -P)
    (ξ_2 : Q ≠ (3 : ℤ) • P)
    (ξ_3 : Q ≠ (-3 : ℤ) • P)
    (ξ_4 : (2 : ℤ) • Q ≠ P)
    (ξ_5 : (2 : ℤ) • Q ≠ -P)
    (ξ_6 : (2 : ℤ) • Q ≠ (3 : ℤ) • P)
    (ξ_7 : (2 : ℤ) • Q ≠ (-3 : ℤ) • P)
    (ξ_8 : (3 : ℤ) • Q ≠ P)
    (ξ_9 : (3 : ℤ) • Q ≠ -P)
    (ξ_10 : (3 : ℤ) • Q ≠ (3 : ℤ) • P)
    (ξ_11 : (3 : ℤ) • Q ≠ (-3 : ℤ) • P)
    (ξ_12 : (4 : ℤ) • Q ≠ P)
    (ξ_13 : (4 : ℤ) • Q ≠ -P)
    (ξ_14 : (4 : ℤ) • Q ≠ (3 : ℤ) • P)
    (ξ_15 : (4 : ℤ) • Q ≠ (-3 : ℤ) • P) :
    Rep.jac (P : Pt (-3 : 𝔽) b) x1 y1 F ∧
    Rep.jac ((3 : ℤ) • P : Pt (-3 : 𝔽) b) x3 y3 F ∧
    Rep.jac (Q - (3 : ℤ) • P : Pt (-3 : 𝔽) b) x5 y5 F ∧
    Rep.jac (Q - P : Pt (-3 : 𝔽) b) x7 y7 F ∧
    Rep.jac (Q + P : Pt (-3 : 𝔽) b) x9 y9 F ∧
    Rep.jac (Q + (3 : ℤ) • P : Pt (-3 : 𝔽) b) x11 y11 F ∧
    Rep.jac ((2 : ℤ) • Q - (3 : ℤ) • P : Pt (-3 : 𝔽) b) x13 y13 F ∧
    Rep.jac ((2 : ℤ) • Q - P : Pt (-3 : 𝔽) b) x15 y15 F ∧
    Rep.jac ((2 : ℤ) • Q + P : Pt (-3 : 𝔽) b) x17 y17 F ∧
    Rep.jac ((2 : ℤ) • Q + (3 : ℤ) • P : Pt (-3 : 𝔽) b) x19 y19 F ∧
    Rep.jac ((3 : ℤ) • Q - (3 : ℤ) • P : Pt (-3 : 𝔽) b) x21 y21 F ∧
    Rep.jac ((3 : ℤ) • Q - P : Pt (-3 : 𝔽) b) x23 y23 F ∧
    Rep.jac ((3 : ℤ) • Q + P : Pt (-3 : 𝔽) b) x25 y25 F ∧
    Rep.jac ((3 : ℤ) • Q + (3 : ℤ) • P : Pt (-3 : 𝔽) b) x27 y27 F ∧
    Rep.jac ((4 : ℤ) • Q - (3 : ℤ) • P : Pt (-3 : 𝔽) b) x29 y29 F ∧
    Rep.jac ((4 : ℤ) • Q - P : Pt (-3 : 𝔽) b) x31 y31 F := by
  refine lines ε ?_
  intro H0 ε_H0 l0 ε_l0 a0 ε_a0 b0 ε_b0 s ε_s t ε_t H ε_H h ε_h J ε_J JJ ε_JJ JJJ ε_JJJ u1 ε_u1 u3 ε_u3 X1 ε_X1 X3 ε_X3 Y1 ε_Y1 Y3 ε_Y3 l ε_l e ε_e p ε_p q ε_q r ε_r ll ε_ll X8 ε_X8 X24 ε_X24 X16 ε_X16 X32 ε_X32 Y8 ε_Y8 Y16 ε_Y16 Y24 ε_Y24 Y32 ε_Y32 z3 ε_z3 z4 ε_z4 d8_1 ε_d8_1 d8_3 ε_d8_3 d16_1 ε_d16_1 d16_3 ε_d16_3 d24_1 ε_d24_1 d24_3 ε_d24_3 d32_1 ε_d32_1 d32_3 ε_d32_3 E1_0 ε_E1_0 E1_1 ε_E1_1 E1_2 ε_E1_2 E1_3 ε_E1_3 E2_0 ε_E2_0 E2_1 ε_E2_1 E ε_E τF ε_F c0 ε_c0 c ε_c T ε_T T2 ε_T2 T3 ε_T3 o2_0 ε_o2_0 o2_1 ε_o2_1 o1_0 ε_o1_0 o1_1 ε_o1_1 o1_2 ε_o1_2 o1_3 ε_o1_3 o0_0 ε_o0_0 o0_1 ε_o0_1 o0_2 ε_o0_2 o0_3 ε_o0_3 o0_4 ε_o0_4 o0_5 ε_o0_5 o0_6 ε_o0_6 o0_7 ε_o0_7 τx1 ε_x1 τx3 ε_x3 x8 ε_x8 x24 ε_x24 x16 ε_x16 x32 ε_x32 τy1 ε_y1 τy3 ε_y3 m7 ε_m7 τx7 ε_x7 τy7 ε_y7 m9 ε_m9 τx9 ε_x9 τy9 ε_y9 m5 ε_m5 τx5 ε_x5 τy5 ε_y5 m11 ε_m11 τx11 ε_x11 τy11 ε_y11 m15 ε_m15 τx15 ε_x15 τy15 ε_y15 m17 ε_m17 τx17 ε_x17 τy17 ε_y17 m13 ε_m13 τx13 ε_x13 τy13 ε_y13 m19 ε_m19 τx19 ε_x19 τy19 ε_y19 m23 ε_m23 τx23 ε_x23 τy23 ε_y23 m25 ε_m25 τx25 ε_x25 τy25 ε_y25 m21 ε_m21 τx21 ε_x21 τy21 ε_y21 m27 ε_m27 τx27 ε_x27 τy27 ε_y27 m31 ε_m31 τx31 ε_x31 τy31 ε_y31 m29 ε_m29 τx29 ε_x29 τy29 ε_y29 ωx1 ωy1 ωx3 ωy3 ωx5 ωy5 ωx7 ωy7 ωx9 ωy9 ωx11 ωy11 ωx13 ωy13 ωx15 ωy15 ωx17 ωy17 ωx19 ωy19 ωx21 ωy21 ωx23 ωy23 ωx25 ωy25 ωx27 ωy27 ωx29 ωy29 ωx31 ωy31 ωF
  subst ωx1 ωy1 ωx3 ωy3 ωx5 ωy5 ωx7 ωy7 ωx9 ωy9 ωx11 ωy11 ωx13 ωy13 ωx15 ωy15 ωx17 ωy17 ωx19 ωy19 ωx21 ωy21 ωx23 ωy23 ωx25 ωy25 ωx27 ωy27 ωx29 ωy29 ωx31 ωy31 ωF
  simp only [Int.cast_ofNat] at *
  obtain ⟨xP, yP, πP, kP, P1, P2, P3, P4⟩ := π_P
  obtain ⟨xQ, yQ, πQ, kQ, Q1, Q2, Q3, Q4⟩ := π_Q
  have hn : n0 ≠ 0 := fun z => pow_ne_zero 3 kP (by rw [← P4, z]; ring)
  have hk : n0 * k3 ≠ 0 := mul_ne_zero hn kQ
  have hJ : n0 * k3 = k0 * J := by rw [ω_0, ε_J]; ring
  have J0 : J ≠ 0 := right_ne_zero_of_mul (hJ ▸ hk)
  obtain ⟨a1, -, a3, -⟩ := four h₂ h₃ ⟨xP, yP, πP, kP, P1, P2, P3⟩ ε_H0 ε_l0
  have A1 : Rep.jac P (3 * X1) (108 * Y1) (6 * (n0 * k3)) :=
    jac_lift a1 J0 (by rw [ε_X1, ε_u1, ε_a0, ε_JJ]; ring) (by rw [ε_Y1, ε_b0, ε_JJJ, ε_JJ]; ring) (by rw [hJ]; ring)
  have A3 : Rep.jac ((3 : ℤ) • P) (3 * X3) (108 * Y3) (6 * (n0 * k3)) :=
    jac_lift a3 J0 (by rw [ε_X3, ε_u3, ε_u1, ε_a0, ε_b0, ε_JJ]; ring) (by rw [ε_Y3, ε_b0, ε_JJJ, ε_JJ]; ring) (by rw [hJ]; ring)
  have he : e = n0 * e3 := by rw [ε_e, ε_H, ε_s, ε_t]; ring
  have R1 : 12 * xQ * (n0 * k3) ^ 2 = (s + e + 2 * t) ^ 2 + 4 * s * t := by rw [he, ε_s, ε_t]; linear_combination n0 ^ 2 * Q1
  have R3 : 2 * (3 * xQ ^ 2 + -3) * (n0 * k3) ^ 4 = s * t * (s + e + t) * (s + e + 2 * t) := by rw [he, ε_s, ε_t]; linear_combination n0 ^ 4 * Q3
  have hH : H = s + e + t := by rw [ε_e]; ring
  obtain ⟨b1, b2, b3, b4⟩ := four h₂ h₃ ⟨xQ, yQ, πQ, hk, R1, by rw [he, ε_s, ε_t]; linear_combination n0 ^ 3 * Q2, R3⟩ hH ε_l
  have B8 : Rep.jac Q (3 * X8) (108 * Y8) (6 * (n0 * k3)) := jac_same b1 (by rw [ε_X8, ε_ll, ε_p]) (by rw [ε_Y8, ε_q]) rfl
  have B16 : Rep.jac ((2 : ℤ) • Q) (3 * X16) (108 * Y16) (6 * (n0 * k3)) := jac_same b2 (by rw [ε_X16, ε_ll, ε_p]) (by rw [ε_Y16, ε_p]) rfl
  have B24 : Rep.jac ((3 : ℤ) • Q) (3 * X24) (108 * Y24) (6 * (n0 * k3)) :=
    jac_same b3 (by rw [ε_X24, ε_X8, ε_ll, ε_p, ε_q]) (by rw [ε_Y24, ε_q]) rfl
  have B32 : Rep.jac ((4 : ℤ) • Q) (3 * X32) (108 * Y32) (6 * (n0 * k3)) :=
    jac_same b4 (by rw [ε_X32, ε_X16, ε_ll, ε_p, ε_r]) (by rw [ε_Y32, ε_Y16, ε_p, ε_r]) rfl
  have h3 : z3 = (n0 * k3) ^ 3 := by rw [ε_z3, ε_h]; linear_combination n0 ^ 3 * Q4
  have h4 : z4 = 144 * (n0 * k3) ^ 4 := by
    have x8 : X8 = 12 * xQ * (n0 * k3) ^ 2 := by rw [R1, ε_X8, ε_ll, ε_p, ε_l, hH]; ring
    rw [ε_z4, x8, ε_Y8, ε_q, ε_l, hH]; linear_combination 24 * R3
  have d0 : d8_1 ≠ 0 := fun z => jac_diff B8 A1 ξ_0 (ξ_1) (by linear_combination 3 * z - 3 * ε_d8_1)
  have d1 : d8_3 ≠ 0 := fun z => jac_diff B8 A3 ξ_2 (by rwa [← neg_smul]) (by linear_combination 3 * z - 3 * ε_d8_3)
  have d2 : d16_1 ≠ 0 := fun z => jac_diff B16 A1 ξ_4 (ξ_5) (by linear_combination 3 * z - 3 * ε_d16_1)
  have d3 : d16_3 ≠ 0 := fun z => jac_diff B16 A3 ξ_6 (by rwa [← neg_smul]) (by linear_combination 3 * z - 3 * ε_d16_3)
  have d4 : d24_1 ≠ 0 := fun z => jac_diff B24 A1 ξ_8 (ξ_9) (by linear_combination 3 * z - 3 * ε_d24_1)
  have d5 : d24_3 ≠ 0 := fun z => jac_diff B24 A3 ξ_10 (by rwa [← neg_smul]) (by linear_combination 3 * z - 3 * ε_d24_3)
  have d6 : d32_1 ≠ 0 := fun z => jac_diff B32 A1 ξ_12 (ξ_13) (by linear_combination 3 * z - 3 * ε_d32_1)
  have d7 : d32_3 ≠ 0 := fun z => jac_diff B32 A3 ξ_14 (by rwa [← neg_smul]) (by linear_combination 3 * z - 3 * ε_d32_3)
  have hE : E ≠ 0 := by rw [ε_E, ε_E2_0, ε_E2_1, ε_E1_0, ε_E1_1, ε_E1_2, ε_E1_3]; simp only [mul_ne_zero_iff]; exact ⟨⟨⟨d0, d1⟩, d2, d3⟩, ⟨d4, d5⟩, d6, d7⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 24 * z3 * E * g := ⟨_, rfl⟩
  have ht : τ ≠ 0 := by rw [hτ, h3]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by rw [show (24 : 𝔽) = 2 ^ 3 * 3 by norm_num]; exact mul_ne_zero (pow_ne_zero 3 h₂) h₃) (pow_ne_zero 3 hk)) hE) ν_0
  have hF : F = -(6 * (n0 * k3) * τ) := by rw [ε_F, hτ, h3, h4]; ring
  have hT2 : T2 = 3 * τ ^ 2 := by rw [ε_T2, ε_T, ε_c, ε_c0, hτ]; ring
  have hT3 : T3 = 108 * τ ^ 3 := by rw [ε_T3, hT2, ε_T, ε_c, ε_c0, hτ]; ring
  have c0' : 36 * τ = (X8 - X1) * o0_0 := by rw [← ε_d8_1, hτ, ε_o0_0, ε_o1_0, ε_o2_0, ε_c, ε_c0, ε_E, ε_E2_0, ε_E1_0]; ring
  have c1' : 36 * τ = (X8 - X3) * o0_1 := by rw [← ε_d8_3, hτ, ε_o0_1, ε_o1_0, ε_o2_0, ε_c, ε_c0, ε_E, ε_E2_0, ε_E1_0]; ring
  have c2' : 36 * τ = (X16 - X1) * o0_2 := by rw [← ε_d16_1, hτ, ε_o0_2, ε_o1_1, ε_o2_0, ε_c, ε_c0, ε_E, ε_E2_0, ε_E1_1]; ring
  have c3' : 36 * τ = (X16 - X3) * o0_3 := by rw [← ε_d16_3, hτ, ε_o0_3, ε_o1_1, ε_o2_0, ε_c, ε_c0, ε_E, ε_E2_0, ε_E1_1]; ring
  have c4' : 36 * τ = (X24 - X1) * o0_4 := by rw [← ε_d24_1, hτ, ε_o0_4, ε_o1_2, ε_o2_1, ε_c, ε_c0, ε_E, ε_E2_1, ε_E1_2]; ring
  have c5' : 36 * τ = (X24 - X3) * o0_5 := by rw [← ε_d24_3, hτ, ε_o0_5, ε_o1_2, ε_o2_1, ε_c, ε_c0, ε_E, ε_E2_1, ε_E1_2]; ring
  have c6' : 36 * τ = (X32 - X1) * o0_6 := by rw [← ε_d32_1, hτ, ε_o0_6, ε_o1_3, ε_o2_1, ε_c, ε_c0, ε_E, ε_E2_1, ε_E1_3]; ring
  have c7' : 36 * τ = (X32 - X3) * o0_7 := by rw [← ε_d32_3, hτ, ε_o0_7, ε_o1_3, ε_o2_1, ε_c, ε_c0, ε_E, ε_E2_1, ε_E1_3]; ring
  exact ⟨jac_lift A1 (neg_ne_zero.2 ht) (by rw [ε_x1, hT2]; ring) (by rw [ε_y1, hT3]; ring) (by rw [hF]; ring),
    jac_lift A3 (neg_ne_zero.2 ht) (by rw [ε_x3, hT2]; ring) (by rw [ε_y3, hT3]; ring) (by rw [hF]; ring),
    diff_over h₂ h₃ A3 B8 ht hF c1' ε_m5 (by rw [ε_x5, ε_x8, ε_x3, hT2]; ring) (by rw [ε_y5, ε_x3, ε_y3, hT2, hT3]; ring),
    diff_over h₂ h₃ A1 B8 ht hF c0' ε_m7 (by rw [ε_x7, ε_x8, ε_x1, hT2]; ring) (by rw [ε_y7, ε_x1, ε_y1, hT2, hT3]; ring),
    sum_over h₂ h₃ A1 B8 ht hF c0' ε_m9 (by rw [ε_x9, ε_x8, ε_x1, hT2]; ring) (by rw [ε_y9, ε_x1, ε_y1, hT2, hT3]; ring),
    sum_over h₂ h₃ A3 B8 ht hF c1' ε_m11 (by rw [ε_x11, ε_x8, ε_x3, hT2]; ring) (by rw [ε_y11, ε_x3, ε_y3, hT2, hT3]; ring),
    diff_over h₂ h₃ A3 B16 ht hF c3' ε_m13 (by rw [ε_x13, ε_x16, ε_x3, hT2]; ring) (by rw [ε_y13, ε_x3, ε_y3, hT2, hT3]; ring),
    diff_over h₂ h₃ A1 B16 ht hF c2' ε_m15 (by rw [ε_x15, ε_x16, ε_x1, hT2]; ring) (by rw [ε_y15, ε_x1, ε_y1, hT2, hT3]; ring),
    sum_over h₂ h₃ A1 B16 ht hF c2' ε_m17 (by rw [ε_x17, ε_x16, ε_x1, hT2]; ring) (by rw [ε_y17, ε_x1, ε_y1, hT2, hT3]; ring),
    sum_over h₂ h₃ A3 B16 ht hF c3' ε_m19 (by rw [ε_x19, ε_x16, ε_x3, hT2]; ring) (by rw [ε_y19, ε_x3, ε_y3, hT2, hT3]; ring),
    diff_over h₂ h₃ A3 B24 ht hF c5' ε_m21 (by rw [ε_x21, ε_x24, ε_x3, hT2]; ring) (by rw [ε_y21, ε_x3, ε_y3, hT2, hT3]; ring),
    diff_over h₂ h₃ A1 B24 ht hF c4' ε_m23 (by rw [ε_x23, ε_x24, ε_x1, hT2]; ring) (by rw [ε_y23, ε_x1, ε_y1, hT2, hT3]; ring),
    sum_over h₂ h₃ A1 B24 ht hF c4' ε_m25 (by rw [ε_x25, ε_x24, ε_x1, hT2]; ring) (by rw [ε_y25, ε_x1, ε_y1, hT2, hT3]; ring),
    sum_over h₂ h₃ A3 B24 ht hF c5' ε_m27 (by rw [ε_x27, ε_x24, ε_x3, hT2]; ring) (by rw [ε_y27, ε_x3, ε_y3, hT2, hT3]; ring),
    diff_over h₂ h₃ A3 B32 ht hF c7' ε_m29 (by rw [ε_x29, ε_x32, ε_x3, hT2]; ring) (by rw [ε_y29, ε_x3, ε_y3, hT2, hT3]; ring),
    diff_over h₂ h₃ A1 B32 ht hF c6' ε_m31 (by rw [ε_x31, ε_x32, ε_x1, hT2]; ring) (by rw [ε_y31, ε_x1, ε_y1, hT2, hT3]; ring)⟩

end NistP.Formulas.split_table
