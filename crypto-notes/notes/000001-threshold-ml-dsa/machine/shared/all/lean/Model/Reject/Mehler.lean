import Model.Reject.Mehler1
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace MehAux

noncomputable def SS (z : ℝ) (M : Nat) (s : ℝ) : ℝ := sumTo (M + 1) (fun d => u z d * s ^ d)
noncomputable def DD (z : ℝ) (M : Nat) (s : ℝ) : ℝ := sumTo M (fun d => ((d : ℝ) + 1) * u z (d + 1) * s ^ d)

theorem SS_succ (z : ℝ) (M : Nat) (s : ℝ) : SS z (M + 1) s = SS z M s + u z (M + 1) * s ^ (M + 1) := sumTo_succ _ _
theorem DD_succ (z : ℝ) (M : Nat) (s : ℝ) : DD z (M + 1) s = DD z M s + ((M : ℝ) + 1) * u z (M + 1) * s ^ M := sumTo_succ _ _
theorem SS_zero (z s : ℝ) : SS z 0 s = 1 := by
  rw [SS, sumTo_succ, sumTo_zero, u_zero, Semiring.pow_zero]; grind
theorem DD_zero (z s : ℝ) : DD z 0 s = 0 := sumTo_zero _

theorem ode (z s : ℝ) (M : Nat) :
    (1 + s - s * s - s * s * s) * DD z (M + 1) s - (z * z + (1 - z * z) * s + s * s) * SS z (M + 1) s
      = -(((M : ℝ) + 2) * u z (M + 2) * s ^ (M + 1))
        - (((M : ℝ) + 2 - z * z) * u z (M + 1) + ((M : ℝ) + 1) * u z M) * s ^ (M + 1) * s
        - ((M : ℝ) + 2) * u z (M + 1) * s ^ (M + 1) * (s * s) := by
  induction M with
  | zero =>
    have := u_two z
    rw [DD_succ, SS_succ, DD_zero, SS_zero, Noise.cast_zero, show 0 + 1 = 1 from rfl, show 0 + 2 = 2 from rfl, u_one, u_zero,
      Semiring.pow_one, Semiring.pow_zero]
    generalize u z 2 = w at *
    have : w = (z * z - 1) * (z * z - 1) / 2 := by grind
    rw [this]; grind
  | succ M ih =>
    have r := u_rec z M
    rw [DD_succ z (M + 1), SS_succ z (M + 1), cast_succ, show M + 1 + 2 = M + 3 from rfl, show M + 1 + 1 = M + 2 from rfl,
      show s ^ (M + 2) = s ^ (M + 1) * s from Semiring.pow_succ _ _]
    generalize DD z (M + 1) s = D at *
    generalize SS z (M + 1) s = S at *
    generalize s ^ (M + 1) = Y at *
    generalize u z (M + 3) = u3 at *
    generalize u z (M + 2) = u2 at *
    generalize u z (M + 1) = u1 at *
    generalize u z M = u0 at *
    generalize (M : ℝ) = x at *
    have e : (x + 1 + 2) * u3 * (Y * s) = ((x + 3) * u3) * (Y * s) := by grind
    rw [e, r]
    grind

theorem one_le_SS (z : ℝ) (M : Nat) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ SS z M s := by
  induction M with
  | zero => rw [SS_zero]; exact Std.le_refl _
  | succ M ih => have := mul_nonneg' (u_nonneg z (M + 1)) (pow_nonneg' hs (M + 1)); rw [SS_succ]; grind
theorem DD_nonneg (z : ℝ) (M : Nat) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ DD z M s :=
  sumTo_nonneg (fun d _ => mul_nonneg' (mul_nonneg' (by have := cast_nn d; grind) (u_nonneg z _)) (pow_nonneg' hs d))
theorem DD_mono (z : ℝ) (M : Nat) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : DD z M s ≤ DD z M t :=
  sumTo_le (fun d _ => mul_le_left (mul_nonneg' (by have := cast_nn d; grind) (u_nonneg z _)) (pow_le_pow_left' hs h d))

theorem pow_tangent {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (d : Nat) :
    s ^ (d + 1) + h * (((d : ℝ) + 1) * s ^ d) ≤ (s + h) ^ (d + 1) := by
  induction d with
  | zero => rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero, Semiring.pow_zero, Noise.cast_zero]; grind
  | succ d ih =>
    have a := mul_le_right (show 0 ≤ s + h by grind) ih
    have b := mul_nonneg' (mul_nonneg' hh hh) (mul_nonneg' (show 0 ≤ (d : ℝ) + 1 by have := cast_nn d; grind) (pow_nonneg' hs d))
    rw [Semiring.pow_succ (s + h) (d + 1), Semiring.pow_succ s (d + 1), cast_succ]
    rw [Semiring.pow_succ s d] at *
    generalize (s + h) ^ (d + 1) = W at *
    generalize s ^ d = Y at *
    grind
theorem SS_tangent (z : ℝ) (M : Nat) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) : SS z M s + h * DD z M s ≤ SS z M (s + h) := by
  induction M with
  | zero => rw [SS_zero, SS_zero, DD_zero]; grind
  | succ M ih =>
    have a := mul_le_left (u_nonneg z (M + 1)) (pow_tangent hs hh M)
    rw [SS_succ, SS_succ, DD_succ]
    grind

theorem SS_le {z C g θ B s t : ℝ} (hu : ∀ d, u z d ≤ C * g ^ d) (hC : 0 ≤ C) (hg : 0 ≤ g) (hθ : g * t = θ) (hs : 0 ≤ s)
    (hst : s ≤ t) (hB : 0 ≤ B) (hB1 : 1 + B * θ ≤ B) (M : Nat) : SS z M s ≤ C * B := by
  have θ0 : 0 ≤ θ := by rw [← hθ]; exact mul_nonneg' hg (by grind)
  have geo : ∀ m, sumTo m (fun d => θ ^ d) + B * θ ^ m ≤ B := by
    intro m
    induction m with
    | zero => rw [sumTo_zero, Semiring.pow_zero]; grind
    | succ m ih =>
      have := mul_le_right (pow_nonneg' θ0 m) hB1
      rw [sumTo_succ, Semiring.pow_succ]; grind
  have a : SS z M s ≤ sumTo (M + 1) (fun d => C * θ ^ d) := sumTo_le (fun d _ => by
    have := Noise.mul_le_mul4 (u_nonneg z d) (hu d) (pow_nonneg' hs d) (pow_le_pow_left' hs hst d)
    rw [← hθ, CommSemiring.mul_pow]; grind)
  rw [sumTo_mul_left] at a
  have b := mul_nonneg' hB (pow_nonneg' θ0 (M + 1))
  have c := mul_le_left hC (show sumTo (M + 1) (fun d => θ ^ d) ≤ B by have := geo (M + 1); grind)
  grind

theorem ode_ge {z C g θ s t : ℝ} (hu : ∀ d, u z d ≤ C * g ^ d) (hC : 0 ≤ C) (hg : 1 ≤ g) (hg2 : g ≤ 2) (hθ : g * t = θ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (M : Nat) :
    -(5 * C * (((M : ℝ) + 2) * θ ^ (M + 1)))
      ≤ (1 + s - s * s - s * s * s) * DD z (M + 1) s - (z * z + (1 - z * z) * s + s * s) * SS z (M + 1) s := by
  rw [ode]
  have M0 := cast_nn M
  have p := pow_le_pow_left' hs hst (M + 1)
  have p0 := pow_nonneg' hs (M + 1)
  have G0 : 0 ≤ g ^ M := pow_nonneg' (by grind) M
  have e : θ ^ (M + 1) = g ^ M * g * t ^ (M + 1) := by rw [← hθ, CommSemiring.mul_pow, Semiring.pow_succ g M]
  have a2 := Noise.mul_le_mul4 (u_nonneg z (M + 2)) (hu (M + 2)) p0 p
  have a1 := Noise.mul_le_mul4 (u_nonneg z (M + 1)) (hu (M + 1)) p0 p
  have a0 := Noise.mul_le_mul4 (u_nonneg z M) (hu M) p0 p
  have n2 := mul_nonneg' (u_nonneg z (M + 2)) p0
  have n1 := mul_nonneg' (u_nonneg z (M + 1)) p0
  have n0 := mul_nonneg' (u_nonneg z M) p0
  rw [show M + 2 = M + 1 + 1 from rfl, Semiring.pow_succ g (M + 1), Semiring.pow_succ g M] at a2
  rw [Semiring.pow_succ g M] at a1
  rw [e, show M + 1 + 1 = M + 2 from rfl] at *
  have T0 : 0 ≤ C * (g ^ M * t ^ (M + 1)) := mul_nonneg' hC (mul_nonneg' G0 (by grind))
  generalize g ^ M = G at *
  generalize t ^ (M + 1) = T at *
  rw [Semiring.mul_assoc ((M : ℝ) + 2) (u z (M + 2))]
  generalize u z (M + 2) * s ^ (M + 1) = y2 at *
  have r1 : (((M : ℝ) + 2 - z * z) * u z (M + 1) + ((M : ℝ) + 1) * u z M) * s ^ (M + 1) * s
      = ((M : ℝ) + 2) * (u z (M + 1) * s ^ (M + 1) * s) - z * z * (u z (M + 1) * s ^ (M + 1) * s)
        + ((M : ℝ) + 1) * (u z M * s ^ (M + 1) * s) := by grind
  have r2 : ((M : ℝ) + 2) * u z (M + 1) * s ^ (M + 1) * (s * s) = ((M : ℝ) + 2) * (u z (M + 1) * s ^ (M + 1) * (s * s)) := by grind
  rw [r1, r2]
  generalize u z (M + 1) * s ^ (M + 1) = y1 at *
  generalize u z M * s ^ (M + 1) = y0 at *
  generalize hY : C * (G * T) = Y at *
  have b2 : y2 ≤ 2 * (Y * g) := by
    have := mul_le_left (mul_nonneg' T0 (show 0 ≤ g by grind)) hg2
    have e : C * (G * g * g) * T = Y * g * g := by rw [← hY]; grind
    grind
  have b1 : y1 ≤ Y * g := by have e : C * (G * g) * T = Y * g := by rw [← hY]; grind
                             grind
  have b0 : y0 ≤ Y * g := by
    have := mul_le_left T0 hg
    have e : C * G * T = Y := by rw [← hY]; grind
    grind
  have s1 : s ≤ 1 := by grind
  have c1 := mul_le_left n1 s1
  have c0 := mul_le_left n0 s1
  have ss : s * s ≤ 1 := by have := mul_le_left hs s1; grind
  have c2 := mul_le_left n1 ss
  have z1 := mul_nonneg' (sq_nn z) (mul_nonneg' n1 hs)
  have m2 : 0 ≤ (M : ℝ) + 2 := by grind
  have d2 := mul_le_left m2 b2
  have d1 := mul_le_left m2 (show y1 * s ≤ Y * g by grind)
  have d0 := mul_le_left (show 0 ≤ (M : ℝ) + 1 by grind) (show y0 * s ≤ Y * g by grind)
  have d3 := mul_le_left m2 (show y1 * (s * s) ≤ Y * g by grind)
  have Yg := mul_nonneg' T0 (show 0 ≤ g by grind)
  have e5 : 5 * C * (((M : ℝ) + 2) * (G * g * T)) = 5 * (((M : ℝ) + 2) * (Y * g)) := by rw [← hY]; grind
  rw [e5]
  generalize Y * g = V at *
  grind

theorem step_alg {S S' D Z s h j δ G G' e B Dt Gm : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (h1 : s + h ≤ 1) (hj : (1 + s) * j = 1)
    (hS : 1 ≤ S) (hSB : S ≤ B) (hD : 0 ≤ D) (hDt : D ≤ Dt) (hZ : 0 ≤ Z) (he : 0 ≤ e) (tan : S + h * D ≤ S')
    (br : -e ≤ (1 + s - s * s - s * s * s) * D - (Z + (1 - Z) * s + s * s) * S)
    (hGm : G ≤ Gm) (hG' : G' ≤ G * (1 + h * (2 * Z * j * j) + 2 * (h * (2 * Z) * (h * (2 * Z)))))
    (hδ : 0 ≤ δ) (hd : G - S * S * (1 - s * s) ≤ δ) :
    G' - S' * S' * (1 - (s + h) * (s + h))
      ≤ (1 + h * (2 * Z)) * δ + h * (2 * B * e) + (B * B + 6 * B * Dt + 8 * Z * Z * Gm) * (h * h) := by
  have j0 : 0 < j := by
    apply LinearOrder.lt_of_not_le; intro hle
    have := mul_le_left (show 0 ≤ 1 + s by grind) hle; grind
  have j1 : j ≤ 1 := by have := mul_nonneg' hs (Std.le_of_lt j0); grind
  have h0 := Std.le_of_lt hh
  have hD' := mul_nonneg' h0 hD
  have w0 : 0 ≤ 1 - (s + h) * (s + h) := by
    have := mul_le_left (show 0 ≤ s + h by grind) h1; grind
  have sq : S * S + 2 * h * (S * D) ≤ S' * S' := by
    have a := Noise.mul_le_mul4 (show 0 ≤ S + h * D by grind) tan (show 0 ≤ S + h * D by grind) tan
    have b := sq_nn (h * D); grind
  have p1 := mul_le_right w0 sq
  have SD : S * D ≤ B * Dt := Noise.mul_le_mul4 (by grind) hSB hD hDt
  have SS' : S * S ≤ B * B := Noise.mul_le_mul4 (by grind) hSB (by grind) hSB
  have SD0 : 0 ≤ S * D := mul_nonneg' (by grind) hD
  have c1 : S * S + (4 * s + 2 * h) * (S * D) ≤ B * B + 6 * B * Dt := by
    have := mul_le_right SD0 (show 4 * s + 2 * h ≤ 6 by grind); grind
  have c2 := mul_le_right (sq_nn h) c1
  have Sj : S * j ≤ B := by have := mul_le_left (show 0 ≤ S by grind) j1; grind
  have b1 := mul_le_left (mul_nonneg' (show 0 ≤ S by grind) (Std.le_of_lt j0)) br
  have b2 := mul_le_right he Sj
  have id : 2 * (S * D) * (1 - s * s) - 2 * s * (S * S) - 2 * Z * j * j * (S * S * (1 - s * s))
      = 2 * (S * j * ((1 + s - s * s - s * s * s) * D - (Z + (1 - Z) * s + s * s) * S)) := by
    have e1 : 2 * (S * D) * (1 - s * s) = 2 * (S * D) * (1 - s * s) * ((1 + s) * j) := by rw [hj]; grind
    have e2 : 2 * s * (S * S) = 2 * s * (S * S) * ((1 + s) * j) := by rw [hj]; grind
    have e3 : 2 * Z * j * j * (S * S * (1 - s * s)) = 2 * Z * j * (S * S) * (1 - s) * ((1 + s) * j) := by grind
    rw [e1, e2, e3, hj]; grind
  have b3 : 2 * Z * j * j * (S * S * (1 - s * s)) - 2 * B * e ≤ 2 * (S * D) * (1 - s * s) - 2 * s * (S * S) := by grind
  have b4 := mul_le_left h0 b3
  have a0 : 0 ≤ 2 * Z * j * j := mul_nonneg' (mul_nonneg' (by grind) (Std.le_of_lt j0)) (Std.le_of_lt j0)
  have a1 : 2 * Z * j * j ≤ 2 * Z := by
    have jj : j * j ≤ 1 := by have := mul_le_left (Std.le_of_lt j0) j1; grind
    have := mul_le_left hZ jj; grind
  have g1 := mul_le_left (show 0 ≤ 1 + h * (2 * Z * j * j) by have := mul_nonneg' h0 a0; grind) hd
  have g2 := mul_le_right hδ (mul_le_left h0 a1)
  have g3 := mul_le_right (mul_nonneg' (sq_nn Z) (sq_nn h)) hGm
  generalize 2 * Z * j * j = a at *
  grind

theorem mehler_one {t X ε : ℝ} (h0 : 0 < t) (h1 : t < 1) (hX : 0 ≤ X) (hε : 0 < ε) :
    ∃ M0, ∀ M, M0 ≤ M → ∀ z, z * z ≤ X →
      (1 - ε) * exp (2 * (z * z) * t / (1 + t)) ≤ (1 - t * t) * (SS z M t * SS z M t) := by
  generalize hl : (1 - t) / 4 = l
  have l0 : 0 < l := by grind
  obtain ⟨C, C1, hC⟩ := growth hX l0
  generalize hθ : (1 + 2 * l) * t = θ
  have θ0 : 0 < θ := by rw [← hθ]; exact mul_pos' (by grind) h0
  have θ1 : θ < 1 := by have := mul_le_left (Std.le_of_lt l0) (Std.le_of_lt h1); grind
  have Bp := Noise.inv_pos' (show 0 < 1 - θ by grind)
  have Bm := Field.mul_inv_cancel (a := 1 - θ) (by grind)
  generalize (1 - θ)⁻¹ = B at *
  have E0 := exp_pos (2 * X)
  have CB : 0 ≤ C * B := mul_nonneg' (by grind) (Std.le_of_lt Bp)
  obtain ⟨M0, hM0⟩ := decay (K := exp (2 * X) * (2 * (C * B) * (5 * C))) θ0 θ1
    (mul_nonneg' (Std.le_of_lt E0) (mul_nonneg' (by grind) (by grind))) hε
  refine ⟨M0 + 1, fun M hM z hz => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have dec := hM0 M (by omega)
  have Z0 := sq_nn z
  have w0 : 0 ≤ ((M : ℝ) + 2) * θ ^ (M + 1) := mul_nonneg' (by have := cast_nn M; grind) (pow_nonneg' (Std.le_of_lt θ0) _)
  have e0 : 0 ≤ 5 * C * (((M : ℝ) + 2) * θ ^ (M + 1)) := mul_nonneg' (by grind) w0
  have Dt0 := DD_nonneg z (M + 1) (Std.le_of_lt h0)
  have Alt : ∀ s : ℝ, 0 ≤ s → s ≤ t → 2 * (z * z) * s / (1 + s) ≤ 2 * X := fun s hs hst => by
    have j0 := Noise.inv_pos' (show 0 < 1 + s by grind)
    have jm := Field.mul_inv_cancel (a := 1 + s) (by grind)
    rw [Field.div_eq_mul_inv]
    generalize (1 + s)⁻¹ = j at *
    have := mul_le_left Z0 (show s * j ≤ 1 by grind)
    grind
  have gr := gronwall (D := fun s => exp (2 * (z * z) * s / (1 + s)) - SS z (M + 1) s * SS z (M + 1) s * (1 - s * s))
    (t := t) (a := 2 * (z * z)) (e := 2 * (C * B) * (5 * C * (((M : ℝ) + 2) * θ ^ (M + 1))))
    (C := C * B * (C * B) + 6 * (C * B) * DD z (M + 1) t + 8 * (z * z) * (z * z) * exp (2 * X)) h0 (by grind)
    (mul_nonneg' (by grind) e0)
    (by
      have := sq_nn (C * B)
      have := mul_nonneg' CB Dt0
      have := mul_nonneg' (mul_nonneg' Z0 Z0) (Std.le_of_lt E0)
      grind)
    (by
      have := one_le_SS z (M + 1) (Std.le_refl (0 : ℝ))
      have b := Noise.mul_le_mul4 (show (0 : ℝ) ≤ 1 by grind) this (show (0 : ℝ) ≤ 1 by grind) this
      show exp (2 * (z * z) * 0 / (1 + 0)) - _ ≤ 0
      rw [show 2 * (z * z) * 0 / (1 + 0) = (0 : ℝ) by grind, exp_zero]; grind)
    (fun s h δ hs hh hst hha hδ hd => by
      have j0 := Noise.inv_pos' (show 0 < 1 + s by grind)
      have jm := Field.mul_inv_cancel (a := 1 + s) (by grind)
      have k0 := Noise.inv_pos' (show 0 < 1 + (s + h) by grind)
      have km := Field.mul_inv_cancel (a := 1 + (s + h)) (by grind)
      refine step_alg (j := (1 + s)⁻¹) hs hh (by grind) jm (one_le_SS z _ hs)
        (SS_le (hC z hz) (by grind) (by grind) hθ hs (by grind) (Std.le_of_lt Bp) (by grind) _)
        (DD_nonneg z _ hs) (DD_mono z _ hs (by grind)) Z0 e0 (SS_tangent z _ hs (Std.le_of_lt hh))
        (ode_ge (hC z hz) (by grind) (by grind) (by grind) hθ hs (by grind) (by grind) M)
        (exp_le_exp (Alt s hs (by grind))) ?_ hδ hd
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      generalize (1 + s)⁻¹ = j at *
      generalize (1 + (s + h))⁻¹ = k at *
      generalize z * z = Z at *
      have kj : k ≤ j := by
        have := mul_nonneg' (Std.le_of_lt hh) (mul_nonneg' (Std.le_of_lt j0) (Std.le_of_lt k0))
        have e : j - k = h * (j * k) := by
          have e1 : j = j * ((1 + (s + h)) * k) := by rw [km]; grind
          have e2 : k = k * ((1 + s) * j) := by rw [jm]; grind
          grind
        grind
      have j1 : j ≤ 1 := by have := mul_nonneg' hs (Std.le_of_lt j0); grind
      have jj : j * j ≤ 1 := by have := mul_le_left (Std.le_of_lt j0) j1; grind
      have y0 : 0 ≤ h * (2 * Z * j * j) :=
        mul_nonneg' (Std.le_of_lt hh) (mul_nonneg' (mul_nonneg' (by grind) (Std.le_of_lt j0)) (Std.le_of_lt j0))
      have hZ := mul_nonneg' (Std.le_of_lt hh) Z0
      have y1 : h * (2 * Z * j * j) ≤ h * (2 * Z) := by have := mul_le_left hZ jj; grind
      have inc : 2 * Z * (s + h) * k ≤ 2 * Z * s * j + h * (2 * Z * j * j) := by
        have e : (s + h) * k - s * j = h * (j * k) := by
          have e1 : (s + h) * k = 1 - k := by grind
          have e2 : s * j = 1 - j := by grind
          have e3 : j = j * ((1 + (s + h)) * k) := by rw [km]; grind
          have e4 : k = k * ((1 + s) * j) := by rw [jm]; grind
          grind
        have := mul_le_left (mul_nonneg' hZ (Std.le_of_lt j0)) kj
        have e5 : 2 * Z * (s + h) * k = 2 * Z * ((s + h) * k - s * j) + 2 * Z * s * j := by grind
        rw [e5, e]; grind
      have x1 := exp_le_exp inc
      rw [exp_add] at x1
      have x2 := exp_le_quad y0 (by grind)
      have x3 := Noise.mul_le_mul4 y0 y1 y0 y1
      have x4 := mul_le_left (Std.le_of_lt (exp_pos (2 * Z * s * j)))
        (show exp (h * (2 * Z * j * j)) ≤ 1 + h * (2 * Z * j * j) + 2 * (h * (2 * Z) * (h * (2 * Z))) by grind)
      exact Std.le_trans x1 x4)
  have x1 : exp (t * (2 * (z * z))) ≤ exp (2 * X) := exp_le_exp (by
    have := mul_le_left Z0 (Std.le_of_lt h1); grind)
  have ee := mul_nonneg' (show 0 ≤ 2 * (C * B) by grind) e0
  have te : t * (2 * (C * B) * (5 * C * (((M : ℝ) + 2) * θ ^ (M + 1)))) ≤ 2 * (C * B) * (5 * C * (((M : ℝ) + 2) * θ ^ (M + 1))) := by
    have := mul_le_right ee (Std.le_of_lt h1); grind
  have x2 := Noise.mul_le_mul4 (Std.le_of_lt (exp_pos _)) x1 (mul_nonneg' (Std.le_of_lt h0) ee) te
  have g1 : 1 ≤ exp (2 * (z * z) * t / (1 + t)) := by
    have a := add_one_le_exp (2 * (z * z) * t / (1 + t))
    have j0 := Noise.inv_pos' (show 0 < 1 + t by grind)
    have := mul_nonneg' (mul_nonneg' Z0 (Std.le_of_lt h0)) (Std.le_of_lt j0)
    rw [Field.div_eq_mul_inv] at *
    grind
  have g2 := mul_le_left (Std.le_of_lt hε) g1
  have gr' : exp (2 * (z * z) * t / (1 + t)) - SS z (M + 1) t * SS z (M + 1) t * (1 - t * t) ≤ _ := gr
  generalize exp (2 * (z * z) * t / (1 + t)) = G at *
  generalize ((M : ℝ) + 2) * θ ^ (M + 1) = w at *
  generalize exp (t * (2 * (z * z))) = E' at *
  generalize exp (2 * X) = E at *
  generalize SS z (M + 1) t = S at *
  grind

end MehAux
open MehAux

noncomputable def mehS (t x : ℝ) (M : Nat) : ℝ := sumTo (M + 1) (fun d => He t d x * He t d x / (fact d : ℝ))

theorem one_le_mehS (t x : ℝ) (M : Nat) : 1 ≤ mehS t x M := by
  unfold mehS
  rw [sumTo_succ']
  have a : 0 ≤ sumTo M (fun d => He t (d + 1) x * He t (d + 1) x / (fact (d + 1) : ℝ)) := sumTo_nonneg (fun d _ => by
    rw [Field.div_eq_mul_inv]; exact mul_nonneg' (sq_nn _) (Noise.inv_nonneg' (Std.le_of_lt (fact_pos' _))))
  rw [He_zero, show fact 0 = 1 from rfl, Noise.cast_one]
  grind

theorem mehler {t X ε : ℝ} (h0 : 0 < t) (h1 : t < 1) (hε : 0 < ε) :
    ∃ M0, ∀ M, M0 ≤ M → ∀ x, x * x ≤ X →
      (1 - ε) * exp (2 * (x * x) / (1 + t)) ≤ (1 - t * t) * (mehS t x M * mehS t x M) := by
  have ti := Noise.inv_pos' h0
  have tm := Field.mul_inv_cancel (a := t) (by grind)
  obtain ⟨M0, hM0⟩ := mehler_one (X := ab X * t⁻¹) h0 h1 (mul_nonneg' (ab_nonneg X) (Std.le_of_lt ti)) hε
  refine ⟨M0, fun M hM x hx => ?_⟩
  have rp := sqrt_pos h0
  have rs := (sqrt_spec (Std.le_of_lt h0)).2
  have rm := Field.mul_inv_cancel (a := sqrt t) (by grind)
  generalize sqrt t = ρ at *
  have ex : ρ * (x * ρ⁻¹) = x := by grind
  generalize x * ρ⁻¹ = z at *
  have zz : z * z * t = x * x := by rw [← ex, ← rs]; grind
  have hz : z * z ≤ ab X * t⁻¹ := by
    have a := mul_le_right (Std.le_of_lt ti) (Std.le_trans hx (le_ab X).1)
    have e : x * x * t⁻¹ = z * z := by rw [← zz, Semiring.mul_assoc, tm, Semiring.mul_one]
    rw [← e]; exact a
  have k := hM0 M hM z hz
  have e : mehS t x M = SS z M t := sumTo_congr (fun d _ => by
    have s := He_scale ρ 1 d z
    rw [Semiring.mul_one, rs, ex] at s
    have p : t ^ d = ρ ^ d * ρ ^ d := by rw [← CommSemiring.mul_pow, rs]
    rw [s, u, p, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind)
  rw [e, show 2 * (x * x) = 2 * (z * z) * t by rw [← zz]; grind]
  exact k

end Rej
