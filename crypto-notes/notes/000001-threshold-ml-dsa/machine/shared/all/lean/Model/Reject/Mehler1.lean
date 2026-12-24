import Model.Reject.Words3
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace MehAux

theorem cast_succ (n : Nat) : ((n + 1 : Nat) : ℝ) = (n : ℝ) + 1 := by rw [Noise.cast_add, Noise.cast_one]
theorem cast_nn (n : Nat) : (0 : ℝ) ≤ (n : ℝ) := Noise.cast_nonneg n
theorem fact_cast (n : Nat) : ((fact (n + 1) : Nat) : ℝ) = ((n : ℝ) + 1) * ((fact n : Nat) : ℝ) := by
  rw [show fact (n + 1) = (n + 1) * fact n from rfl, Noise.cast_mul, cast_succ]
theorem fact_pos' (n : Nat) : (0 : ℝ) < ((fact n : Nat) : ℝ) := Noise.cast_pos (fact_pos n)

theorem exp_le_quad {y : ℝ} (h0 : 0 ≤ y) (h1 : 2 * y ≤ 1) : exp y ≤ 1 + y + 2 * (y * y) := by
  have a := add_one_le_exp (-y)
  have b := exp_mul_exp_neg y
  have p := exp_pos y
  have c := mul_le_left (Std.le_of_lt p) a
  have q := mul_nonneg' (mul_nonneg' h0 h0) (show 0 ≤ 1 - 2 * y by grind)
  have r : (1 - y) * exp y ≤ (1 - y) * (1 + y + 2 * (y * y)) := by grind
  exact Noise.le_of_mul_le (by grind) r

theorem one_add_pow_le_exp {y : ℝ} (h0 : 0 ≤ y) (n : Nat) : (1 + y) ^ n ≤ exp ((n : ℝ) * y) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left' (by grind) (add_one_le_exp y) n

theorem gron_steps {D : ℝ → ℝ} {t a h c : ℝ} (N : Nat) (hp : 0 < h) (hN : (N : ℝ) * h = t) (ha : 0 ≤ h * a) (c0 : 0 ≤ c)
    (h0 : D 0 ≤ 0) (step : ∀ s δ, 0 ≤ s → s + h ≤ t → 0 ≤ δ → D s ≤ δ → D (s + h) ≤ (1 + h * a) * δ + c) :
    ∀ k : Nat, k ≤ N → D ((k : ℝ) * h) ≤ (k : ℝ) * c * (1 + h * a) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    have e1 : ((0 : Nat) : ℝ) * h = 0 := by rw [Noise.cast_zero]; grind
    have e2 : ((0 : Nat) : ℝ) * c * (1 + h * a) ^ 0 = 0 := by rw [Noise.cast_zero]; grind
    rw [e1, e2]; exact h0
  | succ k ih =>
    intro hk
    have k0 := cast_nn k
    have kN : ((k + 1 : Nat) : ℝ) ≤ (N : ℝ) := Noise.cast_le hk
    have g1 := Noise.one_le_pow' (show (1 : ℝ) ≤ 1 + h * a by grind) k
    have s1 := mul_le_right (Std.le_of_lt hp) kN
    rw [cast_succ, hN] at s1
    have g0 : 0 ≤ (1 + h * a) ^ k := Std.le_trans (by grind) g1
    have st := step ((k : ℝ) * h) _ (mul_nonneg' k0 (Std.le_of_lt hp)) (by grind)
      (mul_nonneg' (mul_nonneg' k0 c0) g0) (ih (by omega))
    have e : ((k + 1 : Nat) : ℝ) * h = (k : ℝ) * h + h := by rw [cast_succ]; grind
    rw [e, cast_succ, Semiring.pow_succ]
    have g2 := mul_le_left g0 (show (1 : ℝ) ≤ 1 + h * a by grind)
    have g3 := mul_le_left c0 (show 1 ≤ (1 + h * a) ^ k * (1 + h * a) by grind)
    generalize (1 + h * a) ^ k = X at *
    generalize D ((k : ℝ) * h + h) = Y at *
    generalize 1 + h * a = r at *
    grind

theorem gronwall {D : ℝ → ℝ} {t a e C : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (he : 0 ≤ e) (hC : 0 ≤ C) (h0 : D 0 ≤ 0)
    (step : ∀ s h δ, 0 ≤ s → 0 < h → s + h ≤ t → 2 * (h * a) ≤ 1 → 0 ≤ δ → D s ≤ δ →
      D (s + h) ≤ (1 + h * a) * δ + h * e + C * (h * h)) :
    D t ≤ exp (t * a) * (t * e) := by
  obtain ⟨N0, hN0⟩ := Real.archimedean (2 * (t * a))
  have key : ∀ N : Nat, 0 < N → N0 ≤ N → (N : ℝ) * D t ≤ (N : ℝ) * (exp (t * a) * (t * e)) + exp (t * a) * (C * (t * t)) := by
    intro N hN hN'
    have Np : (0 : ℝ) < (N : ℝ) := Noise.cast_pos hN
    have NN : (N0 : ℝ) ≤ (N : ℝ) := Noise.cast_le hN'
    have iN := Noise.inv_pos' Np
    have mN := Field.mul_inv_cancel (a := (N : ℝ)) (by grind)
    have hp : 0 < t * (N : ℝ)⁻¹ := mul_pos' ht iN
    have hN1 : (N : ℝ) * (t * (N : ℝ)⁻¹) = t := by grind
    generalize t * (N : ℝ)⁻¹ = h at hp hN1
    have eta : (N : ℝ) * (h * a) = t * a := by rw [← hN1]; grind
    have hha : 2 * (h * a) ≤ 1 := by
      have e : (N : ℝ) * (2 * (h * a)) = 2 * (t * a) := by rw [← eta]; grind
      exact Noise.le_of_mul_le Np (by rw [e]; grind)
    have ha' := mul_nonneg' (Std.le_of_lt hp) ha
    have c0 : 0 ≤ h * e + C * (h * h) := by
      have := mul_nonneg' (Std.le_of_lt hp) he
      have := mul_nonneg' hC (sq_nn h)
      grind
    have fin := gron_steps (D := D) N hp hN1 ha' c0 h0
      (fun s δ hs hst hδ hd => by have := step s h δ hs hp hst hha hδ hd; grind) N (Nat.le_refl N)
    rw [hN1] at fin
    have b := one_add_pow_le_exp ha' N
    rw [eta] at b
    have b2 := mul_le_left (mul_nonneg' (Std.le_of_lt Np) c0) b
    have b3 := mul_le_left (Std.le_of_lt Np) (Std.le_trans fin b2)
    have e1 : ∀ E : ℝ, (N : ℝ) * ((N : ℝ) * (h * e + C * (h * h)) * E) = (N : ℝ) * (E * (t * e)) + E * (C * (t * t)) := by
      intro E; rw [← hN1]; grind
    rw [e1] at b3; exact b3
  apply le_of_forall_pos; intro ε hε
  obtain ⟨N1, hN1⟩ := Real.archimedean (exp (t * a) * (C * (t * t)) * ε⁻¹)
  have k := key (N0 + N1 + 1) (by omega) (by omega)
  have Np : (0 : ℝ) < ((N0 + N1 + 1 : Nat) : ℝ) := Noise.cast_pos (by omega)
  have NN : (N1 : ℝ) ≤ ((N0 + N1 + 1 : Nat) : ℝ) := Noise.cast_le (by omega)
  have mε := Field.inv_mul_cancel (a := ε) (by grind)
  have q := mul_le_right (Std.le_of_lt hε) (Std.le_trans hN1 NN)
  rw [Semiring.mul_assoc _ ε⁻¹, mε, Semiring.mul_one] at q
  generalize ((N0 + N1 + 1 : Nat) : ℝ) = M at *
  generalize exp (t * a) * (C * (t * t)) = W at *
  generalize exp (t * a) * (t * e) = V at *
  generalize D t = Y at *
  exact Noise.le_of_mul_le Np (by grind)

noncomputable def u (z : ℝ) (d : Nat) : ℝ := He 1 d z * He 1 d z / ((fact d : Nat) : ℝ)

theorem u_mul (z : ℝ) (d : Nat) : u z d * ((fact d : Nat) : ℝ) = He 1 d z * He 1 d z := by
  have := fact_pos' d
  rw [u, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel (by grind), Semiring.mul_one]
theorem u_nonneg (z : ℝ) (d : Nat) : 0 ≤ u z d := by
  rw [u, Field.div_eq_mul_inv]
  exact mul_nonneg' (sq_nn _) (Noise.inv_nonneg' (Std.le_of_lt (fact_pos' d)))
theorem u_zero (z : ℝ) : u z 0 = 1 := by
  have := u_mul z 0
  rw [show fact 0 = 1 from rfl, Noise.cast_one, He_zero] at this; grind
theorem u_one (z : ℝ) : u z 1 = z * z := by
  have := u_mul z 1
  rw [show fact 1 = 1 from rfl, Noise.cast_one, show He 1 1 z = z from rfl] at this; grind
theorem He_two (z : ℝ) (d : Nat) : He 1 (d + 2) z = z * He 1 (d + 1) z - ((d : ℝ) + 1) * He 1 d z := by
  rw [show He 1 (d + 2) z = z * He 1 (d + 1) z - ((d : ℝ) + 1) * 1 * He 1 d z from rfl]; grind
theorem u_two (z : ℝ) : 2 * u z 2 = (z * z - 1) * (z * z - 1) := by
  have a := u_mul z 2
  have b := He_two z 0
  rw [show fact 2 = 2 from rfl, Noise.cast_lit 2] at a
  rw [show He 1 (0 + 1) z = z from rfl, He_zero, Noise.cast_zero] at b
  rw [show He 1 2 z = He 1 (0 + 2) z from rfl, b] at a
  grind

theorem u_rec (z : ℝ) (k : Nat) : ((k : ℝ) + 3) * u z (k + 3)
    = (z * z - ((k : ℝ) + 2)) * u z (k + 2) + ((k : ℝ) + 2 - z * z) * u z (k + 1) + ((k : ℝ) + 1) * u z k := by
  have a0 := u_mul z k
  have a1 := u_mul z (k + 1)
  have a2 := u_mul z (k + 2)
  have a3 := u_mul z (k + 3)
  have h2 := He_two z k
  have h3 := He_two z (k + 1)
  rw [show k + 3 = k + 2 + 1 from rfl, fact_cast, show k + 2 = k + 1 + 1 from rfl, fact_cast, fact_cast] at a3
  rw [show k + 2 = k + 1 + 1 from rfl, fact_cast, fact_cast] at a2
  rw [fact_cast] at a1
  rw [show k + 1 + 2 = k + 1 + 1 + 1 from rfl] at h3
  rw [show k + 2 = k + 1 + 1 from rfl] at h2
  rw [cast_succ, cast_succ] at a3
  rw [cast_succ] at a2 h3
  rw [show k + 3 = k + 1 + 1 + 1 from rfl, show k + 2 = k + 1 + 1 from rfl]
  have f := fact_pos' k
  have k0 := cast_nn k
  have p : 0 < ((k : ℝ) + 2) * (((k : ℝ) + 1) * ((fact k : Nat) : ℝ)) := mul_pos' (by grind) (mul_pos' (by grind) f)
  generalize ((fact k : Nat) : ℝ) = F at *
  generalize He 1 (k + 1 + 1 + 1) z = H3 at *
  generalize He 1 (k + 1 + 1) z = H2 at *
  generalize He 1 (k + 1) z = H1 at *
  generalize He 1 k z = H0 at *
  generalize u z (k + 1 + 1 + 1) = u3 at *
  generalize u z (k + 1 + 1) = u2 at *
  generalize u z (k + 1) = u1 at *
  generalize u z k = u0 at *
  generalize (k : ℝ) = x at *
  have e : (x + 2) * ((x + 1) * F) * ((x + 3) * u3)
      = (x + 2) * ((x + 1) * F) * ((z * z - (x + 2)) * u2 + (x + 2 - z * z) * u1 + (x + 1) * u0) := by
    have e3 : (x + 2) * ((x + 1) * F) * ((x + 3) * u3) = H3 * H3 := by rw [← a3]; grind
    have e2 : (x + 2) * ((x + 1) * F) * u2 = H2 * H2 := by rw [← a2]; grind
    have e1 : (x + 2) * ((x + 1) * F) * u1 = (x + 2) * (H1 * H1) := by rw [← a1]; grind
    have e0 : (x + 2) * ((x + 1) * F) * u0 = (x + 2) * (x + 1) * (H0 * H0) := by rw [← a0]; grind
    have e4 : (x + 2) * ((x + 1) * F) * ((z * z - (x + 2)) * u2 + (x + 2 - z * z) * u1 + (x + 1) * u0)
        = (z * z - (x + 2)) * ((x + 2) * ((x + 1) * F) * u2) + (x + 2 - z * z) * ((x + 2) * ((x + 1) * F) * u1)
          + (x + 1) * ((x + 2) * ((x + 1) * F) * u0) := by grind
    rw [e3, e4, e2, e1, e0, h3, h2]; grind
  exact Std.le_antisymm (Noise.le_of_mul_le p (by rw [e]; exact Std.le_refl _)) (Noise.le_of_mul_le p (by rw [e]; exact Std.le_refl _))

theorem u_step (z : ℝ) {l m : ℝ} (hl : 0 < l) (hm : l * m = 1) (d : Nat) :
    ((d : ℝ) + 2) * u z (d + 2) ≤ (1 + m) * (z * z) * u z (d + 1) + (1 + l) * ((d : ℝ) + 1) * u z d := by
  have a0 := u_mul z d
  have a1 := u_mul z (d + 1)
  have a2 := u_mul z (d + 2)
  have h2 := He_two z d
  rw [show d + 2 = d + 1 + 1 from rfl, fact_cast, fact_cast, cast_succ] at a2
  rw [fact_cast] at a1
  rw [show d + 2 = d + 1 + 1 from rfl] at h2 ⊢
  have f := fact_pos' d
  have k0 := cast_nn d
  have p : 0 < ((d : ℝ) + 1) * ((fact d : Nat) : ℝ) := mul_pos' (by grind) f
  generalize ((fact d : Nat) : ℝ) = F at *
  generalize He 1 (d + 1 + 1) z = H2 at *
  generalize He 1 (d + 1) z = H1 at *
  generalize He 1 d z = H0 at *
  generalize u z (d + 1 + 1) = u2 at *
  generalize u z (d + 1) = u1 at *
  generalize u z d = u0 at *
  generalize (d : ℝ) = x at *
  apply Noise.le_of_mul_le p
  have e2 : (x + 1) * F * ((x + 2) * u2) = H2 * H2 := by rw [← a2]; grind
  have e1 : (x + 1) * F * ((1 + m) * (z * z) * u1 + (1 + l) * (x + 1) * u0)
      = (1 + m) * (z * H1 * (z * H1)) + (1 + l) * ((x + 1) * H0 * ((x + 1) * H0)) := by
    have b1 : (z * H1) * (z * H1) = z * z * (u1 * ((x + 1) * F)) := by rw [a1]; grind
    have b0 : ((x + 1) * H0) * ((x + 1) * H0) = (x + 1) * (x + 1) * (u0 * F) := by rw [a0]; grind
    rw [b1, b0]; grind
  rw [e2, e1, h2]
  generalize z * H1 = A
  generalize (x + 1) * H0 = B
  have mp : 0 < m := by
    apply LinearOrder.lt_of_not_le; intro hle
    have := mul_le_left (Std.le_of_lt hl) hle; grind
  have s := mul_nonneg' (Std.le_of_lt mp) (sq_nn (A + l * B))
  have e : m * ((A + l * B) * (A + l * B)) = m * (A * A) + 2 * (l * m) * (A * B) + (l * m) * l * (B * B) := by grind
  rw [e, hm] at s
  grind

theorem growth {X l : ℝ} (hX : 0 ≤ X) (hl : 0 < l) :
    ∃ C, 1 ≤ C ∧ ∀ z, z * z ≤ X → ∀ d, u z d ≤ C * (1 + 2 * l) ^ d := by
  have mp := Noise.inv_pos' hl
  have hm := Field.mul_inv_cancel (a := l) (by grind)
  generalize l⁻¹ = m at *
  obtain ⟨D, hD⟩ := Real.archimedean ((1 + m) * X * m)
  have k0 : 0 ≤ (1 + m) * X := mul_nonneg' (by grind) hX
  have hD' : (1 + m) * X ≤ l * (D : ℝ) := by
    have := mul_le_left (Std.le_of_lt hl) hD
    rw [show l * ((1 + m) * X * m) = (1 + m) * X by grind] at this; exact this
  generalize hQ : (1 + m) * X + 1 + l + X = Q
  have Q1 : 1 ≤ Q := by grind
  refine ⟨Q ^ (D + 1), Noise.one_le_pow' Q1 _, fun z hz => ?_⟩
  have kz : (1 + m) * (z * z) ≤ (1 + m) * X := mul_le_left (by grind) hz
  have A : ∀ d, u z d ≤ Q ^ d ∧ u z (d + 1) ≤ Q ^ (d + 1) := by
    intro d
    induction d with
    | zero => rw [u_zero, u_one, Semiring.pow_succ, Semiring.pow_zero]; constructor <;> grind
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      have st := u_step z hl hm d
      have d0 := cast_nn d
      have P := Noise.one_le_pow' Q1 d
      have n1 := u_nonneg z (d + 1)
      have t1 := Noise.mul_le_mul4 (mul_nonneg' (by grind) (sq_nn z)) kz n1 ih.2
      have t2 := mul_le_left (mul_nonneg' (show 0 ≤ 1 + l by grind) (show 0 ≤ (d : ℝ) + 1 by grind)) ih.1
      rw [show d + 1 + 1 = d + 2 from rfl]
      apply Noise.le_of_mul_le (c := (d : ℝ) + 2) (by grind)
      rw [show d + 2 = d + 1 + 1 from rfl, Semiring.pow_succ Q (d + 1)]
      rw [Semiring.pow_succ Q d] at *
      generalize Q ^ d = Y at *
      have YQ : Y ≤ Y * Q := by have := mul_le_left (show 0 ≤ Y by grind) Q1; grind
      have t3 := mul_le_left (mul_nonneg' (show 0 ≤ 1 + l by grind) (show 0 ≤ (d : ℝ) + 1 by grind)) YQ
      have t4 := mul_nonneg' (mul_nonneg' k0 (show 0 ≤ (d : ℝ) + 1 by grind)) (show 0 ≤ Y * Q by grind)
      have t5 := mul_nonneg' (show 0 ≤ 1 + l by grind) (show 0 ≤ Y * Q by grind)
      have t6 := mul_nonneg' (mul_nonneg' hX (show 0 ≤ (d : ℝ) + 2 by grind)) (show 0 ≤ Y * Q by grind)
      have e : ((d : ℝ) + 2) * (Y * Q * Q) = ((d : ℝ) + 2) * (Y * Q) * ((1 + m) * X + 1 + l + X) := by rw [hQ]; grind
      rw [e, show d + 1 + 1 = d + 2 from rfl]
      generalize Y * Q = Z at *
      generalize (1 + m) * X = κ at *
      grind
  have g1 : (1 : ℝ) ≤ 1 + 2 * l := by grind
  have small : ∀ d, d ≤ D + 1 → u z d ≤ Q ^ (D + 1) * (1 + 2 * l) ^ d := fun d hd => by
    have a := Noise.pow_le_pow_exp Q1 hd
    have b := mul_le_left (show 0 ≤ Q ^ (D + 1) from pow_nonneg' (by grind) _) (Noise.one_le_pow' g1 d)
    have := (A d).1
    grind
  have B : ∀ d, u z d ≤ Q ^ (D + 1) * (1 + 2 * l) ^ d ∧ u z (d + 1) ≤ Q ^ (D + 1) * (1 + 2 * l) ^ (d + 1) := by
    intro d
    induction d with
    | zero => exact ⟨small 0 (by omega), small 1 (by omega)⟩
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      by_cases hd : d + 1 + 1 ≤ D + 1
      · exact small _ hd
      · have st := u_step z hl hm d
        have d0 := cast_nn d
        have dD : (D : ℝ) ≤ (d : ℝ) + 2 := by
          have : (D : ℝ) ≤ ((d + 1 + 1 : Nat) : ℝ) := Noise.cast_le (by omega)
          rw [cast_succ, cast_succ] at this; grind
        have kl : (1 + m) * (z * z) ≤ l * ((d : ℝ) + 2) := by
          have := mul_le_left (Std.le_of_lt hl) dD; grind
        have C0 : 0 ≤ Q ^ (D + 1) := pow_nonneg' (by grind) _
        have G0 : 0 ≤ (1 + 2 * l) ^ d := pow_nonneg' (by grind) _
        have t1 := Noise.mul_le_mul4 (mul_nonneg' (by grind) (sq_nn z)) kl (u_nonneg z (d + 1)) ih.2
        have t2 := mul_le_left (mul_nonneg' (show 0 ≤ 1 + l by grind) (show 0 ≤ (d : ℝ) + 1 by grind)) ih.1
        rw [show d + 1 + 1 = d + 2 from rfl]
        apply Noise.le_of_mul_le (c := (d : ℝ) + 2) (by grind)
        rw [show d + 2 = d + 1 + 1 from rfl, Semiring.pow_succ _ (d + 1)]
        rw [Semiring.pow_succ _ d] at *
        have Y0 := mul_nonneg' C0 G0
        rw [show d + 1 + 1 = d + 2 from rfl]
        generalize (1 + 2 * l) ^ d = G at *
        generalize Q ^ (D + 1) = C at *
        have t3 := mul_nonneg' (mul_nonneg' (show 0 ≤ 1 + l by grind) (show 0 ≤ (d : ℝ) + 2 by grind)) (mul_nonneg' (Std.le_of_lt hl) Y0)
        have t4 := mul_nonneg' (show 0 ≤ 1 + l by grind) Y0
        generalize u z (d + 2) = w at *
        grind
  exact fun d => (B d).1

theorem pow_quad {η : ℝ} (h : 0 ≤ η) (n : Nat) : 1 + (n : ℝ) * η + (n : ℝ) * ((n : ℝ) - 1) * (η * η) / 2 ≤ (1 + η) ^ n := by
  induction n with
  | zero => rw [Noise.cast_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    have a := mul_le_right (show 0 ≤ 1 + η by grind) ih
    have n1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      cases n with
      | zero => rw [Noise.cast_zero]; grind
      | succ k => rw [cast_succ]; exact mul_nonneg' (by have := cast_nn k; grind) (by have := cast_nn k; grind)
    have b := mul_nonneg' n1 (mul_nonneg' h (mul_nonneg' h h))
    rw [cast_succ, Semiring.pow_succ]
    grind

theorem decay {θ K ε : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ M0 : Nat, ∀ M : Nat, M0 ≤ M → K * (((M : ℝ) + 2) * θ ^ (M + 1)) ≤ ε := by
  have ip := Noise.inv_pos' h0
  have im := Field.mul_inv_cancel (a := θ) (by grind)
  generalize θ⁻¹ = j at *
  have j1 : 1 < j := by
    apply LinearOrder.lt_of_not_le; intro hle
    have := mul_le_left (Std.le_of_lt h0) hle; grind
  generalize hη : j - 1 = η
  have ηp : 0 < η := by grind
  have w := mul_pos' hε (mul_pos' ηp ηp)
  have wi := Field.mul_inv_cancel (a := ε * (η * η)) (by grind)
  obtain ⟨M0, hM0⟩ := Real.archimedean (4 * K * (ε * (η * η))⁻¹)
  refine ⟨M0, fun M hM => ?_⟩
  have MM : (M0 : ℝ) ≤ (M : ℝ) := Noise.cast_le hM
  have a := mul_le_right (Std.le_of_lt w) (Std.le_trans hM0 MM)
  have a' : 4 * K ≤ (M : ℝ) * (ε * (η * η)) := by
    rw [Semiring.mul_assoc (4 * K), Field.inv_mul_cancel (by grind), Semiring.mul_one] at a; exact a
  have q := pow_quad (Std.le_of_lt ηp) (M + 1)
  have y0 : 0 ≤ θ ^ (M + 1) := pow_nonneg' (Std.le_of_lt h0) _
  have e : θ ^ (M + 1) * (1 + η) ^ (M + 1) = 1 := by
    rw [← CommSemiring.mul_pow, show θ * (1 + η) = 1 by grind, Semiring.one_pow]
  have b := mul_le_left y0 q
  rw [e, cast_succ] at b
  have M0' := cast_nn M
  have c := mul_nonneg' y0 (mul_nonneg' (show 0 ≤ (M : ℝ) + 1 by grind) (Std.le_of_lt ηp))
  generalize θ ^ (M + 1) = y at *
  have d : y * (((M : ℝ) + 1) * (M : ℝ) * (η * η)) ≤ 2 := by grind
  have d1 := mul_le_left (Std.le_of_lt hε) d
  have d2 := mul_le_right (mul_nonneg' (show 0 ≤ (M : ℝ) + 1 by grind) y0) a'
  have d3 := mul_nonneg' hK (mul_nonneg' M0' y0)
  grind

end MehAux
end Rej
