import Graupel.Proof.GLawGVGDefs
open Graupel.Rejection Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

noncomputable def Lstat (ρ nat eps r : ℝ) (v : ι → ℝ) (y : ι → ℝ) : ℝ :=
  nat * (logRatio (ρ ^ 2) v y + eps * (-(y ⬝ᵥ v) / ρ ^ 2) - r)

noncomputable def dec (t : ℕ) (fk : ℤ) (s2 : ℝ) : ℂ := Real.exp ((2 * Real.pi * fk / t) ^ 2 * s2 / 2)

noncomputable def ztOf {K : ℕ} (P : TestPlan) (Z : Band K) (dS : Fin K → ℂ) (ρ nat eps : ℝ)
    (v : J → V → ι → ℝ) (r : J → V → ℝ) (j : J) (a : V) (l : Fin P.modulus) (y : ι → ℝ) : ℝ :=
  (Z.eval P.modulus (fun k => dec P.modulus (Z.freq k) ((1 - ρ ^ 2) * nat ^ 2 * (1 + eps) ^ 2 * normSq (v j a) / ρ ^ 4))
      ((l : ℝ) - Lstat ρ nat eps (r j a) (v j a) y) - Z.eval P.modulus dS l) / (1 + Z.eval P.modulus dS l)

structure GateNumV (P : TestPlan) (q : ℤ → ℝ) {K : ℕ} (Z : Band K) (dS : Fin K → ℂ) (U : Use Y V Ξ P)
    (S : Source Ξ ι) (ρ nat eps bb Smax cap : ℝ) (C : ℕ → ℝ) : Prop where
  plan : P.OK
  q_nonneg : ∀ a, 0 ≤ q a
  q_per : ∀ a, q (a + P.modulus) = q a
  q_sum : ∑ a : Fin P.modulus, q a = 1
  mask_sum : ∀ j a ξ, ∑ lam, U.Pm j a ξ lam = 1
  mask : ∀ j a ξ lam, |U.Pm j a ξ lam - 1 / 2 ^ P.maskBits| ≤ C 0 / 2 ^ P.maskBits
  stat : ∀ j a ξ, (U.Sint j a (S.x ξ) : ℝ) = Lstat ρ nat eps (U.r j a) (U.v j a) (S.x ξ)
  eps_le : |eps| ≤ C 1
  r_le : ∀ j a, |U.r j a| ≤ C 2
  v_le : ∀ j a, normSq (U.v j a) ≤ bb ^ 2 * ρ ^ 2
  winA : ∀ l < P.modulus, ∀ s : ℤ, -C 5 ≤ s / nat → s / nat ≤ C 6 →
    |TestPlan.acceptedSum P q (TestPlan.uniformWeight P) l s - Real.exp (s / nat) * TestPlan.acceptedMass P q l| ≤
      (C 3 + C 4 * |s / nat|) * (Real.exp (s / nat) * TestPlan.acceptedMass P q l)
  w0_lo : ∀ l < P.modulus, C 7 * (1 - C 8) * refSum P (1 / nat) l 0 P.low ≤ TestPlan.acceptedMass P q l
  w0_hi : ∀ l < P.modulus, TestPlan.acceptedMass P q l ≤ C 7 * (1 + C 9) * refSum P (1 / nat) l 0 P.low
  w1 : ∀ l < P.modulus, ∀ s : ℤ, 0 ≤ s → s ≤ C 11 →
    C 7 * (1 - C 10) * refSum P (1 / nat) l s P.floor ≤ keptSum P q (TestPlan.uniformWeight P) l s P.floor
  wup : ∀ l < P.modulus, ∀ s : ℤ, 0 ≤ s → s ≤ C 11 →
    TestPlan.acceptedSum P q (TestPlan.uniformWeight P) l s ≤ C 7 * (1 + C 12) * Real.exp (s / nat) * refSum P (1 / nat) l 0 P.low
  zlow : ∀ y : ℤ, |P.modulus * (∑ lam, 1 / 2 ^ P.maskBits * q (y - P.maskOf lam - P.offset)) - 1 - Z.eval P.modulus (fun _ => 1) y|
    ≤ C 13
  zstar : ∀ l : Fin P.modulus, |Z.eval P.modulus dS l| ≤ C 14
  zstar_sum : ∑ l : Fin P.modulus, Z.eval P.modulus dS l = 0
  f_ne : ∀ k, ¬ (P.modulus : ℤ) ∣ Z.freq k
  zsup : ∀ (s2 : ℝ), 0 ≤ s2 → s2 ≤ (1 - ρ ^ 2) * nat ^ 2 * (1 + C 1) ^ 2 * bb ^ 2 / ρ ^ 2 →
    (∑ k, ‖Z.coeff k‖ * Real.exp ((2 * Real.pi * Z.freq k / P.modulus) ^ 2 * s2 / 2) + C 14) / (1 - C 14) ≤ C 15
  zres : ∀ (mu b2 : ℝ), 0 ≤ b2 → b2 ≤ nat ^ 2 * (1 + C 1) ^ 2 * bb ^ 2 →
    |mu| ≤ nat * ((1 + C 1) * bb ^ 2 / 2 + C 2) →
    (∑ l : Fin P.modulus, bandDensity P Z dS l * ((Z.eval P.modulus
      (fun k => Complex.exp (-(Complex.I * (2 * Real.pi * Z.freq k / P.modulus * mu))) *
        Real.exp (-((2 * Real.pi * Z.freq k / P.modulus) ^ 2 * b2 / 2))) l - Z.eval P.modulus dS l) /
      (1 + Z.eval P.modulus dS l)) ^ 2) ≤ C 16 ^ 2
  P0_eq : ∀ l, U.P0 l = bandDensity P Z dS l

noncomputable def K0 (P : TestPlan) (nat : ℝ) : ℝ :=
  1 / 2 ^ P.maskBits * Real.exp (-(P.low / nat)) / (1 - Real.exp (-(P.gap / nat)))

structure Arith (P : TestPlan) (ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ) (C : ℕ → ℝ) : Prop where
  pos : 0 < ρ ∧ ρ < 1 ∧ 0 < nat ∧ 0 < bb ∧ 0 ≤ Smax ∧ Smax ≤ cap
  small : 0 ≤ C 0 ∧ C 0 < 1 ∧ 0 ≤ C 1 ∧ 0 ≤ C 2 ∧ 0 ≤ C 3 ∧ 0 ≤ C 4 ∧ 0 < C 7 ∧ 0 ≤ C 8 ∧ C 8 < 1 ∧
    0 ≤ C 9 ∧ 0 ≤ C 10 ∧ C 10 < 1 ∧ 0 ≤ C 12 ∧ 0 ≤ C 13 ∧ 0 ≤ C 14 ∧ C 14 < 1
  x1 : cap + C 1 * (cap + bb ^ 2 / 2) + C 2 ≤ C 5
  x2 : Smax + C 1 * (cap + bb ^ 2 / 2) + C 2 ≤ C 6
  smL : Smax + C 1 * (cap + bb ^ 2 / 2) + C 2 ≤ ((P.low : ℝ) - P.floor - P.gap) / nat
  s_lo : C 1 * (cap + bb ^ 2 / 2) + C 2 ≤ Smax
  s_cap : nat * (cap + C 1 * (cap + bb ^ 2 / 2) + C 2) ≤ C 11
  ρ0 : C 3 + C 4 * (bb ^ 2 / 2 + C 2) + C 0 +
      (let Xm := C 1 * (cap + bb ^ 2 / 2) * Real.exp (C 1 * (cap + bb ^ 2 / 2))
       let Ym := C 3 + C 4 * ((1 + C 1) * (cap + bb ^ 2 / 2) + bb ^ 2 / 2 + C 2)
       Xm * Ym + Xm * C 0 + Ym * C 0 + Xm * Ym * C 0) ≤ ρ0
  η : C 1 * Real.exp (C 1 * (cap + bb ^ 2 / 2)) + C 4 * (1 + C 1) ≤ η
  ρ1_up : (1 + C 0) * (1 + C 12) * Real.exp (C 1 * (cap + bb ^ 2 / 2)) / (1 - C 8) ≤ 1 + ρ1
  ρ1_lo : (1 - (1 - C 0) * (1 - C 10) * Real.exp (-(C 1 * (cap + bb ^ 2 / 2))) / (1 + C 9)) *
      Real.exp (cap - Smax) ≤ ρ1
  gb_K : C 7 * K0 P nat * Real.exp (C 1 * (cap + bb ^ 2 / 2) + C 2) * P.modulus ≤ gb * (1 - C 14)
  gb_g : Real.exp (C 2) * C 7 * (1 + C 9) * K0 P nat * P.modulus ≤ gb * (1 - C 14)
  cb : gb * Real.exp Smax ≤ cb
  zs : C 15 ≤ zs
  zh : (C 13 + C 0 * (1 + C 15 + C 13)) / (1 - C 14) ≤ zh
  res : 0 ≤ C 16 ∧ C 16 ≤ res

def GateOfNum (Ξ ι J V : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J]
    [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (P : TestPlan) (q : ℤ → ℝ) (K : ℕ) (Z : Band K) (dS : Fin K → ℂ)
    (U : Use Y V Ξ P) (S : Source Ξ ι) (ρ nat eps bb Smax cap gb cb ρ0 η ρ1 zs zh res : ℝ)
    (C : ℕ → ℝ), GateNumV P q Z dS U S ρ nat eps bb Smax cap C →
    Arith P ρ nat bb Smax cap gb cb ρ0 η ρ1 zs zh res C →
    FairWithin S ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res (U.acts P q S)
      (fun j a l => ztOf P Z dS ρ nat eps U.v U.r j a l)

end Mldsa.LawG.VG
