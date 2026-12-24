import Moulin.Proof.Renyi.HLaw
import Moulin.Proof.Renyi.HSpec
import Moulin.Proof.Renyi.HTabMDefs

open Finset

namespace Moulin.Proof.Renyi.H
open Moulin.Proof.Renyi.H.Htab

def SpecCentral : Prop := ∀ (W D dG : ℕ) (A G : List ℕ), A.length ≤ 2 ^ 15 → G.length ≤ 2 ^ dG →
  A.sum ^ 2 * G.sum < 2 ^ W →
  central W D dG A G = ∑ i ∈ range A.length, ∑ j ∈ range G.length, ∑ k ∈ range A.length,
    if i + j + k = 2 * T + D then A.getD i 0 * G.getD j 0 * A.getD k 0 else 0

def SpecExpRev : Prop := ∀ (P q r0 n : ℕ) (a : ℝ), Real.exp a * 2 ^ P ≤ r0 →
  Real.exp (2 * a) * 2 ^ P ≤ q → ∀ t < n,
    Real.exp (a * t ^ 2) * 2 ^ P ≤ ((expRev P q n (2 ^ P) r0).reverse.getD t 0 : ℝ)

def SpecSym : Prop :=
  (∀ P q r0 : ℕ, (Elist P q r0).length = 2 * T + 1 ∧ ∀ s ≤ 2 * T,
    (Elist P q r0).getD s 0 = (expRev P q (T + 1) (2 ^ P) r0).reverse.getD ((s - T) + (T - s)) 0) ∧
  (∀ P qg s0 D : ℕ, (Glist P qg s0 D).length = 2 * D + 1 ∧ ∀ s ≤ 2 * D,
    (Glist P qg s0 D).getD s 0 = (expRev P qg (D + 1) (2 ^ P) s0).reverse.getD ((s - D) + (D - s)) 0 ∧
    (Glist P qg s0 D).headD 0 = (expRev P qg (D + 1) (2 ^ P) s0).reverse.getD D 0)

def SpecTaylor : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
  Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 60 ∧
  Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24

def SpecCounts (N : List ℕ) : Prop := N.length = 2 ^ 15 ∧ (∀ s, 2 * T < s → N.getD s 0 = 0) ∧
  ∀ F : ℤ → ℝ, ∑ ω : Om, F (tv ω) = ∑ s ∈ range (2 * T + 1), (N.getD s 0 : ℝ) * F ((s : ℤ) - T)

def SpecMehlerSum : Prop := ∀ y : ℝ, 0 ≤ y → y * rho ^ 2 < 1 →
  HasSum (fun k => law.c rho k ^ 2 * y ^ k)
    (∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 34 * mehler (y * rho ^ 2) (law.val ω) (law.val ω'))

def SpecLow : Prop := ∀ j, 2 ≤ j → j ≤ 40 → law.d rho (2 * j) ^ 2 ≤ (ubq j : ℝ)

end Moulin.Proof.Renyi.H
