import Moulin.Proof.Renyi.AdXZ

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Ξ : Type} [Fintype Ξ] {Y : Layout ι J}

section C

variable {S : Src Ξ ι} {ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc : ℝ} {A : Acts Y V} {c : StepC}
  {P : Type} [Fintype P] {nc : NormC P} {G : P → (ι → ℝ) → ℝ} {tc tt : P → ℝ}

namespace Ctx

variable (C : Ctx S ρ bb Smax cap gb cb ρ0 η1 η μ ω eb mc A c P nc G tc tt)
include C

lemma potZ (t : P → ℝ) (ht : ∀ π, 0 < t π) : Pot A (Zt ρ Smax gb A nc.q G t) (zOf nc ω eb t) :=
  (C.hP Y A (fun j b => (C.hg0 j b).le) (fun j b => (C.hg1 j b).le)).2.2.2.2.2.2.2.2.2.1 univ _ _
    fun π _ => C.potZ1 t ht π

lemma Zt_nn (t : P → ℝ) (ht : ∀ π, 0 < t π) (s : St ι J V) : 0 ≤ Zt ρ Smax gb A nc.q G t s :=
  sum_nonneg fun π _ => div_nonneg (Real.sqrt_nonneg _) (pow_pos (ht π) _).le

lemma pair_le (s : St ι J V) (j : J) (hs : s.1 j = none) {Φ : (ι → ℝ) → ℝ} {m1 m2 : ℝ}
    (hΦ : Test Y j Φ m1 m2) (t : P → ℝ) (ht : ∀ π, 0 < t π) :
    S.Ex (fun x => lik ρ A (aI ρ A) (bI ρ Smax gb A) s x * sm ρ Φ x) ≤
      m1 * (EWd ρ Smax gb A s.1 + ∑ π, t π) + m2 * Zt ρ Smax gb A nc.q G t s := by
  rw [C.ideal.2.2.2.1 s j Φ hs hΦ.tame hΦ.dep, C.F_fun]
  rw [C.hPa Y ρ Smax gb A C.base univ G (fun π _ => C.tame π) s j Φ hs hΦ.tame hΦ.dep]
  have hprim : ∀ π, mg (Unt Y s.1) (fun z => Φ z * TP ρ Smax gb A s.1 (G π) z) s.2 ≤
      t π * m1 + m2 * √(NP ρ Smax gb A (nc.q π) (G π) s) / t π ^ (nc.q π - 1) := fun π =>
    ((C.hPr Y ρ Smax gb c.β c.ω1 A C.base C.step.vt_le C.step.one_le C.step.W_l2).2.2 (G π) (nc.q π) (C.tame π) (C.q_pos π)).2.2.2.2.2 s j Φ m1 m2 (t π) hs hΦ (ht π)
  have hEW := (C.EW s.1).1
  have e : ∑ π, (t π * m1 + m2 * √(NP ρ Smax gb A (nc.q π) (G π) s) / t π ^ (nc.q π - 1)) =
      m1 * ∑ π, t π + m2 * Zt ρ Smax gb A nc.q G t s := by
    rw [sum_add_distrib, Zt, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun π _ => by ring
    · exact sum_congr rfl fun π _ => by ring
  calc _ ≤ EWd ρ Smax gb A s.1 * m1 +
        ∑ π, (t π * m1 + m2 * √(NP ρ Smax gb A (nc.q π) (G π) s) / t π ^ (nc.q π - 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left hΦ.mean (by linarith)) (sum_le_sum fun π _ => hprim π)
    _ = _ := by rw [e]; ring

lemma Pf_ge (t : P → ℝ) (ht : ∀ π, 0 < t π) (s : St ι J V) :
    EWd ρ Smax gb A s.1 - ∑ π, t π - Zt ρ Smax gb A nc.q G t s ≤ PP ρ Smax gb A (S.F ρ) s := by
  rw [C.F_fun, ((C.hT.2.2.2 Y ρ Smax gb A C.base).2.2.1 univ G (fun π _ => C.tame π) s).1]
  have h : ∀ π, -(t π + √(NP ρ Smax gb A (nc.q π) (G π) s) / t π ^ (nc.q π - 1)) ≤
      PP ρ Smax gb A (G π) s := fun π => by
    have h1 := abs_le_t (PP ρ Smax gb A (G π) s) (t π) (nc.q π) (ht π) (C.q_pos π)
    have h2 : √(PP ρ Smax gb A (G π) s ^ (2 * nc.q π)) ≤ √(NP ρ Smax gb A (nc.q π) (G π) s) :=
      Real.sqrt_le_sqrt (((C.hPr Y ρ Smax gb c.β c.ω1 A C.base C.step.vt_le C.step.one_le C.step.W_l2).2.2 (G π) (nc.q π) (C.tame π) (C.q_pos π)).2.2.2.2.1 s).2.2.1
    have h3 : √(PP ρ Smax gb A (G π) s ^ (2 * nc.q π)) / t π ^ (nc.q π - 1) ≤
        √(NP ρ Smax gb A (nc.q π) (G π) s) / t π ^ (nc.q π - 1) :=
      div_le_div_of_nonneg_right h2 (pow_pos (ht π) _).le
    have := neg_abs_le (PP ρ Smax gb A (G π) s)
    linarith
  have hs := sum_le_sum fun π (_ : π ∈ univ) => h π
  rw [sum_neg_distrib, sum_add_distrib] at hs
  unfold Zt
  linarith

end Ctx

end C

end Moulin.Proof.Renyi.Ad.XL
