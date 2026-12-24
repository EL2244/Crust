import Graupel.Proof.Rejection.HermMehlerAll
import Graupel.Proof.Rejection.NumSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

namespace Mldsa.LawG.Asm

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma h_zero (y : ℝ) : h' 0 y = 1 := by simp [h', He']

theorem exp1_f0 (L : Law Ω) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Exp1 (L.f0 ρ) (L.c ρ) := by
  obtain ⟨-, hc, hm, hcont, -, hp⟩ := herm_f0 Ω L ρ h0 h1
  have c0 : L.c ρ 0 = 1 := (herm_lowcoeffs Ω L ρ).1
  refine ⟨hcont.measurable, hm 2, c0, hc, ?_⟩
  have i1 : Integrable (L.f0 ρ) gaussian₁ := memLp_one_iff_integrable.1 (hm 1)
  have e1 : ∫ y, L.f0 ρ y ∂gaussian₁ = 1 := by simpa [h_zero, c0] using hc 0
  have i2 : Integrable (fun y => (L.f0 ρ y - 1) ^ 2) gaussian₁ :=
    ((hm 2).sub (memLp_const 1)).integrable_sq
  have e2 : ∫ y, L.f0 ρ y ^ 2 ∂gaussian₁ = (∫ y, (L.f0 ρ y - 1) ^ 2 ∂gaussian₁) + 1 := by
    have : (fun y => L.f0 ρ y ^ 2) = fun y => (L.f0 ρ y - 1) ^ 2 + (2 * L.f0 ρ y - 1) := by
      funext y; ring
    have i3 : Integrable (fun y => 2 * L.f0 ρ y - 1) gaussian₁ := (i1.const_mul 2).sub (integrable_const 1)
    rw [this, integral_add i2 i3, integral_sub (i1.const_mul 2) (integrable_const 1),
      integral_const_mul, e1]
    simp; ring
  rw [e2]
  have hs := hp.add (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  convert hs using 2 with k
  unfold Law.d
  split_ifs with hk
  · subst hk; simp [c0]
  · simp

lemma d_eq (L : Law Ω) (ρ : ℝ) : L.d ρ = fun k => if k = 0 then 0 else L.c ρ k := rfl

section
variable (hW : WickS ι) (h2 : L2S ι) (d : ℕ → ℝ) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
include hW h2 hU

lemma FrK_mem (r K : ℕ) (p : ℝ≥0) : MemLp (FrK d U r K) p (gaussian ι) := by
  rw [h2.FrK_eq d U r K hU]; exact hW.memLp _ p

lemma GK_mem (K : ℕ) (p : ℝ≥0) : MemLp (GK d U K) p (gaussian ι) :=
  memLp_finsetSum _ fun r _ => FrK_mem hW h2 d hU r K p

end

lemma GK_split [Nonempty ι] (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (K : ℕ) (y : ι → ℝ) :
    GK d U K y = FrK d U 1 K y + Num.G2 d U K y := by
  unfold GK Num.G2
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  rw [← Finset.insert_Icc_add_one_left_eq_Icc h1, sum_insert (by simp)]
  rfl

lemma low_sum [Nonempty ι] (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (y : ι → ℝ) :
    Num.P20 d U y + Num.P12 d U y + Num.P6 d U y = ∑ K ∈ range 64, GK d U K y := by
  unfold Num.P20 Num.P12 Num.P6
  have a := sum_range_add_sum_Ico (fun K => GK d U K y) (show 33 ≤ 64 by norm_num)
  have b := sum_range_add_sum_Ico (fun K => FrK d U 1 K y) (show 19 ≤ 33 by norm_num)
  have c : ∑ K ∈ range 33, GK d U K y =
      ∑ K ∈ range 33, FrK d U 1 K y + ∑ K ∈ range 33, Num.G2 d U K y := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun K _ => GK_split d U K y
  linarith

noncomputable def Rem (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  L.F ρ U y - 1 - ∑ K ∈ range 64, GK (L.d ρ) U K y

end Mldsa.LawG.Asm
