import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hybrids.GPCond
import Rime.Proof.Lemmas.Hybrids.GPFold

open scoped ENNReal BigOperators Classical
open MeasureTheory

namespace Rime.Lemmas.GaussianHints.Peel
open Rime.Lemmas.Hybrids (DG wP cond Nd nsq)
open Rime.Lemmas.Hybrids.GP (Nw Cn cosum SmA Nw_eq cosum_mem wd wd_one step_term le_sqrt2_cond)

set_option linter.unusedSectionVars false

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]

noncomputable def Sf (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (n : ℕ) (v : Fin n → ι → ℝ) (w : Fin n → G)
    (v0 : ι → ℝ) (R : ι → ℤ) : ℝ≥0∞ :=
  ∑' t : Fin n → ι → ℤ, (∏ i, if Ab (t i) = w i then Nw s (-v i) (t i) else 0) * Nw s (-v0) (R - ∑ i, t i)

theorem Sf_zero (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (v : Fin 0 → ι → ℝ) (w : Fin 0 → G) (v0 : ι → ℝ)
    (R : ι → ℤ) : Sf Ab s 0 v w v0 R = Nw s (-v0) R := by
  unfold Sf
  rw [tsum_eq_single (fun i => Fin.elim0 i) fun b h => absurd (Subsingleton.elim _ _) h]
  simp

theorem Sf_succ (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (n : ℕ) (v : Fin (n + 1) → ι → ℝ) (w : Fin (n + 1) → G)
    (v0 : ι → ℝ) (R : ι → ℤ) :
    Sf Ab s (n + 1) v w v0 R = ∑' a, (if Ab a = w 0 then Nw s (-v 0) a else 0) *
      Sf Ab s n (fun i => v i.succ) (fun i => w i.succ) v0 (R - a) := by
  unfold Sf
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι → ℤ).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [sub_add_eq_sub_sub, mul_assoc]
theorem Sf_mem {Ab : (ι → ℤ) →+ G} {s : ι → ℝ} {ε : ℝ} {U : ℝ≥0∞} (hS : SmA Ab s ε U) (hs : ∀ i, 0 < s i) :
    ∀ (n : ℕ) (v : Fin n → ι → ℝ) (w : Fin n → G) (v0 : ι → ℝ) (R : ι → ℤ),
      (ENNReal.ofReal (1 - ε) * U) ^ n * Nw (wd s (n + 1)) (-(v0 + ∑ i, v i)) R ≤ Sf Ab s n v w v0 R ∧
      Sf Ab s n v w v0 R ≤ (ENNReal.ofReal (1 + ε) * U) ^ n * Nw (wd s (n + 1)) (-(v0 + ∑ i, v i)) R := by
  intro n
  induction n with
  | zero =>
    intro v w v0 R
    rw [Sf_zero]
    simp [wd_one]
  | succ n ih =>
    intro v w v0 R
    set V' := v0 + ∑ i, v (Fin.succ i) with hV'
    have hsum : v 0 + V' = v0 + ∑ i, v i := by rw [Fin.sum_univ_succ, hV']; abel
    set N := Nw (wd s (n + 1 + 1)) (-(v0 + ∑ i, v i)) R with hN
    set σc : ι → ℝ := fun i => s i * √(((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1)) with hσc
    set ctr : ι → ℝ := fun i => ((R i : ℝ) + (v 0 + V') i) / ((n + 1 : ℕ) + 1) - v 0 i with hctr
    have key : ∀ a, (if Ab a = w 0 then Nw s (-v 0) a else 0) * Nw (wd s (n + 1)) (-V') (R - a) =
        N * (if Ab a = w 0 then Nw σc ctr a else 0) := by
      intro a
      split_ifs
      · rw [step_term hs (Nat.succ_pos n) (v 0) V' R a, hN, ← hsum]
      · simp
    have hsumk : ∑' a, (if Ab a = w 0 then Nw s (-v 0) a else 0) * Nw (wd s (n + 1)) (-V') (R - a) =
        N * cosum Ab σc ctr (w 0) := by
      rw [tsum_congr key, ENNReal.tsum_mul_left]; rfl
    have hc := cosum_mem hS (le_sqrt2_cond hs (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)))
      ctr (w 0)
    have ihv := fun a => ih (fun i => v i.succ) (fun i => w i.succ) v0 (R - a)
    rw [Sf_succ]
    constructor
    · calc (ENNReal.ofReal (1 - ε) * U) ^ (n + 1) * N
          = (ENNReal.ofReal (1 - ε) * U) ^ n * (N * (ENNReal.ofReal (1 - ε) * U)) := by ring
        _ ≤ (ENNReal.ofReal (1 - ε) * U) ^ n * (N * cosum Ab σc ctr (w 0)) := by gcongr; exact hc.1
        _ = ∑' a, (if Ab a = w 0 then Nw s (-v 0) a else 0) *
              ((ENNReal.ofReal (1 - ε) * U) ^ n * Nw (wd s (n + 1)) (-V') (R - a)) := by
            rw [← hsumk, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun a => by ring
        _ ≤ _ := ENNReal.tsum_le_tsum fun a => by gcongr; exact (ihv a).1
    · calc ∑' a, (if Ab a = w 0 then Nw s (-v 0) a else 0) *
              Sf Ab s n (fun i => v i.succ) (fun i => w i.succ) v0 (R - a)
          ≤ ∑' a, (if Ab a = w 0 then Nw s (-v 0) a else 0) *
              ((ENNReal.ofReal (1 + ε) * U) ^ n * Nw (wd s (n + 1)) (-V') (R - a)) :=
            ENNReal.tsum_le_tsum fun a => by gcongr; exact (ihv a).2
        _ = (ENNReal.ofReal (1 + ε) * U) ^ n * (N * cosum Ab σc ctr (w 0)) := by
            rw [← hsumk, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun a => by ring
        _ ≤ (ENNReal.ofReal (1 + ε) * U) ^ n * (N * (ENNReal.ofReal (1 + ε) * U)) := by gcongr; exact hc.2
        _ = _ := by ring

end Rime.Lemmas.GaussianHints.Peel
