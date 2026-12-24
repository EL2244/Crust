import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Mldsa87.Witness.Live.SampBase
open Rime.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Rime.Mldsa87.Samp
open Rime.Lemmas.Sampler (Blk blk magOf ladSum half)
open Rime.Live (Even)
open Rime.Mldsa87.Live (zeroBits ofBits bit_ofBits value_zero Flat)
set_option maxRecDepth 100000
def spike (a : ℤ) : Pair := (fun i => if i.val = 0 then a else 0, 0)
abbrev unit : Pair := spike 1
def unitBits (p : ℕ) : Bool := p = 0 || Live.zeroBits [] [] p
theorem unit_bits : ∀ g < 60, idxOf unitBits g = (if g = 0 then 1 else 0) ∧ hiOf unitBits g = 1 ∧ loOf unitBits g = 0 ∧
    unitBits (480 + g) = false := by decide +kernel
theorem unit_wide : Live.Even (261, 256) [] ∧ Live.Even (112, 256) [] ∧ 2 ^ 61 ≤ (blk 261 256).thr.getD 1 0 := by decide +kernel
theorem flat_bits : Live.Flat [] [] := by decide +kernel
theorem value_unit {B₁ B₂ : Blk} (m₁ : B₁.m = []) (t : 2 ^ 61 ≤ B₁.thr.getD 1 0) : value unitBits B₁ B₂ 0 = (1, false) := by
  obtain ⟨a, b, c, d⟩ := unit_bits 0 (by decide)
  have t' : ((1 * 2 ^ 60 + 0 : ℕ) : ℤ) < B₁.thr.getD 1 0 := by push_cast; omega
  unfold value magOf
  simp only [a, b, c, d, m₁, if_true, Nat.ofNat_pos, if_pos t']
  refine Prod.ext (by simp [ladSum, half]) (decide_eq_false fun e => ?_)
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)] at e; omega
def unitStr : Strings := fun j y => if j.val < 7 then Live.ofBits unitBits j y else Live.ofBits (Live.zeroBits [] []) j y
theorem unit_bit (i : ℕ) (hi : i < 64) : unitStr.bit i = if i = 0 then unitBits else Live.zeroBits [] [] := by
  have z (p) (hp : 7616 ≤ p) : Live.zeroBits [] [] p = false := by unfold Live.zeroBits; exact if_pos hp
  split
  · next e =>
    rw [← Live.bit_ofBits unitBits (fun p hp => by simp [unitBits, z p hp]; omega) i hi]
    funext p; simp only [Strings.bit, unitStr]; split
    · rw [if_pos (by omega)]
    · rfl
  · rw [← Live.bit_ofBits _ z i hi]
    funext p; simp only [Strings.bit, unitStr]; split
    · rw [if_neg (by omega)]
    · rfl
attribute [local irreducible] blk value Live.zeroBits Live.ofBits unitStr
theorem samp_unit : gaussianSample (261, 256) (112, 256) unitStr = some unit := by
  obtain ⟨⟨e₁, t₁, a₁⟩, ⟨e₂, t₂, a₂⟩, t⟩ := unit_wide
  have val : ∀ i < 64, ∀ g < 60, value (unitStr.bit i) (blk 261 256) (blk 112 256) g = (if i = 0 ∧ g = 0 then 1 else 0, false) := by
    intro i hi g hg
    have zero (b) (a : idxOf b g = 0) (h : hiOf b g = 1) : value b (blk 261 256) (blk 112 256) g = (0, false) := by
      by_cases k : g < 28
      · refine Live.value_zero _ _ _ _ a h ?_ ?_ ?_ <;> rw [if_pos k]
        exacts [t₁, a₁, by rw [show (blk 261 256).m = [] from e₁]; rfl]
      · refine Live.value_zero _ _ _ _ a h ?_ ?_ ?_ <;> rw [if_neg k]
        exacts [t₂, a₂, by rw [show (blk 112 256).m = [] from e₂]; rfl]
    rw [unit_bit i hi]
    by_cases k : i = 0
    · by_cases l : g = 0
      · subst l; rw [if_pos k, if_pos ⟨k, rfl⟩]; exact value_unit e₁ t
      · rw [if_pos k, if_neg fun q => l q.2]; exact zero _ ((unit_bits g hg).1.trans (if_neg l)) (unit_bits g hg).2.1
    · rw [if_neg k, if_neg fun q => k q.1]; exact zero _ (flat_bits g hg).1 (flat_bits g hg).2.1
  unfold gaussianSample
  generalize blk 261 256 = B₁ at val ⊢; generalize blk 112 256 = B₂ at val ⊢; generalize unitStr.bit = X at val ⊢
  have tie : (sampleVec X B₁ B₂).2 = false := List.any_eq_false.2 fun i hi => by
    rw [ties, List.filter_eq_nil_iff.2 fun g hg => by rw [val i (List.mem_range.1 hi) g (List.mem_range.1 hg)]; simp]
    decide
  have get : ∀ k < 3840, (sampleVec X B₁ B₂).1.getD k 0 = if k = 0 then 1 else 0 := fun k hk => by
    unfold sampleVec
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
      val _ (by omega) _ (by omega)]
    exact if_congr (by omega) rfl rfl
  generalize sampleVec X B₁ B₂ = r at tie get ⊢
  simp only [tie, Bool.false_eq_true, if_false]
  refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;> have := k.2
  · exact get _ (by omega)
  · exact (get _ (by omega)).trans (if_neg (by omega))
end Rime.Mldsa87.MaskedForm.Witness.Controls
