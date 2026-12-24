import Aggregate.Unregistered.Proof.Inner.BoolSplitD

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (fullCirc blockCirc sigCirc blockWord sigWord)
open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK

namespace Split

open Aggregate.Iop.Inner.Any.BoolK.SplitA Aggregate.Iop.Inner.Any.BoolK.SplitB Aggregate.Iop.Inner.Any.BoolK.SplitC Aggregate.Iop.Inner.Any.BoolK.SplitD

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (D : Drawn E)

theorem swap (R : Finset ℕ) (m : ℕ) (w : ℕ → E) (T Z : ℕ → ℕ → E) :
    ∑ b ∈ range 64, ∑ l ∈ range 32, ∑ t ∈ range m, (∑ ρ ∈ R, w ρ * T ρ (64 * (m * l + t) + b)) * Z (m * l + t) b =
      ∑ ρ ∈ R, w ρ * ∑ j ∈ range (m * 32), ∑ b ∈ range 64, T ρ (64 * j + b) * Z j b := by
  have e : ∀ b, ∑ l ∈ range 32, ∑ t ∈ range m, (∑ ρ ∈ R, w ρ * T ρ (64 * (m * l + t) + b)) * Z (m * l + t) b =
      ∑ j ∈ range (m * 32), (∑ ρ ∈ R, w ρ * T ρ (64 * j + b)) * Z j b := fun b =>
    (sum_mul_range m 32 fun j => (∑ ρ ∈ R, w ρ * T ρ (64 * j + b)) * Z j b).symm
  simp only [e]
  simp only [sum_mul, mul_sum]
  rw [sum_comm, sum_congr rfl fun j _ => sum_comm, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

def wB (β ρ : ℕ) : E := blk D.rt β * wb B D 0 (bitsOf ρ) + blk D.zt β * wb B D 1 (bitsOf ρ)
def wS (ρ : ℕ) : E := top D.rt * ws B D 0 (bitsOf ρ) + top D.zt * ws B D 1 (bitsOf ρ)

theorem r0 : rOf D 0 = D.rt := rfl
theorem r1 : rOf D 1 = D.zt := rfl

variable [CharP E 2]

theorem mat_block {b β l t : ℕ} (hb : b < 64) (hβ : β < 30) (hl : l < 32) (ht : t < 128) :
    mat B D (bitsOf (2 ^ 17 * b + (2 ^ 12 * l + (128 * β + t)))) =
      ∑ ρ ∈ range (2 ^ 20), wB B D β ρ * tOf E blockCirc ρ (64 * (128 * l + t) + b) := by
  have h : (2 ^ 17 * b + (2 ^ 12 * l + (128 * β + t))) / 2 ^ 7 % 2 ^ 5 = β := by omega
  refine sum_congr rfl fun ρ _ => ?_
  rw [Fin.sum_univ_two, bs_bits _ h, bs_bits _ h, top_bits h, if_pos hβ, if_pos hβ, if_pos hβ,
    ownExt_bits 7 (by norm_num) _ hb hl (by omega) (t := t) (by omega), r0, r1, wB, show (2 : ℕ) ^ 7 = 128 by norm_num]
  ring

theorem mat_sig {b l t : ℕ} (hb : b < 64) (hl : l < 32) (ht : t < 256) :
    mat B D (bitsOf (2 ^ 17 * b + (2 ^ 12 * l + (3840 + t)))) =
      ∑ ρ ∈ range (2 ^ 20), wS B D ρ * tOf E sigCirc ρ (64 * (256 * l + t) + b) := by
  have h : (2 ^ 17 * b + (2 ^ 12 * l + (3840 + t))) / 2 ^ 7 % 2 ^ 5 = 30 + t / 128 := by omega
  have hβ : ¬ 30 + t / 128 < 30 := by omega
  refine sum_congr rfl fun ρ _ => ?_
  rw [Fin.sum_univ_two, bs_bits _ h, bs_bits _ h, top_bits h, if_neg hβ, if_neg hβ, if_neg hβ,
    ownExt_bits 8 (by norm_num) _ hb hl (by omega) (t := t) (by omega), r0, r1, wS, show (2 : ℕ) ^ 8 = 256 by norm_num]
  ring

theorem kon_eq : kon B D = ∑ β ∈ range 30, ∑ ρ ∈ range (2 ^ 20), wB B D β ρ * kOf E blockCirc ρ +
    ∑ ρ ∈ range (2 ^ 20), wS B D ρ * kOf E sigCirc ρ := by
  rw [kon, sum_comm (s := range 30), ← sum_add_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← sum_mul, Fin.sum_univ_two, r0, r1, wS]
  simp only [wB]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, blk_sum, blk_sum]
  ring

variable (z : ℕ → W)

theorem mat_sum : ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 17), mat B D (bitsOf (2 ^ 17 * b + j)) * zb z j b =
    ∑ β ∈ range 30, ∑ ρ ∈ range (2 ^ 20), wB B D β ρ * ∑ j ∈ range (128 * 32), ∑ b ∈ range 64,
        tOf E blockCirc ρ (64 * j + b) * zb (z ∘ blockWord β) j b +
      ∑ ρ ∈ range (2 ^ 20), wS B D ρ * ∑ j ∈ range (256 * 32), ∑ b ∈ range 64,
        tOf E sigCirc ρ (64 * j + b) * zb (z ∘ sigWord) j b := by
  rw [show (2 : ℕ) ^ 6 = 64 by norm_num,
    sum_congr rfl fun b _ => words_split fun j => mat B D (bitsOf (2 ^ 17 * b + j)) * zb z j b, sum_add_distrib,
    sum_comm (s := range 64) (t := range 30), ← swap]
  refine congrArg₂ (· + ·) (sum_congr rfl fun β hβ => ?_) ?_
  · rw [← swap]
    refine sum_congr rfl fun b hb => sum_congr rfl fun l hl => sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [mat_block B D (mem_range.1 hb) (mem_range.1 hβ) (mem_range.1 hl) ht,
      show 2 ^ 12 * l + (128 * β + t) = blockWord β (128 * l + t) by unfold blockWord; omega]
    rfl
  · refine sum_congr rfl fun b hb => sum_congr rfl fun l hl => sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [mat_sig B D (mem_range.1 hb) (mem_range.1 hl) ht,
      show 2 ^ 12 * l + (3840 + t) = sigWord (256 * l + t) by unfold sigWord; omega]
    rfl

theorem two_sides (tl U : ℕ) (hU : U ≤ 256) (t0 : ℕ → ℕ) (P : Prop) [Decidable P] (c : CCirc) (m : ℕ)
    (hz : ∀ j, m ≤ j → z j = 0) (k₀ k₁ : E) :
    k₀ * part B D tl U t0 0 (cS P c) z + k₁ * part B D tl U t0 1 (cS P c) z =
      ∑ ρ ∈ range (2 ^ 20), (k₀ * wrow B D tl U t0 0 (bitsOf ρ) + k₁ * wrow B D tl U t0 1 (bitsOf ρ)) *
          ∑ j ∈ range m, ∑ b ∈ range 64, tOf E c ρ (64 * j + b) * zb z j b +
        (if P then 1 else 0) * ∑ ρ ∈ range (2 ^ 20),
          (k₀ * wrow B D tl U t0 0 (bitsOf ρ) + k₁ * wrow B D tl U t0 1 (bitsOf ρ)) * kOf E c ρ := by
  rw [← wrow_sum B D tl U hU, ← wrow_sum B D tl U hU, mul_sum, mul_sum, mul_sum (s := range (2 ^ 20)),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  rw [row_eq P c m z hz]
  ring

end Split

open Aggregate.Iop.Inner.Any.BoolK.SplitA Aggregate.Iop.Inner.Any.BoolK.SplitB Aggregate.Iop.Inner.Any.BoolK.SplitC Aggregate.Iop.Inner.Any.BoolK.Split in
theorem bool_split : SplitStmt := by
  intro K E _ _ _ _ B D i z hz
  have hb : ∀ β, ∀ j, 128 * 32 ≤ j → (z ∘ blockWord β) j = 0 := fun β j hj =>
    hz _ (by unfold blockWord; omega)
  have hs : ∀ j, 256 * 32 ≤ j → (z ∘ sigWord) j = 0 := fun j hj => hz _ (by unfold sigWord; omega)
  rw [inSlot_eq, rows_blocks, mat_sum, kon_eq,
    sum_congr rfl fun β _ => two_sides B D _ 7 5 (by norm_num) _ _ blockCirc _ (hb β) _ _,
    two_sides B D _ 8 10 (by norm_num) _ _ sigCirc _ hs, sum_add_distrib, ← mul_sum, mul_add, add_add_add_comm]
  rfl

end Aggregate.Iop.Inner.Any.BoolK
