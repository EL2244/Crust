import Aggregate.Inner.Proof.Unpack.Split
import Aggregate.Inner.Statement.Relation

open Finset Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Iop.Mod

open Aggregate.Iop.Decode hiding Shard Derived Digits Ok InRanges Shows vals phase

namespace Split

def shown (words : ℕ → W) (ρ : ℕ) : ℕ → W :=
  fun x => if start ρ ≤ x ∧ x < start ρ + 96 then words (96 * ρ + (x - start ρ)) else 0

theorem elem_eq (words : ℕ → W) (ρ : ℕ) : elem words ρ = held (shown words ρ) ρ := rfl

variable {L words : ℕ → W} {ρ u : ℕ}

theorem plane_in (h : Shows L words ρ) (hu : u < 256) {π : ℕ}
    (hπ : 36 + 40 * (ρ % 2) ≤ π ∧ π < 60 + 40 * (ρ % 2)) :
    plane (shown words ρ) π u = plane L π u := by
  have hs : start ρ = 144 + 160 * (ρ % 2) := by unfold start; omega
  have := h (16 * (π / 4) + u / 16 - start ρ) (by omega)
  rw [show start ρ + (16 * (π / 4) + u / 16 - start ρ) = 16 * (π / 4) + u / 16 by omega] at this
  unfold plane shown
  rw [if_pos (by omega), this]

theorem plane_out (hu : u < 256) {π : ℕ}
    (hπ : π < 36 + 40 * (ρ % 2) ∨ 60 + 40 * (ρ % 2) ≤ π) : plane (shown words ρ) π u = 0 := by
  have hs : start ρ = 144 + 160 * (ρ % 2) := by unfold start; omega
  unfold plane shown
  rw [if_neg (by omega)]
  simp [bit]

theorem bits_in (h : Shows L words ρ) (hu : u < 256) {π n : ℕ}
    (hπ : 36 + 40 * (ρ % 2) ≤ π ∧ π + n ≤ 60 + 40 * (ρ % 2)) :
    bits (shown words ρ) π n u = bits L π n u :=
  sum_congr rfl fun e he => by rw [plane_in h hu (by have := mem_range.1 he; omega)]

theorem bits_out (hu : u < 256) {π n : ℕ} (hπ : π + n ≤ 36 + 40 * (ρ % 2)) :
    bits (shown words ρ) π n u = 0 :=
  sum_eq_zero fun e he => by rw [plane_out hu (by have := mem_range.1 he; omega), mul_zero]

theorem rest_range (L : ℕ → W) (ρ u : ℕ) : 0 ≤ rest L ρ u ∧ rest L ρ u ≤ 4195894 := by
  have h1 := loD_range L 0 u
  have h2 := hiD_range L 0 u
  have h3 := bits_range L (20 + 40 * (ρ % 2)) 16 u
  unfold rest
  split_ifs <;> constructor <;> omega

end Split

open Aggregate.Iop.Mod.Split in
theorem split_all : SplitStmt := by
  intro L words ρ h u hu
  refine ⟨?_, rest_range L ρ u⟩
  rw [elem_eq]
  unfold held rest
  by_cases hρ : ρ % 2 = 0
  · simp only [if_pos hρ]
    have a := bits_add L 20 16 3 u
    have b := bits_add (shown words ρ) 20 16 3 u
    unfold c1 loD Z
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, hρ,
      Nat.add_zero] at a b ⊢
    rw [a, b, bits_out (π := 0) hu (by omega), plane_out (π := 19) hu (by omega),
      bits_out (π := 20) hu (by omega), bits_in (π := 36) h hu (by omega),
      plane_in (π := 39) h hu (by omega), bits_in (π := 40) h hu (by omega),
      plane_in (π := 59) h hu (by omega)]
    ring
  · have h1 : ρ % 2 = 1 := by omega
    simp only [if_neg hρ]
    have a := bits_add L 60 16 3 u
    have b := bits_add (shown words ρ) 60 16 3 u
    unfold c2 hiD Z
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, h1]
      at a b ⊢
    rw [a, b, bits_out (π := 10) hu (by omega), plane_out (π := 19) hu (by omega),
      bits_out (π := 60) hu (by omega), bits_in (π := 76) h hu (by omega),
      plane_in (π := 79) h hu (by omega), bits_in (π := 80) h hu (by omega),
      plane_in (π := 99) h hu (by omega)]
    ring

end Aggregate.Iop.Mod
