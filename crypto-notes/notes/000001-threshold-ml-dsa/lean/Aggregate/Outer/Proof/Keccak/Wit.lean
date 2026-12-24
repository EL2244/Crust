import Aggregate.Outer.Proof.Keccak.Steps
/-! # A witness table for the Keccak layers

This module builds a witness table for step 3 of the outer verifier (section 7.1 of specs/aggregate-proof-system.md)
over a field of 2^64 elements given by a basis over GF(2). The table `tableOf` puts the same bits in column `c` of
every instance, and `honest` gives the columns of one call of the permutation on the zero input. In any layout, the
table built from `honest` meets `Item5`, which covers items 5 and 6 of the constraint system; the AND condition holds
because columns 0 to 23 are zero. -/

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Keccak.Wit

section Tables
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)
  (ly : Layout)

/-- The witness table over `K` whose word at physical address `y` is the element with bits `g c` in the basis `β`, where
`c = y / 2 ^ ly.lu % 64`. So every instance holds the bits `g c` in column `c`. -/
noncomputable def tableOf (g : ℕ → Fin 64 → ZMod 2) : ℕ → K :=
  fun y => β.equivFun.symm (g (y / 2 ^ ly.lu % 64))

theorem word_tableOf (g : ℕ → Fin 64 → ZMod 2) (n : ℕ) {c : ℕ} (hc : c < 64) :
    word β ly (tableOf β ly g) n c = g c := by
  funext z
  have h1 : (c + 64 * n) / 64 = n := by omega
  have h2 : (c + 64 * n) % 64 = c := by omega
  have h3 : ly.phys (c + 64 * n) / 2 ^ ly.lu % 64 = c := by
    rw [Layout.phys, h1, h2, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]
    omega
  rw [word, bit, tableOf, h3, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- Lane `l` of the state `A`. It is the lane at position x = l mod 5, y = (l div 5) mod 5. -/
def laneAt (A : State (ZMod 2)) (l : ℕ) : Fin 64 → ZMod 2 := A (Fin.ofNat 5 l) (Fin.ofNat 5 (l / 5))

theorem laneAt_lane (A : State (ZMod 2)) (x y : Fin 5) : laneAt A (lane x y) = A x y := by
  have : ∀ x y : Fin 5, Fin.ofNat 5 (lane x y) = x ∧ Fin.ofNat 5 (lane x y / 5) = y := by decide
  rw [laneAt, (this x y).1, (this x y).2]

theorem lane_lt (x y : Fin 5) : lane x y < 25 := by
  have := x.2
  have := y.2
  unfold lane
  omega

/-- The columns of one call of `p12` on the zero input. Columns 0 to 23 are zero, and column `c` from 24 to 48 is lane `c
- 24` after six rounds. Column `c` from 49 to 55 is lane `c - 49` after twelve rounds, and every later column `c` is
lane `c - 39` after twelve rounds. -/
def honest (c : ℕ) : Fin 64 → ZMod 2 :=
  if c < 24 then 0 else if c < 49 then laneAt (run 0 0 6) (c - 24)
  else if c < 56 then laneAt (run 1 (run 0 0 6) 6) (c - 49)
  else laneAt (run 1 (run 0 0 6) 6) (c - 39)

theorem sIn_zero {g : ℕ → Fin 64 → ZMod 2} (hg : ∀ c < 24, g c = 0) (b n : ℕ) :
    sIn β ly (tableOf β ly g) b n = 0 := by
  funext x y z
  have := lane_lt x y
  unfold sIn
  split_ifs
  · rw [word_tableOf β ly g n (by omega), hg _ (by omega)]; rfl
  · rw [word_tableOf β ly g n (by omega), hg _ (by omega)]; rfl
  · rw [word_tableOf β ly g n (by omega), hg _ (by omega)]; rfl
  · rfl

theorem middle_honest (n : ℕ) : middle β ly (tableOf β ly honest) n = run 0 0 6 := by
  funext x y z
  have := lane_lt x y
  rw [middle, word_tableOf β ly _ n (by omega), honest, if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left, laneAt_lane]

theorem honest_item5 : Item5 β ly (tableOf β ly honest) := by
  have h0 : ∀ c < 24, honest c = 0 := fun c hc => by rw [honest, if_pos hc]
  refine fun u _ => ⟨fun b _ => ⟨?_, fun x y => ⟨fun hl => ?_, fun _ hl => ?_⟩⟩,
    fun b _ _ y hy z => ?_⟩
  · rw [half_form two_pos, sIn_zero β ly h0, middle_honest]
  · rw [half_form one_lt_two, middle_honest, word_tableOf β ly _ _ (by omega), honest, if_neg (by omega),
      if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, laneAt_lane]
  · have := lane_lt x y
    rw [half_form one_lt_two, middle_honest, word_tableOf β ly _ _ (by omega), honest, if_neg (by omega),
      if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, laneAt_lane]
  · rw [word_tableOf β ly _ _ (by omega), word_tableOf β ly _ _ (by omega),
      word_tableOf β ly _ _ (by omega), h0 _ (by omega), h0 _ (by omega), h0 _ (by omega)]
    simp

end Tables

end Aggregate.Iop.Keccak.Wit
