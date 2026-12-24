-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.LawBMove`.
import MoulinMajority.Adaptive.Static.Proof.Programs.LawBAgree
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

variable (K : ℕ) (live : ℕ → ℕ) (ys : List (List Fp))
def FlipB (b b' : SpaceB) (n : ℕ) : Prop := ∃ w w', wantB K ys b n = some w ∧ wantB K ys b' n = some w' ∧ w ≠ w'
def nonceB (b : SpaceB) (τ g : ℕ) : Fp := (Block.nonce (blockB b (τ / 4)) (.ofNat 11264 (2816 * (τ % 4) + g)) : Fp)
def shiftB (b b' : SpaceB) (i : ℕ) : Fp :=
  (if 5632 * K ≤ i then nth b'.1 (i - 5632 * K) - nth b.1 (i - 5632 * K) else 0) +
    if h : ∃ τ < K, live τ = i / 2816 then nonceB b' h.choose (i % 2816) - nonceB b h.choose (i % 2816) else 0
def moveB (b b' : SpaceB) (x : Fresh) : Fresh := fun c i =>
  if c = false then (if FlipB K ys b b' i then -x c i else x c i) else x c i + shiftB K live b b' i

theorem flipB_symm {b b' : SpaceB} {n : ℕ} : FlipB K ys b b' n ↔ FlipB K ys b' b n :=
  ⟨fun ⟨w, w', h1, h2, h3⟩ => ⟨w', w, h2, h1, h3.symm⟩, fun ⟨w, w', h1, h2, h3⟩ => ⟨w', w, h2, h1, h3.symm⟩⟩
theorem shiftB_symm (b b' : SpaceB) (i : ℕ) : shiftB K live b' b i = -shiftB K live b b' i := by
  unfold shiftB; split_ifs <;> ring
theorem moveB_moveB (b b' : SpaceB) (x : Fresh) : moveB K live ys b' b (moveB K live ys b b' x) = x := by
  funext c i
  unfold moveB
  cases c
  · simp only [if_true]
    by_cases hf : FlipB K ys b b' i
    · rw [if_pos ((flipB_symm K ys).1 hf), if_pos hf, neg_neg]
    · rw [if_neg (fun h => hf ((flipB_symm K ys).2 h)), if_neg hf]
  · simp only [Bool.true_eq_false, if_false]; rw [shiftB_symm]; ring
end MoulinMajority.Adaptive.Prog
