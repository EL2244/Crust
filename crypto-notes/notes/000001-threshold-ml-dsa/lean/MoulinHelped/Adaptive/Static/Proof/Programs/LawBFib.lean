-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.LawBFib`.
import Moulin.Proof.Signer.Whole.Gadget
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchLaw
import MoulinHelped.Adaptive.Static.Proof.Programs.LawBMove
open Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

variable {K : ℕ} {live : ℕ → ℕ} {ys : List (List Fp)}
def FibB (K : ℕ) (live : ℕ → ℕ) (ys : List (List Fp)) (y : Vals) (Fr : Bool → ℕ → Prop) (base : Dealt) (x : Fresh)
    (b : SpaceB) : Prop :=
  SqB K y (mergeWith Fr base x) ∧ CondB K live ys (progSignAt y (mergeWith Fr base x)) (mergeWith Fr base x) ∧
    (∀ k < 2816, mergeWith Fr base x true (5632 * K + k) = nth b.1 k) ∧ PartsB K ys (progSignAt y (mergeWith Fr base x)) b

theorem wantB_isSome (b b' : SpaceB) (n : ℕ) : (wantB K ys b n).isSome = (wantB K ys b' n).isSome := by
  unfold wantB
  by_cases h1 : n < 61952 * K
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : 236544 ≤ n % 247808
    · rw [if_pos h2, if_pos h2]; simp only [Option.isSome_some]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : n % 247808 / 11264 < 14
      · rw [if_pos h3, if_pos h3]; simp only [Option.isSome_some]
      · rw [if_neg h3, if_neg h3]; simp only [Option.isSome_some]
  · rw [if_neg h1, if_neg h1]
    by_cases h4 : n < 62716 * K
    · rw [if_pos h4, if_pos h4]
      by_cases h5 : (n - 61952 * K) % 764 < 552
      · rw [if_pos h5, if_pos h5]; simp only [Option.isSome_some]
      · rw [if_neg h5, if_neg h5]
        by_cases h6 : (n - 61952 * K) % 764 < 676
        · rw [if_pos h6, if_pos h6]; simp only [Option.isSome_some]
        · rw [if_neg h6, if_neg h6]
          by_cases h7 : selOf ys ((n - 61952 * K) / 764) = some (2 * ((n - 61952 * K) / 764) + ((n - 61952 * K) % 764 - 676) / 44)
          · rw [if_pos h7, if_pos h7]; simp only [Option.isSome_some]
          · rw [if_neg h7, if_neg h7]
    · rw [if_neg h4, if_neg h4]
theorem wantB_lt {b : SpaceB} {n : ℕ} {w : Bool} (h : wantB K ys b n = some w) : n < 62716 * K := by
  by_contra hn
  unfold wantB at h
  rw [if_neg (by omega), if_neg (by omega)] at h
  cases h
theorem isOne_neg {s : Fp} (hs : s = 1 ∨ s = -1) : isOne (-s) = !isOne s := by
  have h2 : (1 : Fp) ≠ -1 := by
    intro e; have : (2 : Fp) = 0 := by linear_combination e
    exact absurd this (by decide)
  rcases hs with rfl | rfl
  · simp [isOne, h2.symm]
  · rw [neg_neg]; simp only [isOne, decide_true]; rw [decide_eq_false (fun e : (-1 : Fp) = 1 => h2 e.symm)]; rfl
theorem progSignAt_eval (y : Vals) (v : Dealt) (n : ℕ) : progSignAt y v n = (sqrtLow (y n).1)⁻¹ * v false n := rfl
theorem progSignAt_unit {y : Vals} {v : Dealt} {n : ℕ} (hy : (y n).1 ≠ 0) (hs : v false n * v false n = (y n).1) :
    progSignAt y v n = 1 ∨ progSignAt y v n = -1 := by
  have hr := (Up.root_spec (v false n)).2
  rw [hs] at hr
  have hr0 : sqrtLow (y n).1 ≠ 0 := fun e => hy (by rw [← hr, e, mul_zero])
  rw [progSignAt_eval]
  apply mul_self_eq_one_iff.1
  field_simp
  rw [sq, sq, hs, hr]
theorem wantB_gate_none {τ k : ℕ} {b : SpaceB} (hτ : τ < K) (hk : k / 2 = τ) (hs : selOf ys τ ≠ some k) {l : ℕ}
    (hl : l < 44) : wantB K ys b (61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2) + l)) = none := by
  have e1 : (61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2) + l) - 61952 * K) / 764 = τ := by omega
  have e2 : (61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2) + l) - 61952 * K) % 764 = 676 + 44 * (k % 2) + l := by omega
  have e3 : 2 * τ + (676 + 44 * (k % 2) + l - 676) / 44 = k := by omega
  unfold wantB
  rw [if_neg (by omega), if_pos (by omega)]
  simp only [e1, e2, e3]
  rw [if_neg (by omega), if_neg (by omega), if_neg hs]
variable {y : Vals} {Fr : Bool → ℕ → Prop} {base : Dealt}
theorem merge_move_false (hK : K ≤ 32) (hF : ∀ n < 62716 * K, Fr false n) (b b' : SpaceB) (x : Fresh) (n : ℕ) :
    mergeWith Fr base (moveB K live ys b b' x) false n =
      if FlipB K ys b b' n then -mergeWith Fr base x false n else mergeWith Fr base x false n := by
  by_cases hf : FlipB K ys b b' n
  · have hn : n < 62716 * K := by obtain ⟨w, w', h1, -, -⟩ := hf; exact wantB_lt h1
    have hn2 : n < 2 ^ 22 := by omega
    simp only [mergeWith, if_pos (hF n hn), nth, dif_pos hn2, moveB, if_true, if_pos hf]
  · rw [if_neg hf]
    unfold mergeWith
    split_ifs with hF'
    · simp only [nth]; split_ifs with hn2
      · simp only [moveB, if_true, if_neg hf]
      · rfl
    · rfl
theorem merge_move_true {k : ℕ} (hF : Fr true k) (hk : k < 2 ^ 22) (b b' : SpaceB) (x : Fresh) :
    mergeWith Fr base (moveB K live ys b b' x) true k = mergeWith Fr base x true k + shiftB K live b b' k := by
  simp only [mergeWith, if_pos hF, nth, dif_pos hk, moveB, Bool.true_eq_false, if_false]
theorem progSignAt_move (hK : K ≤ 32) (hF : ∀ n < 62716 * K, Fr false n) (b b' : SpaceB) (x : Fresh) (n : ℕ) :
    progSignAt y (mergeWith Fr base (moveB K live ys b b' x)) n =
      if FlipB K ys b b' n then -progSignAt y (mergeWith Fr base x) n else progSignAt y (mergeWith Fr base x) n := by
  rw [progSignAt_eval, progSignAt_eval, merge_move_false hK hF]
  split_ifs <;> ring
end MoulinHelped.Adaptive.Prog
