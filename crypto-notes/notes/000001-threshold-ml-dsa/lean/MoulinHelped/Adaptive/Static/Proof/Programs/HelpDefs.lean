-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.HelpDefs`.
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeVal0
import MoulinHelped.Adaptive.Static.Proof.Programs.Plan
open Common Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

abbrev SpaceM := Signs × Proof.Quotient × Omega × (Fin 21 → Fp)
def needM (r : Row) (o : ℕ → Fp) (s : Pair) (i : ℕ) : ℕ := (o i - testX r s i).val
def wantM (r : Row) (g o : ℕ → Fp) (b : SpaceM) (n : ℕ) : Option Bool :=
  if h' : n < 30720 then some ((b.2.1 ⟨n / 20, by omega⟩).val.testBit (n % 20))
  else if n < 30984 ∧ 2 ≤ (foundOf g).length ∧ (foundOf g).getD 0 0 = (n - 30720) / 44 then
    some ((needM r o (keyOf b.1) 0).testBit ((n - 30720) % 44))
  else if n < 30984 ∧ 2 ≤ (foundOf g).length ∧ (foundOf g).getD 1 0 = (n - 30720) / 44 then
    some ((needM r o (keyOf b.1) 1).testBit ((n - 30720) % 44))
  else none
def want9 (b : SpaceM) (i : ℕ) : ℕ := if i < 1280 then (nth b.1.1 i).val else (nth b.1.2 (i - 1280)).val
def want3 (b : SpaceM) (j : ℕ) : Fin 3 := .ofNat 3 (if j % 2 = 0 then want9 b (j / 2) / 3 else want9 b (j / 2) % 3)
def bitM (y : Vals) (v : Dealt) (n : ℕ) : Bool := decide (read v (signsOf y n) = 1)
def FibM (r : Row) (y : Vals) (g o : ℕ → Fp) (Fr : Bool → ℕ → Prop) (base : Dealt) (x : Fresh) (b : SpaceM) : Prop :=
  Rooted y (mergeWith Fr base x) ∧ CondMake r y (mergeWith Fr base x) g o ∧
    (∀ n w, wantM r g o b n = some w → bitM y (mergeWith Fr base x) n = w) ∧
    (∀ k (h : k < 21), mergeWith Fr base x true k = b.2.2.2 ⟨k, h⟩) ∧
    (∀ k (h : k < 12), mergeWith Fr base x true (21 + k) = b.2.2.1 ⟨k, h⟩) ∧
    ∀ j < 5632, digit3 (mergeWith Fr base x true (33 + j)) = want3 b j
def FlipM (r : Row) (g o : ℕ → Fp) (b b' : SpaceM) (n : ℕ) : Prop :=
  ∃ w w', wantM r g o b n = some w ∧ wantM r g o b' n = some w' ∧ w ≠ w'
def shiftM (b b' : SpaceM) (k : ℕ) : Fp :=
  if h : k < 21 then b'.2.2.2 ⟨k, h⟩ - b.2.2.2 ⟨k, h⟩
  else if h' : k < 33 then b'.2.2.1 ⟨k - 21, by omega⟩ - b.2.2.1 ⟨k - 21, by omega⟩ else 0
def moveM (r : Row) (g o : ℕ → Fp) (b b' : SpaceM) (x : Fresh) : Fresh := fun c i =>
  if c = false then (if FlipM r g o b b' i then -x c i else x c i)
  else if 33 ≤ i.val ∧ i.val < 5665 then omega ^ (want3 b' (i - 33) - want3 b (i - 33)).val * x c i else x c i + shiftM b b' i

theorem flipM_symm {r : Row} {g o : ℕ → Fp} {b b' : SpaceM} {n : ℕ} : FlipM r g o b b' n ↔ FlipM r g o b' b n :=
  ⟨fun ⟨w, w', h1, h2, h3⟩ => ⟨w', w, h2, h1, h3.symm⟩, fun ⟨w, w', h1, h2, h3⟩ => ⟨w', w, h2, h1, h3.symm⟩⟩
theorem shiftM_symm (b b' : SpaceM) (k : ℕ) : shiftM b' b k = -shiftM b b' k := by
  unfold shiftM; split_ifs <;> ring
theorem moveM_moveM (r : Row) (g o : ℕ → Fp) (b b' : SpaceM) (x : Fresh) : moveM r g o b' b (moveM r g o b b' x) = x := by
  funext c i
  unfold moveM
  cases c
  · simp only [if_true]
    by_cases hf : FlipM r g o b b' i
    · rw [if_pos (flipM_symm.1 hf), if_pos hf, neg_neg]
    · rw [if_neg (fun h => hf (flipM_symm.2 h)), if_neg hf]
  · simp only [Bool.true_eq_false, if_false]
    split_ifs
    · rw [← mul_assoc, omega_back, one_mul]
    · rw [shiftM_symm]; ring
theorem wantM_isSome (r : Row) (g o : ℕ → Fp) (b b' : SpaceM) (n : ℕ) :
    (wantM r g o b n).isSome = (wantM r g o b' n).isSome := by
  unfold wantM
  by_cases h2 : n < 30720
  · rw [dif_pos h2, dif_pos h2]; simp only [Option.isSome_some]
  · rw [dif_neg h2, dif_neg h2]
    by_cases h3 : n < 30984 ∧ 2 ≤ (foundOf g).length ∧ (foundOf g).getD 0 0 = (n - 30720) / 44
    · rw [if_pos h3, if_pos h3]; simp only [Option.isSome_some]
    · rw [if_neg h3, if_neg h3]
      by_cases h4 : n < 30984 ∧ 2 ≤ (foundOf g).length ∧ (foundOf g).getD 1 0 = (n - 30720) / 44
      · rw [if_pos h4, if_pos h4]; simp only [Option.isSome_some]
      · rw [if_neg h4, if_neg h4]
theorem wantM_lt {r : Row} {g o : ℕ → Fp} {b : SpaceM} {n : ℕ} {w : Bool} (h : wantM r g o b n = some w) : n < 30984 := by
  by_contra hn
  unfold wantM at h
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
  cases h
end MoulinHelped.Adaptive.Prog
