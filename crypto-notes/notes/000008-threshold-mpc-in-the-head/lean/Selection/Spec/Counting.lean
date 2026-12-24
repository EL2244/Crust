import Selection.Spec.Cipher
/-! # Values that recur among independent samples -/
namespace Selection
open Faest
open Faest.Prog hiding pure bind

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

open Classical in
/-- The probability of an event. -/
noncomputable def pr {α : Type} (p : Prog Sig.empty α) (P : α → Prop) : Rat := p.expect fun x => if P x then 1 else 0

/-- Each of `q` samples has at most `m` labels, and each value is a label with probability at most `δ`. -/
def SharedLabels : Prop := ∀ (α L : Type) [DecidableEq L] (p : Prog Sig.empty α) (labels : α → List L)
  (m : Nat) (δ : Rat), 0 ≤ δ → (∀ x, 0 < mass p x → (labels x).length ≤ m) → (∀ a, pr p (a ∈ labels ·) ≤ δ) → ∀ q ν : Nat,
  pr (vec p q) (fun xs => ∃ a, ν < xs.toList.countP (a ∈ labels ·)) ≤ m * choose q (ν + 1) * δ ^ ν

def RepeatedBlocks : Prop := ∀ n M ν : Nat,
  pr (vec (bits n) M) (fun xs => ∃ a, ν < xs.toList.count a) ≤ choose M (ν + 1) / 2 ^ (n * ν)

def ChooseBound : Prop := ∀ n k : Nat, choose n k * factorial k ≤ n ^ k ∧ (k ≤ n → choose n k * factorial k * factorial (n - k) = factorial n)

/-- Both bounds are met. -/
def CountingTight : Prop := ∀ n : Nat,
  pr (vec (bits n) 2) (fun xs => ∃ a, 1 < xs.toList.count a) = 1 / 2 ^ n ∧
  pr (vec (bits n) 3) (fun xs => ∃ a, 2 < xs.toList.countP (a ∈ [·])) = (1 / 2 ^ n) ^ 2

end Selection
