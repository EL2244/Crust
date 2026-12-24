-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.BatchSemDefs`.
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchDefs
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

def numB (B : ℕ → ℕ → Bool) (i j n : ℕ) : ℕ := ∑ l ∈ range n, 2 ^ l * (B i (j + l)).toNat
def coinB (B : ℕ → ℕ → Bool) (i : ℕ) : Coin :=
  (fun u => ⟨numB B i (46 * u) 46 % 2 ^ 46, Nat.mod_lt _ (by positivity)⟩, fun j => B i (552 + j))
def gateB (B : ℕ → ℕ → Bool) (k : ℕ) : ℕ := numB B (k / 2) (676 + 44 * (k % 2)) 44
def coinVal (B : ℕ → ℕ → Bool) (ys : List (List Fp)) (i k : ℕ) : Fp :=
  if k = 0 then ((coinB B i).gn : Fp) + (((selOf ys i).elim 0 (gateB B) : ℕ) : Fp)
  else hotOf (((selOf ys i).elim 0 (gateB B) : ℕ) : Fp) (k - 1)
def SemCoins : Prop := ∀ (K : ℕ) (b : ℕ → ℕ → Affine) (B : ℕ → ℕ → Bool) (v : Dealt), 1 ≤ K → K ≤ 32 →
  (∀ i < K, ∀ j < 764, read v (b i j) = ((B i j).toNat : Fp)) →
  (noiseAndMasks K b).Sem v fun ys P o => ys.length ≤ 7 ∧ (∀ k < 2 * K, goodOf ys k = 0 ∨ goodOf ys k = 1) ∧
    (∀ i, (o i).isSome ↔ i < K ∧ (selOf ys i).isSome) ∧ (P ↔ ∀ k < 2 * K, goodOf ys k = if gateB B k < Moulin.P then 1 else 0) ∧
    (P → ∀ i f, o i = some f → ∀ k, read v (f k) = coinVal B ys i k)

end MoulinMajority.Adaptive.Prog
