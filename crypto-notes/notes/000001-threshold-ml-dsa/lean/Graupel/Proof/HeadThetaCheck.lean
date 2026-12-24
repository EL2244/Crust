import Graupel.Proof.HeadThetaPoly
namespace Graupel.Proof.Head.Theta
open Finset

def node (r : ℕ) : ℚ := (r - 5) / 128
def stretch (s : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: a => c :: smul s (stretch s a)
def cut (r : ℕ) : List ℚ := stretch (node r) [1, -1 / 2, 3 / 8, -5 / 16, 35 / 128, -63 / 256, 231 / 1024, -429 / 2048,
  6435 / 32768, -12155 / 65536, 46189 / 262144]
def gap (r : ℕ) : ℚ := size 1 (sub (mul (mul (cut r) (cut r)) [1, node r]) [1])
def mixed (cs : List ℤ) : List ℚ := sum (fun r => smul (co cs r) (cut r)) 11
def MixData (cs : List ℤ) (C : ℚ) : Prop := (∀ r < 11, size 1 (sub (cut r) [1]) ≤ 3 / 100) ∧
  ∑ r ∈ range 11, |co cs r| ≤ C ∧ ∑ r ∈ range 11, |co cs r| * gap r ≤ 3 / 10 ^ 19 ∧
  size 1 (mixed cs) ≤ 100001 / 100000
def CoinData (one two target : List ℤ) : Prop := MixData one (10301 / 10000) ∧ MixData two (15103 / 10000) ∧
  size 1 (sub (mul (mixed one) (mixed two)) (data target)) ≤ 1 / 10 ^ 25
instance (cs : List ℤ) (C : ℚ) : Decidable (MixData cs C) := by unfold MixData; infer_instance
instance (one two target : List ℤ) : Decidable (CoinData one two target) := by unfold CoinData; infer_instance

theorem coinData : CoinData mixOne mixTwo beta := by decide +kernel
end Graupel.Proof.Head.Theta
