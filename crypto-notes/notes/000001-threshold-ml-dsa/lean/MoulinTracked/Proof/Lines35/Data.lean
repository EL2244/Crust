import MoulinTracked.Proof.Lines35.Spec

open Finset

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs

def dy (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) / 2 ^ p.2

def T2 : Finset ℕ := (range 25).image fun i => 2 * i + 4

def tay4 (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96)

end MoulinTracked.Proof.Lines35
