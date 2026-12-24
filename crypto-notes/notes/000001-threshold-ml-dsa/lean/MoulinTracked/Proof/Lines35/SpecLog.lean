import MoulinTracked.Proof.Lines35.SpecNorm

open MeasureTheory
open scoped ENNReal

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs

def NormLe (G : Fn) (p e : ℕ) : Prop := moment p G ≤ ((2 : ℝ) ^ (-(e : ℝ) / 1000)) ^ p

end MoulinTracked.Proof.Lines35
