import Rime.Mldsa87.Proof.Problems
import Rime.Proof.Tools.BoxSpec
/-! # Rime at ML-DSA-87: F under many keys

A hybrid argument over the keys that the proof hides. It costs one term prf for each key. -/
open Common.Hop
noncomputable section
namespace Rime.Mldsa87
open Classical Function Shared.Games Common
variable (ι : Type) [Fintype ι]
/-- The game in which a caller reads F under one uniform key for each index (true), or one random function for each index
(false), and returns its own verdict. -/
def prfs (F : Prf) : Bool → Game Unit (fun c : ι × Use => c.2.Ans) Bool
  | true => .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif (ι → Key)))
      (fun c K => pure (F.use (K c.1) c.2, K)) fun b _ => pure b
  | false => Hop.box (V := fun c : ι × Use => c.2.Ans) (fun c => c.2.law) () (fun c u => (·, u) <$> call c) fun _ => True
variable {ι}
/-- The distinguisher for the key with index i. Keys before i give random functions, key i is the challenge, and later
keys are real and drawn in the first step. -/
def toKey (F : Prf) (i : ι) : Layer Unit (fun c : ι × Use => c.2.Ans) Bool Unit Use.Ans Bool where
  σ := ι → Key
  Z := ι × Use
  V c := c.2.Ans
  ν c := c.2.law
  first _ := ((), ·) <$> sample (unif (ι → Key))
  host c K := if c.1 = i then .ask (.inl c.2) fun y => .ret (y, K)
    else if rank ι c.1 < rank ι i then .ask (.inr c) fun y => .ret (y, K) else .ret (F.use (K c.1) c.2, K)
  last b _ := pure b
/-- The two games differ by at most the sum over the keys of the advantages of these distinguishers. -/
def Prfs : Prop := ∀ (F : Prf) (ι : Type) [Fintype ι] (B : Caller fun c : ι × Use => c.2.Ans),
  |(prfs ι F true).chance B - (prfs ι F false).chance B| ≤ ∑ i : ι, prf F ((toKey F i).run B ())
end Rime.Mldsa87
