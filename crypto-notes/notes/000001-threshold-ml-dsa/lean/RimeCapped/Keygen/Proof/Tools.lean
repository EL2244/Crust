import RimeCapped.Statement.Keygen.Problems
/-! # F under many keys, and the general facts that the proof takes -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Function Common Common.Hop
export Rime (forging pairing Forges Pairs)
def prfs (ι : Type) [Fintype ι] (F : Prf) : Bool → Game Unit (fun c : ι × Use => c.2.Ans) Bool
  | true => .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif (ι → Key)))
      (fun c K => pure (F.use (K c.1) c.2, K)) fun b _ => pure b
  | false => Hop.box (V := fun c : ι × Use => c.2.Ans) (fun c => c.2.law) () (fun c u => (·, u) <$> call c) fun _ => True
def Prfs : Prop := ∀ (F : Prf) (ι : Type) [Fintype ι] (B : Caller fun c : ι × Use => c.2.Ans),
  |(prfs ι F true).chance B - (prfs ι F false).chance B| ≤ ∑ i : ι, prf F ((toKey F i).run B ())
structure Tools : Prop where
  (composes : Composes) (plays : Plays) (owns : Owns) (passes : Passes) (meets : Meets) (hides : Hides) (valued : Hop.Valued)
  (simulates : Simulates) (fixes : Fixes) (renyi : Renyi) (tables : Tables) (keyed : Keys) (redraws : Redraws)
  (factors : Factors) (collides : Collides) (splits : Splits) (renames : Renames) (birthdays : Birthdays) (prfs : Prfs)
  (forges : Forges) (pairs : Pairs) (solves : Solves) (steps : StepsCompose)
end RimeCapped.Keygen
