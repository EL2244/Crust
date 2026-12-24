import Moulin.Model.Functions
open Common Moulin
namespace Refine.MoulinMajorityFull
open Moulin.Proof Shared.Games

def narrowQ (x : Fp) : Fq := (x.valMinAbs : Fq)

theorem t26_row_iff (g : Weights) (l : Fin 21) (a : Fp) (s : Vec 5 Fp) (rhs : Fq) :
    (narrowQ a - ∑ i, ((((g l i).val : ℤ) - 128 : ℤ) : Fq) * narrowQ (s i) = rhs) ↔
      (((a.valMinAbs - weigh g (fun i => (s i).valMinAbs) l : ℤ) : Fq) = rhs) := by
  unfold weigh narrowQ
  push_cast
  rfl

end Refine.MoulinMajorityFull
