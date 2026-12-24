import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import Refine.MoulinHelped.Statement.Sessions
import MoulinHelped.Proof.FlowStBasic
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
variable {G : Setup}

def failOnFalse (b : Bool) : PostCommit G Unit := if b then pure () else .fail

theorem signing_eq (t : MoulinHelped.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) :
    signing t i p ts m = signingHere t i p ts m >>= failOnFalse := by
  simp only [signing, signingHere, PartySteps.st_bind_assoc, st_require_bind]
  congr 1; funext mu; congr 1; funext u; congr 1; funext w; congr 1; funext pick
  by_cases h : List.filter (fun x => decide (Option.map (fun x => x.c) (pick x) ≠ none)) ts = []
  · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]; rfl
  · simp only [h, ne_eq, not_false_eq_true, if_true, if_false, PartySteps.st_bind_assoc]
    congr 1; funext v; congr 1; funext accept
    split_ifs <;> rfl
end Refine.Helped
