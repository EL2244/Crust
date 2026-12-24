import Sponge.PermDef
/-! The leakage of callees, with the hash functions as code. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable (D : Data) (S : Source) (k : Nat)
/-- The leakage of a hash function as code over the permutation, after the event of the call. -/
def hookLeakIn (G : Dom → List Nat → List (List Nat)) (d : Dom) (base pc fp sp ra : Nat) : Processor.K Unit := do
  let vs ← K.get
  let _ ← K.get
  puts (G d ((base + pc) :: ra :: fp :: sp :: vs))
/-- As outs. -/
def Data.outsIn (P : Place) (f : Nat) (ex : Tr) (fp sp ra : Nat) : Processor.K Unit :=
  match D.hook f with
  | some h => hookLeakIn (D.spongeOn S k) h.2.1 P.code h.1 fp sp ra
  | none => D.outs P f ex fp sp ra
end Small
