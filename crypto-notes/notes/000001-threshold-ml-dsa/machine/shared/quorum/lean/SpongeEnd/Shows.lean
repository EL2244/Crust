import Sponge.FullSha
import SpongeEnd.Wide
import MoulinBinary.BinKit
/-! The leakage of the machine over the permutation, from that of the entry in which ML-KEM asks oracles. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir KCode.Ora

/-- As held; g is the leakage of kem_sha. -/
def Data.held5 (D : Data) (keeps : List (Nat × EntryInfo)) (vec : Proc → Option (Fn × (Dyn → Processor.K Unit))) (S : Source) (k : Nat)
    (g : Nat → Nat → Nat → Nat → Processor.K Unit) (p : Proc) (P : Place) (lens : List Nat) : Tr :=
  match lowFn (D.cfg5 vec) true (asking p), frameOf (D.cfg5 vec) true p.head (asking p).body, D.tbl (key p.head.name), D.keep keeps p.head with
  | some (_, flow), some (y, _), some i, some (γ, a, ops) =>
    (flow (Dyn.enter ⟨P.code, P.io, 0, [], lens, fun _ => true⟩ P.work y P.arr) 0 fun _ => .done).comp
      (keepLeak D.T P (onStack D.T p.head) γ.w γ.w' D.stack a ops
        (leaks D.T P.code (D.frags5 vec S) (D.outs5 S k g P) (i.deep + 1) (key p.head.name) .done))
  | _, _, _, _ => .done
/-- As wide, with room for kem_ask. -/
def Data.wide5 (D : Data) : Proc → Option (Fn × (Dyn → Processor.K Unit)) :=
  (Wide.over (D.cfg5 fun _ => none) ((D.cfg fun _ => none).lanes lanedM).vec).vec
def Data.shows5 (D : Data) (keeps : List (Nat × EntryInfo)) (S : Source) (k : Nat) : Proc → Place → List Nat → Tr :=
  D.held5 keeps D.wide5 S k (D.shaLeak S k)
end Small
