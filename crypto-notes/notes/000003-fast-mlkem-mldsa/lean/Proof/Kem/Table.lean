import Proof.Kem.Jobs
import Proof.Top.Words
import Proof.Sample.Shapes
import Proof.Math.DsaPack
/-! # The calls that the top level of ML-KEM makes -/
namespace PQ.Kem
open Spec.Keccak (little)
open Math.Dsa (digits)
variable [Perm]

def entries (b : Bytes) : List Nat := digits 16 (little b) 256

/-- The accepted candidates follow the entries that were there, up to 256; their number is returned. -/
def sample (a64 : Bool) (blocks : Nat) : Meaning where
  sig := { a64, status := true, params := [.buffer 576 64 [(0, 512)] [(0, 512)] [(512, 576)] false,
    .buffer (168 * blocks + 32) 1 [(0, 168 * blocks), (168 * blocks, 168 * blocks + 32)] [] [] false, .const blocks, .word true] }
  pre i := little i[3]! < 256
  post i o := let l := ((entries i[0]!).take (little i[3]!) ++ (Sample.kemSample false).accepted i[1]!).take 256
    little o[1]! = l.length ∧ (entries o[0]!).take l.length = l
  shows i := [i[1]!]

inductive Call where
  | common (c : Top.Common)
  | jobs (Js : List Job)
  | riding (Js : List Job) (r r' : Nat)
  | select (n : Nat)
  | sample (blocks : Nat)

def Call.meaning (T : Target) (stack : Nat) : Call → Meaning
  | .common c => c.meaning stack
  | .jobs Js => Kem.jobs T stack Js
  | .riding Js r r' => Top.Meaning.riding (Kem.jobs T stack Js) r r'
  | .select n => Kem.select T n stack
  | .sample b => Kem.sample T.a64 b

theorem Call.sig_eq (T s) (c : Call) : (c.meaning T s).sig = (@meaning Spec.Keccak.onLanes T s c).sig := by
  cases c <;> first | exact Top.Common.sig_eq .. | (conv => congr <;> whnf)

end PQ.Kem
