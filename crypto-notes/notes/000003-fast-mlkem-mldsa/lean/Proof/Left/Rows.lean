import Proof.Left.Flows
import Proof.Kem.Calls
import Proof.Dsa.Routines
import Proof.Sha3.Steady
import Spec.Left
/-! # The routines of each target, with their flows -/
namespace PQ.Left
open PQ.Top
open Spec.Keccak (onLanes)

def rowOf (g : Sig) (flow : Flow) : Row := ⟨g.params, g.status, flow⟩
def commonRow (c : Common) (s : Nat) : Row := let g := (@Common.meaning onLanes s c).sig; rowOf g (commonFlow c g)

def select (f : String) : List (String × Row) → List Row
  | [] => []
  | e :: l => if e.1 = f then e.2 :: select f l else select f l

/-- The routines whose contracts are given for each value of a length. -/
def sized (a64 : Bool) (wipe f : String) (a : List V) : Option (Option (List Row)) :=
  if f = wipe then some (match a with | [_, .k n] => some [commonRow (.wipe a64 n) 0] | _ => fail 30)
  else if f = "memcmp" then some (match a with | [_, _, .k n] => some [commonRow (.memcmp n) 0] | _ => fail 31)
  else if f = "spoil" then some (match a with | _ :: _ :: .k n :: _ => some [commonRow (.spoil n) 0] | _ => fail 32)
  else none

def rowsOf (a64 : Bool) (wipe : String) (l : List (String × Row)) (f : String) (a : List V) : Option (List Row) :=
  (sized a64 wipe f a).getD (some (select f l))

def kemRow (T : Kem.Target) (s : Nat) (c : Kem.Call) : Row :=
  match c with
  | .common c => commonRow c s
  | .riding Js .. => rowOf (@Kem.Call.meaning onLanes T s c).sig (tailFlow (Kem.jobs T s Js).sig [200])
  | _ => rowOf (@Kem.Call.meaning onLanes T s c).sig noFlow

def kemRows (B : Kem.Build) : List (String × Row) := B.calls.map fun e => (e.1, kemRow B.L.T e.2.2 e.2.1)

def ownRow (T : Dsa.Target) (s : Nat) (c : Dsa.Own) : Row :=
  rowOf (@Dsa.Own.meaning onLanes T s c).sig (match c with
    | .maskWith log => tailFlow (Dsa.maskNtt T s (2 ^ log)).sig [200, 168]
    | .commitWith n => tailFlow (Dsa.commitRow T s (Dsa.setOf n)).sig [200, 168]
    | _ => noFlow)

def dsaRows (B : Dsa.Build) : List (String × Row) :=
  ("verify_c", rowOf (Dsa.readyingC B.T).sig noFlow) ::
    (B.own.map (fun e => (e.1, ownRow B.T B.stack e.2)) ++ B.commons.map fun e => (e.1, commonRow e.2.1 e.2.2))

def sha3Rows (N : Sha3.Pair) (f : String) (_ : List V) : Option (List Row) :=
  let one (f : String) (r : Nat) := (List.range' 1 12).map fun n => (f, rowOf (Keccak.oneSig N.a64 N.stack r n) noFlow)
  some (select f (one N.a 17 ++ one N.b 21))

end PQ.Left
