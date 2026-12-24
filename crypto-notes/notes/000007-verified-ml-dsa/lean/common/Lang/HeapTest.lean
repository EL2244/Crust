import Lang.Heap
import Lang.Notation
/-! The theorem on references is not empty: it covers a program that writes through slices, and it fails once an array is aliased. -/
namespace MlDsa.Lang.HeapTest
open MlDsa.Lang MlDsa.Lang.Notation

proc swap (d : mut u8[2]) (s : u8[2]) { d[0] := s[1]; d[1] := s[0]; }
proc inner2 (d : mut u8[4]) (s : u8[2]) {
  local t : u8[2];
  swap(t, s);
  swap(d[2 :+ _], t);
  swap(d[0 :+ _], s);
}
proc good (inp msg : pub u8[]) (priv : sec u8[]) (coins : sec u8[128]) {
  local o : pub u8[6];
  inner2(o[1 :+ _], inp[0 :+ _]);
  reply(o);
}
/-- As good, with swap(o[1 :+ 2], o[1 :+ 2]) before the reply. -/
def aliased : Proc := { good with
  body := .seq (.call inner2.head inner2.body inner2.res none [] [⟨4, .lit 1, .lit 4⟩, ⟨0, .lit 0, .lit 2⟩])
    (.seq (.call swap.head swap.body swap.res none [] [⟨4, .lit 1, .lit 2⟩, ⟨4, .lit 1, .lit 2⟩]) (.reply ⟨4, .lit 0, .len 4⟩ ⟨4, .lit 0, .lit 0⟩)) }
def code : Ev → List Nat
  | .leak x => 0 :: x | .hash _ l n => 1 :: n :: l | .reveal x => 2 :: x | .reply a b => 3 :: a ++ b
  | .fault => [4]
def ins : List Bytes := [[7, 8], [], [], List.replicate 128 0]
def both (p : Proc) : List (List Nat) × List (List Nat) :=
  ((heapTrace (fun _ _ => 0) p ins).map code, (trace (fun _ _ => 0) p ins).map code)

#guard (Program.check [good]).isOk && (both good).1 == (both good).2 && (both good).1.getLast? == some [3, 0, 8, 7, 7, 8, 0]
#guard !(Program.check [aliased]).isOk && (both aliased).1.getLast? == some [3, 0, 7, 7, 7, 8, 0] && (both aliased).2.getLast? == some [3, 0, 7, 8, 7, 8, 0]

end MlDsa.Lang.HeapTest
