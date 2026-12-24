import Aeneas
/-! Reads arguments from, and writes results to, lists of numbers, through the representation of the values only.
run.py joins the top, one of the parts `real` (for the Aeneas library) and `fast` (for tools/cosim/fast/Aeneas.lean), and the part `both`. -/
open Aeneas Aeneas.Std
namespace Harness
class Arg (α : Type) where rd : List Nat → α × List Nat
class Out (α : Type) where wr : α → List Nat
class Run (φ : Type) where run : φ → List Nat → Option (List Nat)
open Arg Out Run
def takeN [Arg α] : Nat → List Nat → List α × List Nat
  | 0, l => ([], l)
  | n + 1, l => let (a, l) := rd l; let (r, l) := takeN n l; (a :: r, l)
def putList [Out α] (l : List α) := l.length :: l.flatMap wr
-- real
instance : Arg (UScalar t) := ⟨fun l => (⟨.ofNat _ l.head!⟩, l.tail)⟩
instance : Arg (IScalar t) := ⟨fun l => (⟨.ofNat _ l.head!⟩, l.tail)⟩
instance : Out (UScalar t) := ⟨fun x => [x.bv.toNat]⟩
instance : Out (IScalar t) := ⟨fun x => [x.bv.toNat]⟩
instance [Arg α] : Arg (Slice α) := ⟨fun l => let (r, l) := takeN l.head! l.tail
  (if h : _ then .from r h else .from [] (Nat.zero_le _), l)⟩
instance [Arg α] : Arg (alloc.vec.Vec α) := ⟨fun l => let (s, l) := rd l; (⟨s⟩, l)⟩
instance [Arg α] : Arg (Std.Array α n) := ⟨fun l => let (r, l) := takeN n.val l
  (if h : _ then .from r h else .repeat n (rd []).1, l)⟩
instance [Out α] : Out (Slice α) := ⟨(putList ·.val)⟩
instance [Out α] : Out (alloc.vec.Vec α) := ⟨(putList ·.val)⟩
instance [Out α] : Out (Std.Array α n) := ⟨(putList ·.val)⟩
instance [Out α] : Run (Result α) := ⟨fun r _ => match r.match with | .ok a => some (wr a) | _ => none⟩
-- fast
instance : Arg (UScalar t) := ⟨fun l => (⟨.ofNat (l.head! % 2 ^ t.bits.toNat)⟩, l.tail)⟩
instance : Arg (IScalar t) := ⟨fun l => (⟨.ofInt ((l.head! : Int).bmod (2 ^ t.bits.toNat))⟩, l.tail)⟩
instance : Arg U128 := ⟨fun l => (⟨l.head!⟩, l.tail)⟩
instance : Arg I128 := ⟨fun l => (⟨(l.head! : Int).bmod (2 ^ 128)⟩, l.tail)⟩
instance : Out (UScalar t) := ⟨fun x => [x.v.toNat]⟩
-- A value out of the range of its type is written so that it differs.
instance : Out (IScalar t) := ⟨fun x => let m : Nat := 2 ^ t.bits.toNat
  [(x.v.toInt % m).toNat + if x.v.toInt.bmod m == x.v.toInt then 0 else m]⟩
instance : Out U128 := ⟨fun x => [x.v]⟩
instance : Out I128 := ⟨fun x => [(x.v % 2 ^ 128).toNat + if x.v.bmod (2 ^ 128) == x.v then 0 else 2 ^ 128]⟩
instance [Arg α] : Arg (Slice α) := ⟨fun l => let (r, l) := takeN l.head! l.tail; (⟨r.toArray⟩, l)⟩
instance [Arg α] : Arg (alloc.vec.Vec α) := ⟨fun l => let (r, l) := takeN l.head! l.tail; (⟨r.toArray⟩, l)⟩
instance [Arg α] : Arg (Std.Array α n) := ⟨fun l => let (r, l) := takeN n.v.toNat l; (⟨r.toArray⟩, l)⟩
instance [Out α] : Out (Slice α) := ⟨(putList ·.a.toList)⟩
instance [Out α] : Out (alloc.vec.Vec α) := ⟨(putList ·.a.toList)⟩
instance [Out α] : Out (Std.Array α n) := ⟨(putList ·.a.toList)⟩
instance [Out α] : Run (Result α) := ⟨fun r _ => match r with | .ok a => some (wr a) | _ => none⟩
-- both
instance : Arg Bool := ⟨fun l => (l.head! == 1, l.tail)⟩
instance [Arg α] : Arg (Option α) := ⟨fun l => if l.head! == 1 then let (a, l) := rd l.tail; (some a, l) else (none, l.tail)⟩
instance [Arg α] [Arg ε] : Arg (core.result.Result α ε) :=
  ⟨fun l => if l.head! == 1 then let (a, l) := rd l.tail; (.Ok a, l) else let (a, l) := rd l.tail; (.Err a, l)⟩
instance : Arg Unit := ⟨fun l => ((), l)⟩
instance [Arg α] [Arg β] : Arg (α × β) := ⟨fun l => let (a, l) := rd l; let (b, l) := rd l; ((a, b), l)⟩
instance : Out Bool := ⟨fun b => [b.toNat]⟩
instance : Out Unit := ⟨fun _ => []⟩
instance [Out α] : Out (Option α) := ⟨fun | some a => 1 :: wr a | none => [0]⟩
instance [Out α] [Out ε] : Out (core.result.Result α ε) := ⟨fun | .Ok a => 1 :: wr a | .Err e => 0 :: wr e⟩
instance [Out α] [Out β] : Out (α × β) := ⟨fun (a, b) => wr a ++ wr b⟩
instance [Arg α] [Run β] : Run (α → β) := ⟨fun f l => let (a, l) := rd l; run (f a) l⟩

partial def main (probes : List (Nat × (List Nat → Option (List Nat)))) : IO Unit := do
  let (i, o) := (← IO.getStdin, ← IO.getStdout)
  repeat
    let l := (← i.getLine).trimAscii.toString
    if l.isEmpty then break
    let k :: v := (l.splitOn " ").map (·.toNat?.getD 0) | break
    let some f := probes.lookup k | throw (.userError "no such probe")
    let mut s := ""
    for a in [0:if l.contains '*' then 256 else 1] do
      match f (if l.contains '*' then a :: v.tail else v) with
      | some r => for x in r do s := s ++ toString x ++ " "
      | none => s := s ++ "panic "
      s := s.push ';'
    o.putStrLn s
end Harness
