import Gen.Asm.Objects
import Proof.Bytes.Decide
/-!
lean --run tests/Linked.lean NM PROGRAM looks in an ELF file that is linked with the library for the code of each assembly file. It has to be the object of the claims on
machine code, at the places of its symbols, with addresses filled in that name the file's data. A further argument plants a fault for each file: a changed byte of code, a changed
address in a hole, a changed byte of data, or a symbol that is moved.
-/
open Isa Isa.Core Isa.Link PQ

def number (b : ByteArray) (o n : Nat) : Nat := (List.range n).foldr (fun k a => 256 * a + b[o + k]!.toNat) 0

/-- The bytes that a loader puts at an address. -/
def loaded (b : ByteArray) (a n : Nat) : List Byte :=
  let segments := (List.range (number b 56 2)).map fun i => let o := number b 32 8 + i * number b 54 2; (number b o 4, number b (o + 8) 8, number b (o + 16) 8, number b (o + 32) 8)
  match segments.find? fun (t, _, v, size) => t == 1 && v ≤ a && a + n ≤ v + size with
  | some (_, o, v, _) => (b.extract (o + a - v) (o + a - v + n)).toList.map (·.toBitVec)
  | none => []

/-- The words that stand in the holes of a piece. -/
def words : List Nat → List Byte → List (BitVec 32)
  | [], _ => []
  | g :: r, bs => let b := bs.drop g; (b.getD 3 0 ++ b.getD 2 0 ++ b.getD 1 0 ++ b.getD 0 0) :: words r (b.drop 4)

/-- By how much the address in the bytes exceeds the one that the text asks for. -/
def excess (I : Image) (base : W) : Owed → Option W
  | .eq x y => some (y - x)
  | .pair a _ t => do
    if let [.mem m] := (← decode true (I.bytes.drop (a + 4))).1.ops then return .ofNat 64 (a + 8) + m.disp - t
    let [.mem m] := (← decode true (I.bytes.drop a)).1.ops | none
    let .a (.addsub _ _ _ _ _ (.imm v)) := (← decode true (I.bytes.drop (a + 4))).1.mn | none
    some (((base + .ofNat 64 (a + 4) + m.disp) &&& ~~~0xfff) + v - base - t)

/-- For each instruction that names data: the block, and what is left to the linker. -/
def owed (p : Program) (I : Image) : List (Nat × Option (List Owed)) := Id.run do
  let mut ws := I.bytes.drop I.labels.head!
  let mut out := []
  for (x, a, b) in p.code.zip (I.labels.zip I.labels.tail) do
    if let some j := x.ops.findSome? fun | .mem { sym := some (.data j), .. } => some j | _ => none then out := (j, row I observer x a b ws) :: out
    ws := ws.drop (b - a)
  return out

def main (args : List String) : IO UInt32 := do
  let nm :: file :: fault := args | throw (IO.userError "arguments")
  let elf ← IO.FS.readBinFile file
  let mut symbols : Std.HashMap String Nat := {}
  for l in (← IO.Process.run { cmd := nm, args := #[file] }).splitOn "\n" do
    if let [a, _, n] := l.splitOn " " then symbols := symbols.insert n (a.foldl (fun x c => 16 * x + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0)
  let mut files := 0
  let mut bad := 0
  for (p, O) in Top.objects do
    unless O.a64 == (number elf 18 2 == 183) do continue
    files := files + 1
    let named := p.labels.filter fun l => l.1.startsWith "fastpq_" && (p.code[l.2]!.mn matches .s .nop | .a .nop)      -- the routines that C calls begin with a landing pad
    let base := symbols.getD named.head!.1 0 - O.labels[named.head!.2]!
    let plant (w : String) : Nat := if fault == [w] then 1 else 0
    if fault != [] && fault != ["code"] && p.data.all (·.size == 0) then files := files - 1; continue
    let bytes := (loaded elf base (O.pieces.map (·.1.length)).sum).modify 32 (· ^^^ .ofNat 8 (plant "code"))
    let holes := (O.pieces.foldl (fun (a, b) z => (a.push (words z.2 b).toArray, b.drop z.1.length)) (#[], bytes)).1
    let first := holes.findIdx? (!·.isEmpty)
    let word (j k : Nat) := (holes.getD j #[]).getD k 0 ^^^ if some j == first && k == 0 then .ofNat 32 (plant "hole" * 64) else 0
    let I := O.link (fun _ => 0, word)
    let found := (owed p I).filterMap fun (j, l) => ((l.bind (·.head?)).bind (excess I base)).map (j, ·)
    let I := O.link (fun j => (found.lookup j).getD 0, word)
    let faults := [("symbols", named.all fun l => symbols[l.1]? == some (base + O.labels[l.2]! + if l == named.getLast! then plant "symbol" else 0)),
      ("code", (O.link (fun _ => 0, fun j k => (holes.getD j #[]).getD k 0)).bytes == bytes), ("alignment", !O.a64 || base % 4 == 0),
      ("addresses", (owed p I).all (·.2.any (·.all (Bytes.holds I base)))),
      ("data", I.data.zipIdx.all fun ((d, x), j) => x.size == 0 || (found.lookup j).isSome &&
        let a := (base + d.toNat) % 2 ^ 64; let w := x.words.toArray
        a % x.align == 0 && (loaded elf a x.size).modify 0 (· ^^^ .ofNat 8 (plant "data")) == (List.range x.size).map fun k => byteOf [w.getD (k / 8) 0] (k % 8))].filter (!·.2)
    unless faults.isEmpty do bad := bad + 1; IO.println s!"DIFFERS {named.head!.1}: {faults.map (·.1)}"
  IO.println s!"{files} files, {bad} differ"
  return if bad == 0 && files > 0 then 0 else 1
