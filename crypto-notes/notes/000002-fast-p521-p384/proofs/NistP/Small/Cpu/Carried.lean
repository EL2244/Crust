import NistP.Small.Cpu.Needed
/-! # Addresses of code in registers -/
namespace NistP.Small.Cpu
open Isa Isa.Core Isa.X86

def toCode : Operand → Bool | .mem m => (m.sym matches some (.code _)) | _ => false
def prefetches (x : Instr) : Bool := x.mn matches .v .prefetcht0 | .v .prefetcht1
/-- x puts an address of code into register r. -/
def born (r : ℕ) (x : Instr) : Bool := x.mn == .s .lea && x.ops.any toCode && x.ops.head? == some (.r r 64)
/-- Only jumps and calls, prefetches, and lea into rax, r8 or r10 name places of code. -/
def placed (x : Instr) : Bool := (!x.ops.any toCode || prefetches x || [0, 8, 10].any (born · x)) &&
  (!x.ops.any (· matches .label (.code _)) || (x.mn matches .s .jmp | .s .call | .s (.jcc _) | .s .repStosq))

def names (r : ℕ) : Operand → Bool | .r n _ => n == r || n == r + 16 | .mem m => m.base == some r || m.index.any (·.1 == r) | _ => false
/-- x writes all of r without reading it. -/
def replaces (r : ℕ) (x : Instr) : Bool := match x.ops with
  | .r n b :: l => n == r && 32 ≤ b && ((x.mn matches .s .mov | .s .movzx | .s .lea | .s .rorx | .v .vmovq) && !l.any (names r) || x.mn == .s .xor && l == [.r n b])
  | _ => false
/-- x takes nothing from r but a prefetch or flags, and may move it by a constant. -/
def spares (r : ℕ) (x : Instr) : Bool := prefetches x || x.mn == .s .test || (x.mn matches .s .add | .s .sub) && (x.ops matches [.r _ 64, .imm _]) ||
  !x.ops.any (names r) && !(r == 0 && (x.mn matches .s .mul | .s .imul | .s .cqo | .s .cdq | .s .repStosq))

/-- The places at which r may hold an address of code that this call or a deeper one has made (own) or that a caller has made (lent), those from which a return with the first may be reached (back),
and those from which a return may be reached with r as it was (kept), are closed under the steps of the code, and the instructions there spare or replace r. -/
def carrying (r own lent back kept : ℕ) : Instr × ℕ → Bool := fun (x, i) =>
  let call := x.mn == .s .call
  let held j := own.testBit j || lent.testBit j
  (!born r x || own.testBit (i + 1)) &&
  (!held i || replaces r x || spares r x && (next x i).all fun j =>
    call && j == i + 1 && !(next x i).all (fun t => t == j || kept.testBit t) || if own.testBit i && !(call && j != i + 1) then own.testBit j else held j) &&
  (kept.testBit i || x.mn != .s .ret && (replaces r x || if call then !(next x i).all kept.testBit else !(next x i).any kept.testBit)) &&
  (x.mn != .s .ret || !own.testBit i || back.testBit i) &&
  (next x i).all fun j => !back.testBit j || if call && j != i + 1 then own.testBit (i + 1) else back.testBit i
def carried (p : Program) (r own lent back kept : ℕ) : Bool := p.code.zipIdx.all (carrying r own lent back kept)

/-- The least such sets (a search). -/
def carriers (p : Program) (r : ℕ) : ℕ × ℕ × ℕ × ℕ := Id.run do
  let code := p.code.toArray
  let n := code.size + 1
  let mut before : Array (List (ℕ × Bool)) := .replicate n []
  let mut todo : List (ℕ × ℕ) := []
  for (x, i) in p.code.zipIdx do
    for j in next x i do before := before.modify j ((i, x.mn == .s .call && j != i + 1) :: ·)
    if born r x then todo := (0, i + 1) :: todo
  let mut kept := Array.replicate n false
  let mut rest := p.code.zipIdx.filterMap fun (x, i) => if x.mn == .s .ret then some i else none
  for _ in [0:16 * n] do
    let j :: t := rest | break
    rest := t
    if kept.getD j true then continue
    kept := kept.set! j true
    rest := ((before.getD j []).map (·.1)).filter (fun i => let x := code.getD i default; !replaces r x && (x.mn != .s .call || (next x i).all (kept.getD · false))) ++ rest
  let mut seen := Array.replicate (3 * n) false
  for _ in [0:16 * n] do
    let (k, i) :: t := todo | break
    todo := t
    if seen.getD (k * n + i) true then continue
    seen := seen.set! (k * n + i) true
    let x := code.getD i default
    if k = 2 then todo := (before.getD i []).map (fun (j, c) => if c then (0, j + 1) else (2, j)) ++ todo
    else if !replaces r x then todo := ((next x i).filter fun j => x.mn != .s .call || j != i + 1 || (next x i).all fun t => t == j || kept.getD t false).map (fun j => (if x.mn == .s .call && j != i + 1 then 1 else k, j)) ++ (if x.mn == .s .ret && k = 0 then [(2, i)] else []) ++ todo
  let bits (k : ℕ) := (seen.extract (k * n) (k * n + n)).foldr (fun b m => 2 * m + b.toNat) 0
  return (bits 0, bits 1, bits 2, kept.foldr (fun b m => 2 * m + b.toNat) 0)

end NistP.Small.Cpu
