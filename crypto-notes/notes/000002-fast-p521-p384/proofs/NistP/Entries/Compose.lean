import NistP.Entries.Masks
import Isa.Abi
/-!
# Both parts of a System V function against a word-level program on bytes

The program takes and returns one byte a word.  The proofs are in `ComposeSound.lean`.
-/
namespace NistP.Entries
open Isa Isa.Sym NistP.Word

/-- The bytes of the buffers: the word that holds each and its position there. -/
def flat (cs : List (List Val × Nat)) : List (Val × Nat) :=
  cs.flatMap fun c => (List.range c.2).map fun j => (c.1.getD (j / 8) .any, 8 * (j % 8))

def valS (x y : List SV) : Val → SV
  | .c v => .c v
  | .inp i => x.getD i .poison
  | .out j => y.getD j .poison
  | _ => .c 0

def bytesS (x y : List SV) : List (Val × Nat) → Bld → List SV × Bld
  | [], b => ([], b)
  | e :: l, b =>
    let r := mkOp [] (.ext e.2 8) (valS x y e.1) (.c 0) (.c 0) b
    let t := bytesS x y l r.2
    (r.1 :: t.1, t.2)

/-- The inputs of the second part; those that are not wired are new inputs from `i` on. -/
def wireS (x y : List SV) : List Val → Nat → List SV
  | [], _ => []
  | v :: l, i => (if v.pure then valS x y v else .n i) :: wireS x y l (i + 1)

structure Both where
  code : List SV
  model : List SV
  b : Bld

def both (w : Wiring) (f1 f2 g : Fn) (status : Bool) : Both :=
  let x1 := nodesFrom 0 f1.nIn
  let r1 := mFn f1 x1 (Bld.init (f1.nIn + w.wires.length))
  let x2 := wireS x1 r1.1 w.wires f1.nIn
  let r2 := mFn f2 x2 r1.2
  let o := bytesS x2 r2.1 (flat w.outs) r2.2
  let i := bytesS x1 [] (flat w.ins) o.2
  let m := mFn g i.1 i.2
  ⟨o.1 ++ (if status then [valS x2 r2.1 w.status] else []), m.1, m.2⟩

/-- The two parts, wired by `w`, compute what `g` does with the calls of `t` inlined. -/
def entrySame (t : Trie Fn) (w : Wiring) (f1 f2 g : Fn) (status : Bool) : Bool :=
  match flatten t 8 g with
  | none => false
  | some g' =>
    let r := both w f1 f2 g' status
    match toAtoms r.code r.b with
    | none => false
    | some (x, b) =>
      match toAtoms r.model b with
      | none => false
      | some (y, b) => finish b && Nat.beq y.length g'.outs.length && (if status then w.status.pure else w.status == .c 0) && x == y

/-- The same, with the sizes of the buffers and without assumptions in the parts. -/
def entryOk (t : Trie Fn) (w : Wiring) (f1 f2 g : Fn) (sizesIn sizesOut : List Nat) (status : Bool) : Bool :=
  w.ins.map (·.2) == sizesIn && w.outs.map (·.2) == sizesOut && noAssertBody f1.body && noAssertBody f2.body &&
    entrySame t w f1 f2 g status

end NistP.Entries
