import NistP.Edge.Core
import Std.Data.HashMap
/-!
# LLVM's IR, read into the small language on a flat memory (part of the statements)

A pointer is a number: bits 0 to 19 are the offset, 32 to 43 the number of the object, and those from 44 on the time of its birth; bits 20 to 31 serve the reading aliases.  Functions have the number 4095 and differ in their times.
In variables a pointer is a sum of two numbers.  A table gives each object a place and a size in W (objects aligned to words), B (the others) or the constants.  Every function takes W and B first.
An access outside its object or to a word that is not aligned is stuck; so are panics, overflows under Rust's checks, false assumptions, and all that is not read here.
What the text promises (flags, attributes, metadata, lifetimes, conventions of calls) is tested where it is promised, also where LLVM would only give poison.  If it is broken, or a result would depend on
where objects lie, a function outside is called (undefined); a broken nuw or nsw of add, sub, mul and shl is stuck instead, unless the text is marked loud (in C, nsw of 128 bits also then),
and so are shifts by 64 or more, ashr by the width or more, and accesses to objects whose number is free.  At most slots local objects are alive, each of less than 2^20 bytes.
Objects are born with the byte junk (0 unless stated), of which undef and poison consist too, or from 256 on with word 15 of W, which the driver takes from its inputs.
Two readings serve controls.  With junk 257, values that are promised noundef are shown, and undef parts and padding of constants hold nothing.  With aliases, a broken noalias of a parameter is stuck, and so are readonly and nocapture beside it.
Not read: scopes and types of accesses (alias.scope, noalias, tbaa); dead_on_unwind, allocptr, immarg and elementtype; the attributes of intrinsics' declarations, strlen and dealloc; use after dealloc; pointers that are
loaded as numbers or numbers that are loaded as pointers.  The text is taken to be valid IR.
-/
namespace NistP.Small.Llvm
open NistP.Edge

inductive T where
  | void | int (n : Nat) | ptr | arr (n : Nat) (t : T) | nil | cons (packed : Bool) (t rest : T) | other
  deriving BEq, Inhabited

def up (n a : Nat) : Nat := (n + a - 1) / a * a
def T.align : T → Nat
  | .int n => min 16 (2 ^ ((n + 7) / 8 * 2 - 1).log2)
  | .ptr => 8 | .arr _ t => t.align | .cons false t r => max t.align r.align | _ => 1
/-- The end of the fields of a structure that begin at o, or the size. -/
def T.stop : T → Nat → Nat
  | t@(.int _), o => o + t.align | .ptr, o => o + 8 | .arr n t, o => o + n * up (t.stop 0) t.align
  | .cons p t r, o => r.stop (up o (if p then 1 else t.align) + up (t.stop 0) t.align) | _, o => o
def T.size (t : T) : Nat := up (t.stop 0) t.align
/-- Field i with its offset. -/
def T.field : T → Nat → Nat → T × Nat
  | .cons p t _, 0, o => (t, up o (if p then 1 else t.align))
  | .cons p t r, i + 1, o => r.field i (up o (if p then 1 else t.align) + t.size)
  | _, _, o => (.other, o)
/-- The numbers and pointers in a value, with their offsets. -/
def T.parts : T → Nat → List (T × Nat)
  | .arr n t, o => (List.range n).flatMap fun i => (t.parts 0).map fun x => (x.1, o + i * t.size + x.2)
  | .cons p t r, o => let a := up o (if p then 1 else t.align); (t.parts 0).map (fun x => (x.1, a + x.2)) ++ r.parts (a + t.size)
  | .void, _ | .nil, _ => [] | t, o => [(t, o)]
def T.slots (t : T) : Nat := ((t.parts 0).map fun x => if x.1 == .ptr then 2 else 1).sum
/-- Types whose layout is read -/
def T.known : T → Bool
  | .int n => [1, 8, 16, 32, 64, 128].contains n | .arr _ t => t.known | .cons _ t r => t.known && r.known | .ptr | .nil => true | _ => false
def T.scalar : T → Bool | .int _ | .ptr => true | _ => false
def T.bits : T → Nat | .int n => n | _ => 64

/-! ## Tokens -/

def word (c : Char) : Bool := c.isAlphanum || ['-', '_', '.', '$', '%', '@', '!', '#'].contains c
def flush (cur : List Char) (l : List String) : List String := if cur.isEmpty then l else .ofList cur.reverse :: l
/-- The words of a line; cur is the word that is open, backwards, and the flag says whether it is inside quotes. -/
def rawFrom : List Char → List Char → Bool → List String
  | [], cur, _ => flush cur []
  | c :: r, cur, true => rawFrom r (c :: cur) (c != '"')
  | c :: r, cur, false => if c == '"' then rawFrom r (c :: cur) true else if c == ';' then flush cur [] else if word c then rawFrom r (c :: cur) false
    else flush cur (if c != ' ' then c.toString :: rawFrom r [] false else rawFrom r [] false)
def raw (s : String) : List String := rawFrom s.toList [] false
/-- The bytes from i up to n, of parts that are given in the order of their places, apart and below n (as T.parts gives them for known types), with holes around them -/
def laid {α : Type} (hole : Nat) (size : α → Nat) (byte : Nat → Nat → Nat) : List ((α × Nat) × Nat) → Nat → Nat → List Nat
  | [], i, n => .replicate (n - i) hole
  | ((p, o), x) :: r, i, n => .replicate (o - i) hole ++ (List.range (size p)).map (byte x) ++ laid hole size byte r (o + size p) n
/-- In groups of eight, for a length that 8 divides -/
def eights : List Nat → List (List Nat)
  | a :: b :: c :: d :: e :: f :: g :: h :: r => [a, b, c, d, e, f, g, h] :: eights r
  | _ => []
/-- The lines of a text with their words (the copies in Small/Read hand texts on in this form) -/
abbrev Ir := List (String × List String)
def Ir.of (l : List String) : Ir := l.map fun x => (x, raw x)
/-- A line without its metadata and groups of attributes; and these. -/
def cut : List String → List String × List String
  | [] => ([], [])
  | t :: r => if t == "," && r.head?.any (·.front == '!') then ([], r.filter (· != ",")) else let c := cut r; if t.front == '#' then (c.1, t :: c.2) else (t :: c.1, c.2)
def tokens (s : String) : List String := (cut (raw s)).1

/-- Up to the bracket that closes, cut at the commas of the first level; and what follows. -/
def group (l : List String) : List (List String) × List String := Id.run do
  let mut (out, cur, depth, rest) := (#[], #[], 0, l)
  for t in l do
    rest := rest.tail
    if [")", "]", "}", ">"].contains t then
      if depth == 0 then break
      depth := depth - 1
    if ["(", "[", "{", "<"].contains t then depth := depth + 1
    if t == "," && depth == 0 then out := out.push cur.toList; cur := #[] else cur := cur.push t
  return ((if cur.isEmpty then out else out.push cur.toList).toList, rest)

abbrev Names := Std.HashMap String
def type (named : Names T) : Nat → List String → T × List String
  | 0, l => (.other, l)
  | n + 1, l =>
    let fields (p : Bool) (l : List String) := let g := group l; (g.1.foldr (fun x r => T.cons p (type named n x).1 r) .nil, g.2)
    match l with
    | "void" :: r => (.void, r)
    | "ptr" :: "addrspace" :: r => (.other, r)
    | "ptr" :: r => (.ptr, r)
    | "[" :: k :: "x" :: r => let t := type named n r; (k.toNat?.elim .other (.arr · t.1), t.2.tail)
    | "{" :: r => fields false r
    | "<" :: "{" :: r => let g := fields true r; (g.1, g.2.tail)
    | t :: r => (if t.front == 'i' && (t.drop 1).isNat then .int (t.drop 1).toNat! else named.getD t .other, r)
    | [] => (.other, [])

/-- The attributes of values (see promises), linkage and fastcc (see direct).  Others (inalloca, returned, weak, ..) are not passed over, so that what follows them is not read. -/
def idle : List String := ["noundef", "nonnull", "noalias", "nocapture", "readonly", "zeroext", "signext", "immarg", "writable", "dead_on_unwind", "allocptr", "internal", "private", "dso_local", "hidden", "fastcc"]
def idleWith : List String := ["dereferenceable", "dereferenceable_or_null", "sret", "range", "captures", "byval", "elementtype"]
/-- Drops attributes, and gives the alignment among them. -/
def plain : Nat → List String → Nat × List String
  | n + 1, "align" :: a :: r => (a.toNat?.getD 1, (plain n r).2)
  | n + 1, l@(t :: r) => if idle.contains t then plain n r else if idleWith.contains t && r.head? == some "(" then plain n (group r.tail).2 else (1, l)
  | _, l => (1, l)
def toType (n : Nat) (l : List String) : List String := (plain n l).2
/-- What plain drops. -/
def said (l : List String) : List String := l.take (l.length - (plain 99 l).2.length)
/-- Attributes of functions and calls that promise nothing about a run that ends, and metadata likewise.  Also those that are not read, or read elsewhere (noundef). -/
def harmless : List String := ["nounwind", "nonlazybind", "uwtable", "inlinehint", "noinline", "alwaysinline", "optnone", "cold", "willreturn", "mustprogress", "nomerge", "optsize", "minsize", "unnamed_addr", "local_unnamed_addr",
  "personality", "ptr", "@rust_eh_personality", "{", "prof", "srcloc", "llvm.loop", "noundef", "alias.scope", "noalias", "tbaa", "tbaa.struct"].flatMap (fun x => [x, "!" ++ x]) ++
  ["probe-stack", "target-cpu", "target-features", "tune-cpu", "frame-pointer", "no-trapping-math", "stack-protector-buffer-size", "min-legal-vector-width", "zero-call-used-regs"].map fun x => "\"" ++ x ++ "\""

/-! ## Code -/

def u (n : Nat) : Ty := ⟨n, false, true⟩
def sg (n : Nat) : Ty := ⟨n, true, false⟩
def b64 (o : Op) (a b : Code) : Code := .bin o (u 64) a b
def k : Nat → Code := .num
def seqs : List Code → Code | [] => .unset | [a] => a | a :: r => .seq a (seqs r)
def calls (f : String) (l : List Code) : Code := .call (.fn f) (l.foldr .arg .nil)
def W : Code := .get 0
def B : Code := .get 1
def flat (f : String) (l : List Code) : Code := calls f (W :: B :: l)
/-- The words of W.  0: the number of the next object (12 bits), the time (20), the number of guards (8), and the mark of .escapes; 1 and 2: the free bytes of W and B; from 3 on results; from 16 on for drivers;
from 32 on the table, two words for each of slots objects, and then two for each guard. -/
def cell (i : Code) : Code := .step 8 (u 64) W i
def room : Nat := 1024
def slots : Nat := 384
def must (c : Code) : Code := .ite c .unset .stop
/-- Where a promise is broken, a function outside is called, which may do anything, and its value is shown. -/
def undefined : Code := b64 .div (calls "undefined" []) (k 3)
def sure (c : Code) : Code := .ite c .unset undefined
def sure' (c : Bool) : Code := if c then .unset else undefined
/-- Code that follows other code, if any -/
def andThen (a b : Code) : Code := if a == .unset then b else if b == .unset then a else .seq a b
def both (a b : Code) : Code := .ite a b (k 0)
def same (a b : Code) (n := 64) : Code := .bin .eq (u (max n 64)) (.bin .xor (u (max n 64)) a b) (k 0)
def bits (a : Code) (lo n : Nat) : Code := b64 .and (if lo == 0 then a else b64 .shr a (k lo)) (k (2 ^ n - 1))
def must' (c : Bool) : Code := if c then .unset else .stop
def upto (i : Nat) (n body : Code) : Code := .seq (.set i (k 0)) (.loop (.seq (.ite (b64 .lt (.get i) n) .unset .brk) body) (.set i (b64 .add (.get i) (k 1))))
/-- What the first v i bytes at p hold is repeated up to n bytes. -/
def doubling (i : Nat) (p n : Code) : Code := .loop (.seq (.ite (b64 .lt (.get i) n) .unset .brk)
  (.copy false (.step 1 (u 64) p (.get i)) p (.ite (b64 .lt (.get i) (b64 .sub n (.get i))) (.get i) (b64 .sub n (.get i))))) (.set i (b64 .add (.get i) (.get i)))
/-- The place a + o -/
def at' (a o : Code) : Code := .step 1 (sg 64) (flat "fastp_at" [a]) o
def low (a : Code) : Code := b64 .and a (k (2 ^ 32 - 1))
def inB (a : Code) : Code := b64 .and (.load 8 (flat ".entry" [a])) (k 1)
def entry (kind start size : Nat) : Nat := start * 2 ^ 32 + size * 4 + kind
/-- The second word of an entry: 2^63 if the object is dead, 2^32 times the number of its last guard, 2^8 times the time of its birth, 16 if the driver has chosen its address, 8 if no other object has it, and the logarithm of its alignment. -/
def second (p : Code) : Code := .step 8 (u 64) p (k 1)
/-- a + o has the object and the time of a. -/
def within (a o : Code) : Code := sure (b64 .lt (b64 .add (bits a 0 20) o) (k (2 ^ 20)))
def functions : Nat := 4095
/-- The length of runtime -/
def helpers : Nat := 22

/-- g: the number of the constants among the data; n: the number of objects in them. -/
def runtime (g n : Nat) (junk := 0) (aliases := false) : List (String × Func) :=
  let v := Code.get
  let off (a : Code) := if aliases then bits a 0 20 else low a
  let size (p : Code) := b64 .shr (low (.load 8 p)) (k 2)
  let there (a : Code) := b64 .lt (bits a 32 12) (bits (.load 8 W) 0 12)
  -- the object of the entry p is the one that a was made for; it is alive
  let own (p a : Code) := if aliases then b64 .le (bits (.load 8 (second p)) 8 20) (b64 .shr a (k 44)) else same (bits (.load 8 (second p)) 8 20) (b64 .shr a (k 44))
  let live (p a : Code) := if aliases then both (own p a) (b64 .lt (.load 8 (second p)) (k (2 ^ 63))) else same (b64 .shr (.load 8 (second p)) (k 8)) (b64 .shr a (k 44))
  let place (n : Code) := Code.step 1 (u 64) (.narrow (.step 1 (u 64) (.ite (b64 .and (v 3) (k 2)) (.ite (b64 .and (v 3) (k 1)) (.glob (g + 1)) (.glob g)) (.ite (b64 .and (v 3) (k 1)) B W)) (b64 .shr (v 3) (k 32))) n) (off (v 2))
  let around (a : Code) := flat ".around" [a]
  let kept (i : Code) := cell (b64 .add (k (32 + 2 * slots)) (b64 .mul i (k 2)))
  let heir (a q : Code) := both (b64 .and (b64 .shr (bits a 20 12) (bits q 33 4)) (k 1)) (b64 .le (bits q 0 20) (b64 .shr a (k 44)))
  [("fastp_at", ⟨3, 4, seqs [.set 3 (flat ".entry" [v 2]), sure (live (v 3) (v 2)), .set 3 (.load 8 (v 3)), .ret (place (b64 .shr (low (v 3)) (k 2)))]⟩),
   (".entry", ⟨3, 4, seqs [.set 3 (bits (v 2) 32 12), .ret (.ite (b64 .lt (v 3) (k n)) (.step 16 (u 64) (.glob g) (v 3))
      (.seq (must (there (v 2))) (cell (b64 .add (k 32) (b64 .mul (b64 .sub (v 3) (k n)) (k 2))))))]⟩),
   -- size, kind, marks
   ("fastp_local", ⟨5, 7, seqs [.set 5 (.load 8 W), must (b64 .lt (bits (v 5) 0 12) (k (n + slots))), must (b64 .lt (v 2) (k (2 ^ 20))), sure (b64 .lt (low (v 5)) (k (2 ^ 31))),
      .store 8 W (b64 .add (v 5) (k 1)), .set 5 (b64 .shl (v 5) (k 32)), .set 6 (.load 8 (cell (b64 .add (k 1) (v 3)))),
      .store 8 (cell (b64 .add (k 1) (v 3))) (b64 .add (v 6) (.ite (v 3) (v 2) (b64 .and (b64 .add (v 2) (k 7)) (k (2 ^ 64 - 8))))),
      .store 8 (flat ".entry" [v 5]) (b64 .or (b64 .shl (v 6) (k 32)) (b64 .or (b64 .shl (v 2) (k 2)) (v 3))),
      .store 8 (second (flat ".entry" [v 5])) (b64 .or (b64 .shl (b64 .shr (v 5) (k 44)) (k 8)) (v 4)), flat "fastp_junk" [v 5], .ret (v 5)]⟩),
   -- kind 2: words that are aligned to 8 only, and whose address is not to be computed on
   ("fastp_born", ⟨4, 5, seqs [.set 4 (flat "fastp_local" [v 2, b64 .and (v 3) (k 1), .ite (v 3) (b64 .add (k 5) (b64 .mul (v 3) (k 3))) (k 30)]), if junk == 257 then .fill (around (v 4)) (k 0) (.span (around (v 4))) else .unset, .ret (v 4)]⟩),
   ("fastp_junk", ⟨3, 7, seqs [.set 6 (around (v 2)), .set 4 (.span (v 6)), .fill (v 6) (k 0) (v 4), if junk == 0 then .unset else
      let x := if junk < 256 then k (junk * 0x0101010101010101) else .load 8 (cell (k 15))
      .ite (v 4) (seqs [.ite (inB (v 2)) (.seq (.store 1 (v 6) (.cast (u 64) (u 8) x)) (.set 5 (k 1))) (.seq (.store 8 (v 6) x) (.set 5 (k 8))), doubling 5 (v 6) (v 4)]) .unset]⟩),
   -- as fastp_at, but in W up to the end of the last word
   (".around", ⟨3, 4, seqs [.set 3 (.load 8 (flat ".entry" [v 2])), .ret (place (.ite (b64 .and (v 3) (k 3)) (b64 .shr (low (v 3)) (k 2)) (b64 .and (b64 .add (b64 .shr (low (v 3)) (k 2)) (k 7)) (k (2 ^ 64 - 8)))))]⟩),
   -- An object whose lifetime starts again holds what it held, or from 256 on junk.
   (".start", ⟨3, 4, seqs [.set 3 (second (flat ".entry" [v 2])), .store 8 (v 3) (b64 .and (.load 8 (v 3)) (k (2 ^ 63 - 1))), if junk ≥ 256 then flat "fastp_junk" [v 2] else .unset]⟩),
   (".end", ⟨3, 4, seqs [.set 3 (second (flat ".entry" [v 2])), .store 8 (v 3) (b64 .or (.load 8 (v 3)) (k (2 ^ 63)))]⟩),
   -- A pointer to the object of a is stored or returned, and may outlive it.  The mark is one more than the highest number of such an object.  When a function returns whose objects reach the mark,
   -- the time goes on, so that objects which get these numbers later are told apart.
   (".escapes", ⟨3, 5, if junk == 257 then .unset else .seq (if !aliases then .unset else .ite (there (v 2)) (.seq (.set 3 (bits (.load 8 (second (flat ".entry" [v 2]))) 32 8)) (.loop (seqs [.ite (v 3) .unset .brk,
      .set 4 (.load 8 (second (kept (v 3)))), must (b64 .eq (both (heir (v 2) (v 4)) (bits (v 4) 37 1)) (k 0)), .set 3 (bits (v 4) 40 8)]) .unset)) .unset) <| .ite (both (there (v 2)) (b64 .le (b64 .shr (.load 8 W) (k 40)) (bits (v 2) 32 12))) (.store 8 W (b64 .or (bits (.load 8 W) 0 40) (b64 .shl (b64 .add (bits (v 2) 32 12) (k 1)) (k 40)))) .unset⟩),
   (".leave", ⟨3, 4, seqs [.set 3 (.load 8 W), .ite (b64 .lt (bits (v 2) 0 12) (b64 .shr (v 3) (k 40))) (.set 3 (b64 .or (low (b64 .add (v 3) (k (2 ^ 12)))) (b64 .shl (bits (v 2) 0 12) (k 40)))) .unset,
      .store 8 W (b64 .or (b64 .and (v 2) (k (2 ^ 40 - 2 ^ 32 + 2 ^ 12 - 1))) (b64 .and (v 3) (k (2 ^ 64 - 2 ^ 40 + 2 ^ 32 - 2 ^ 12))))]⟩),
   -- a + o and a + o + d lie in the object of a or at its end
   (".stays", ⟨5, 6, .ret (both (there (v 2)) (.seq (.set 5 (flat ".entry" [v 2])) (both (own (v 5) (v 2)) (seqs [.set 5 (b64 .add (size (v 5)) (k 1)), .set 3 (b64 .add (off (v 2)) (v 3)),
      both (b64 .lt (v 3) (v 5)) (b64 .lt (b64 .add (v 3) (v 4)) (v 5))]))))⟩),
   -- a + o is a multiple of 2^l wherever the object lies, and m bytes from there on are alive
   (".fits", ⟨6, 7, .ret (both (there (v 2)) (seqs [.set 6 (flat ".entry" [v 2]), .set 3 (b64 .add (off (v 2)) (v 3)),
      both (.ite (v 5) (both (b64 .eq (b64 .and (v 3) (b64 .sub (b64 .shl (k 1) (v 5)) (k 1))) (k 0)) (.ite (bits (v 2) 32 12) (both (own (v 6) (v 2)) (b64 .le (v 5) (bits (.load 8 (second (v 6))) 0 3))) (k 1))) (k 1))
        (.ite (v 4) (both (live (v 6) (v 2)) (both (b64 .le (v 4) (size (v 6))) (b64 .lt (v 3) (b64 .add (b64 .sub (size (v 6)) (v 4)) (k 1))))) (k 1))]))⟩),
   -- the object of a has the mark, and a points to one of its bytes if inside; numbers below 2^20 have the mark 16
   (".marked", ⟨5, 5, .ret (.ite (b64 .shr (v 2) (k 20)) (both (flat ".fits" [v 2, k 0, v 4, k 0]) (b64 .and (.load 8 (second (flat ".entry" [v 2]))) (v 3))) (b64 .and (v 3) (k 16)))⟩),
   -- the comparison of two addresses, by order or not, gives the same wherever objects lie
   (".compared", ⟨5, 5, .ret (.ite (same (bits (v 2) 32 (if aliases then 12 else 32)) (bits (v 3) 32 (if aliases then 12 else 32))) (.ite (b64 .xor (bits (v 2) 32 12) (k functions)) (if aliases then both (there (v 2)) (both (own (flat ".entry" [v 2]) (v 2)) (own (flat ".entry" [v 2]) (v 3))) else k 1) (same (v 2) (v 3)))
      (.ite (v 4) (k 0) (.ite (both (v 2) (v 3)) (both (flat ".marked" [v 2, k 8, k 1]) (flat ".marked" [v 3, k 8, k 1])) (k 1))))⟩),
   -- A parameter a + o that is noalias gets a guard over m bytes; how: 1 readonly, 32 nocapture.  While the call lasts, pointers made from the parameter (heirs) reach these bytes only, and others do not reach
   -- them, unless the guard is readonly and all only read.  The words of a guard: first byte and number of bytes; time, object, how, its bit, the object's guard before.  The result has the time, and the bits
   -- of the guards of which it is an heir.  An heir of a guard that is readonly needs no other such guard.  A guard over the bytes of the last one, for an heir of it, takes the same bit; a pointer that is
   -- an heir of some guards with a bit but not of all is stuck.
   (".guard'", ⟨6, 12, .ite (both (b64 .le (k n) (bits (v 2) 32 12)) (there (v 2))) (seqs [.set 6 (flat ".entry" [v 2]), sure (live (v 6) (v 2)), .set 7 (bits (.load 8 (second (v 6))) 32 8), .set 8 (v 7), .set 9 (k 0), .set 11 (k 0),
      .loop (seqs [.ite (v 8) .unset .brk, .set 10 (.load 8 (second (kept (v 8)))), .set 8 (b64 .shl (k 1) (bits (v 10) 33 4)),
        .ite (heir (v 2) (v 10)) (.seq (.ite (both (bits (v 10) 32 1) (same (v 5) (k 1))) (.ret (v 2)) .unset) (.set 9 (b64 .or (v 9) (v 8)))) (.set 11 (b64 .or (v 11) (v 8))), .set 8 (bits (v 10) 40 8)]) .unset,
      .set 3 (b64 .add (off (v 2)) (v 3)), .set 8 (.bin .sub ⟨64, false, false⟩ (size (v 6)) (v 3)), .set 3 (b64 .or (b64 .shl (v 3) (k 32)) (.ite (b64 .lt (v 4) (v 8)) (v 4) (v 8))),
      .set 8 (.ite (v 7) (.seq (.set 10 (.load 8 (second (kept (v 7))))) (b64 .add (bits (v 10) 33 4) (.ite (both (heir (v 2) (v 10)) (same (v 3) (.load 8 (kept (v 7))))) (b64 .and (v 5) (k 1)) (k 1)))) (k 0)),
      must (b64 .lt (v 8) (k 12)), must (b64 .eq (b64 .and (v 9) (v 11)) (k 0)), .store 8 W (b64 .add (.load 8 W) (k (2 ^ 32 + 2 ^ 12))), .set 10 (bits (.load 8 W) 32 8), must (b64 .lt (v 10) (k 128)), must (b64 .lt (low (.load 8 W)) (k (2 ^ 31))),
      .store 8 (second (v 6)) (b64 .xor (.load 8 (second (v 6))) (b64 .shl (b64 .xor (v 7) (v 10)) (k 32))), .store 8 (kept (v 10)) (v 3),
      .store 8 (second (kept (v 10))) (([(bits (v 2) 32 12, 20), (v 5, 32), (v 8, 33), (v 7, 40)].map fun x => b64 .shl x.1 (k x.2)).foldl (b64 .or) (bits (.load 8 W) 12 20)),
      .ret (b64 .or (b64 .and (v 2) (k (2 ^ 44 - 2 ^ 32 + 2 ^ 20 - 1))) (b64 .or (b64 .shl (bits (.load 8 W) 12 20) (k 44))
        (b64 .shl (b64 .or (v 9) (b64 .shl (k 1) (v 8))) (k 20))))]) (.ret (v 2))⟩),
   -- m bytes at a + o are read or written
   (".use", ⟨6, 10, if !aliases then .unset else .ite (both (v 4) (both (b64 .le (k n) (bits (v 2) 32 12)) (there (v 2)))) (seqs [.set 6 (bits (.load 8 (second (flat ".entry" [v 2]))) 32 8),
      .loop (seqs [.ite (v 6) .unset .brk, .set 7 (.load 8 (kept (v 6))), .set 8 (.load 8 (second (kept (v 6)))), .set 6 (bits (v 8) 40 8),
        .set 9 (.narrow (around (b64 .or (b64 .shl (bits (v 2) 32 12) (k 32)) (b64 .shr (v 7) (k 32)))) (low (v 7))),
        .ite (heir (v 2) (v 8)) (seqs [.step 1 (sg 64) (v 9) (b64 .add (b64 .sub (off (v 2)) (b64 .shr (v 7) (k 32))) (v 3)), must (b64 .eq (b64 .and (v 5) (bits (v 8) 32 1)) (k 0)),
            must (b64 .lt (b64 .add (off (v 2)) (v 3)) (b64 .add (b64 .shr (v 7) (k 32)) (b64 .add (.bin .sub ⟨64, false, false⟩ (low (v 7)) (v 4)) (k 1))))])
          (.ite (both (low (v 7)) (b64 .le (bits (v 8) 32 1) (v 5))) (.apart (.step 1 (sg 64) (around (v 2)) (v 3)) (v 4) (v 9) (low (v 7))) .unset)]) .unset]) .unset⟩),
   -- the guards after the first m end
   (".release", ⟨3, 6, seqs [.set 3 (bits (.load 8 W) 32 8), .loop (seqs [.ite (b64 .lt (v 2) (v 3)) .unset .brk, .set 4 (.load 8 (second (kept (v 3)))), .set 5 (second (flat ".entry" [b64 .shl (bits (v 4) 20 12) (k 32)])),
      .store 8 (v 5) (b64 .xor (.load 8 (v 5)) (b64 .shl (b64 .xor (v 3) (bits (v 4) 40 8)) (k 32))), .set 3 (b64 .sub (v 3) (k 1))]) .unset]⟩),
   -- n bytes from a place
   (".bytes", ⟨2, 4, seqs [.set 3 (k 0), upto 2 (v 1) (.set 3 (b64 .or (v 3) (b64 .shl (.load 1 (.step 1 (u 64) (v 0) (v 2))) (b64 .mul (v 2) (k 8))))), .ret (v 3)]⟩),
   -- address, value, n bytes; in W by way of the word around
   (".put", ⟨5, 9, upto 5 (v 4) (seqs [.set 6 (b64 .add (v 2) (v 5)), .set 7 (.cast (u 64) (u 8) (b64 .shr (b64 .add (k 0) (v 3)) (b64 .mul (v 5) (k 8)))),
      .ite (if junk == 257 then k 1 else inB (v 6)) (.store 1 (flat "fastp_at" [v 6]) (v 7)) (seqs [.narrow (flat "fastp_at" [v 6]) (k 1), .set 8 (around (b64 .and (v 6) (k (2 ^ 64 - 8)))), .set 6 (b64 .mul (b64 .and (v 6) (k 7)) (k 8)),
        .store 8 (v 8) (b64 .or (b64 .and (.load 8 (v 8)) (b64 .xor (b64 .shl (k 255) (v 6)) (k (2 ^ 64 - 1)))) (b64 .shl (v 7) (v 6)))])])⟩),
   -- the same for four bytes at a multiple of four
   (".half", ⟨5, 7, .ite (if junk == 257 then k 1 else inB (v 2)) (flat ".put" [v 2, v 3, v 4]) <| seqs [must (b64 .eq (b64 .and (v 2) (k 3)) (k 0)), .narrow (flat "fastp_at" [v 2]) (k 4), .set 5 (around (b64 .and (v 2) (k (2 ^ 64 - 8)))), .set 6 (b64 .mul (b64 .and (v 2) (k 7)) (k 8)),
      .store 8 (v 5) (b64 .or (b64 .and (.load 8 (v 5)) (b64 .xor (b64 .shl (k (2 ^ 32 - 1)) (v 6)) (k (2 ^ 64 - 1)))) (b64 .shl (low (v 3)) (v 6)))]⟩),
   -- to, from, n
   (".copy", ⟨5, 7, .ite (v 4) (.ite (if junk == 257 then k 1 else .ite (inB (v 2)) (inB (v 3)) (.ite (inB (v 3)) (k 0) (b64 .eq (b64 .and (b64 .or (v 4) (b64 .or (v 2) (v 3))) (k 7)) (k 0))))
      (.copy true (flat "fastp_at" [v 2]) (flat "fastp_at" [v 3]) (v 4))
      (.ite (b64 .eq (b64 .xor (v 2) (v 3)) (k 0)) (.narrow (flat "fastp_at" [v 2]) (v 4)) <| .seq (.apart (flat "fastp_at" [v 2]) (v 4) (flat "fastp_at" [v 3]) (v 4)) (upto 6 (v 4)
        (.ite (.ite (inB (v 2)) (k 0) (.ite (b64 .and (b64 .add (v 2) (v 6)) (k 7)) (k 0) (b64 .lt (b64 .add (v 6) (k 7)) (v 4))))
          (.seq (.store 8 (at' (v 2) (v 6)) (calls ".bytes" [at' (v 3) (v 6), k 8])) (.set 6 (b64 .add (v 6) (k 7)))) (flat ".put" [b64 .add (v 2) (v 6), .load 1 (at' (v 3) (v 6)), k 1]))))) .unset⟩),
   -- to, value, n
   (".fill", ⟨5, 7, .ite (v 4) (if junk == 257 then .fill (flat "fastp_at" [v 2]) (v 3) (v 4) else .ite (.ite (inB (v 2)) (b64 .eq (v 3) (k 0)) (b64 .eq (b64 .and (b64 .or (v 2) (v 4)) (k 7)) (k 0)))
      (.seq (.set 6 (flat "fastp_at" [v 2])) (.ite (v 3) (seqs [.store 8 (v 6) (b64 .mul (v 3) (k 0x0101010101010101)), .set 5 (k 8), doubling 5 (v 6) (v 4)]) (.fill (v 6) (k 0) (v 4))))
      (upto 5 (v 4) (flat ".put" [b64 .add (v 2) (v 5), v 3, k 1]))) .unset⟩)]

example : (runtime 0 0).length = helpers := rfl

structure Module where
  named : Names T
  address : Names Nat                      -- of constants and functions
  sigs : Names (T × List T)                -- of the functions that are defined
  taken : List String                      -- those whose address lies in constants
  views : String → String → Option (List Code → Code)      -- what is run in place of a call, by the names of caller and function
  strict : Bool                            -- for C: numbers may become pointers and addresses be put into aggregates; and, zext may take undef; nsw of 128 bits is stuck also if loud
  junk : Nat
  says : Names (List (List String))        -- the attributes of result and parameters, and those of the function, also where it is only declared
  sizes : Names Nat                        -- of constants
  groups : Names (List String)             -- of attributes, and nodes of metadata
  loud : Bool                              -- a broken nuw or nsw of add, sub, mul, shl calls undefined; else it is stuck
  aliases : Bool                           -- noalias, readonly and nocapture are read; not with strict

def number (bits : Nat) (t : String) : Nat := (t.toInt?.getD 0 % 2 ^ bits).toNat
def join : List Code → Code | [a, o] => if o == k 0 then a else .seq (within a o) (b64 .add a o) | [a] => a | _ => .stop
def unjoin (t : T) (c : Code) : List Code := if t == .ptr then [c, k 0] else [c]
def Module.type (M : Module) (l : List String) := Llvm.type M.named 9 l

/-- A constant: a number for each part, or 2^128 for the junk of W; strings give bytes. -/
def Module.const (M : Module) : Nat → T → List String → Option (List Nat)
  | 0, _, _ => none
  | n + 1, t, l =>
    let each (l : List String) := ((group l).1.mapM fun x => let y := M.type x; M.const n y.1 y.2).map List.flatten
    Option.filter (·.length == (t.parts 0).length) <| match l with
    | ["true"] => some [1]
    | "{" :: r | "[" :: r | "<" :: "{" :: r => each r
    | ["inttoptr", "(", "i64", a, "to", "ptr", ")"] => if a.isNat && a.toNat! < 2 ^ 20 then some [a.toNat!] else none
    | "getelementptr" :: r => match r.dropWhile ["inbounds", "nuw", "nusw"].contains with
      | ["(", "i8", ",", "ptr", g, ",", "i64", o, ")"] => if o.isNat && o.toNat! ≤ M.sizes.getD g 0 then (M.address[g]?).map fun a => [a + o.toNat!] else none
      | "(" :: r => match (group r).1, M.type r with
        | [_, ["ptr", g], ["i64", "0"], ["i64", i]], (.arr _ e, "," :: _) => if i.isNat && e.known && i.toNat! * e.size ≤ M.sizes.getD g 0 then (M.address[g]?).map fun a => [a + i.toNat! * e.size] else none
        | _, _ => none
      | _ => none
    | [x] =>
      if x.front == '@' then (M.address[x]?).map ([·])
      else if x.isInt then some [number t.bits x]
      else if x.startsWith "c\"" then
        let hex (c : Char) := if c.isDigit then c.toNat - 48 else c.toUpper.toNat - 55
        some ((((x.drop 2).dropEnd 1).toString.toList.foldl (fun (s : List Nat × Nat) c => match s with
          | (r, 0) => if c == '\\' then (r, 1) else (c.toNat :: r, 0)
          | (r, 1) => if c == '\\' then (92 :: r, 0) else (hex c :: r, 2)
          | (r, _) => ((r.headD 0 * 16 + hex c) :: r.tail, 0)) ([], 0)).1.reverse)
      else if ["false", "null", "zeroinitializer"].contains x then some ((t.parts 0).map fun _ => 0)
      else if ["undef", "poison"].contains x then some ((t.parts 0).map fun p => if M.junk ≥ 256 then 2 ^ 128 else M.junk * ((2 ^ 128 - 1) / 255) % 2 ^ p.1.bits)
      else none
    | _ => none

/-- The variables of values; those that may hold the outcome of a test. -/
structure Scope where
  vars : Names Nat
  tests : Names Unit
  name : String
  places : Names (List String) := {}       -- addresses as numbers, with their pointers
  words : Std.HashMap Nat (List Code) := {}     -- for results of getelementptr by a variable number of words, the pointer
  known : Std.HashMap Nat (Nat × Nat × Nat) := {}     -- for results of alloca and parameters: the bytes from there on, those that stay alive, the alignment
  locals : Names Bool := {}                -- results of alloca; whether they have lifetimes

section
variable (M : Module) (S : Scope)

def value (t : T) (l : List String) : List Code :=
  match l, M.const 9 t l with
  | _, some c => ((t.parts 0).zip c).flatMap fun x => unjoin x.1.1 (if x.2 == 2 ^ 128 then .cast (u 64) (u (min x.1.1.bits 64)) (.load 8 (cell (k 15))) else k x.2)
  | [x], _ => (S.vars[x]?).elim (.replicate t.slots .stop) fun i => (List.range' i t.slots).map .get
  | _, _ => .replicate t.slots .stop
/-- Type, alignment and value of an operand. -/
def operand (l : List String) : T × Nat × List Code := let t := M.type l; let p := plain 99 t.2; (t.1, p.1, value M S t.1 p.2)
def one (l : List String) : Code := join (operand M S l).2.2
/-- As a plain number (the same value). -/
def plainly (t : T) (l : List String) (c : Code) : Code := if t.bits ≤ 64 && S.tests.contains (l.getLastD "") then b64 .add (k 0) c else c

/-- The address without time and guards, if aliases are read -/
def address (c : Code) : Code := if M.aliases then b64 .and c (k (2 ^ 44 - 2 ^ 32 + 2 ^ 20 - 1)) else c
def use (p : List Code) (n : Code) (write : Nat) : Code := if M.aliases then flat ".use" (p ++ [n, k write]) else .unset
/-- p is aligned to al, and n bytes from there on are alive.  What alloca or a parameter gives is known; a pointer that lies whole words behind another is aligned to 8 if that is. -/
def fits (p : List Code) (n al : Nat) : Code := if n == 0 && al ≤ 1 then .unset else match p with
  | [.get x, _] => if n ≤ (S.known.getD x (0, 0, 1)).2.1 && al ≤ (S.known.getD x (0, 0, 1)).2.2 then .unset else if al == 8 && S.words.contains x then .seq (sure (flat ".fits" (p ++ [k n, k 0]))) (sure (flat ".fits" (S.words.getD x [] ++ [k 0, k 3]))) else sure (flat ".fits" (p ++ [k n, k al.log2]))
  | _ => sure (flat ".fits" (p ++ [k n, k al.log2]))
/-- Before an access; the alignment of a word is checked by the language. -/
def access (t : T) (al : Nat) (p : List Code) (write : Nat) : Code :=
  let n := ((t.parts 0).headD default).1.size
  seqs ([use M p (k t.size) write, if al == 8 && n ≥ 8 then .unset else fits S p 0 al].filter (· != .unset))
/-- x lies in one of the ranges. -/
def ranged (n : Nat) (x : Code) : List Nat → Code
  | lo :: hi :: r => .ite (.bin .lt (u (max n 64)) (if lo == 0 then x else .bin .sub (u n) x (k lo)) (k ((hi + 2 ^ n - lo) % 2 ^ n))) .unset (ranged n x r)
  | _ => undefined
def numbers (n : Nat) (l : List String) : List Nat := (l.filter (·.isInt)).map (number n)
/-- What attributes promise of a value.  Those of noalias and readonly are read where a function begins. -/
def promises (t : T) (l : List String) (v : List Code) : Code :=
  let arg (x : String) := ((l.dropWhile (· != x)).dropWhile (!·.isNat)).headD "0" |>.toNat!
  let inner (x : String) := (l.dropWhile (· != x)).drop 2
  let al := if l.contains "align" then arg "align" else 1
  andThen (if M.junk == 257 && l.contains "noundef" then seqs (v.map fun x => .bin .div (u 128) x (k 3)) else .unset) <| match t, v with
  | .ptr, [a, o] =>
    let n := max (max (arg "dereferenceable") (arg "dereferenceable_or_null")) (max (M.type (inner "sret")).1.size (M.type (inner "byval")).1.size)
    seqs ([if l.contains "nonnull" && n == 0 then .ite (b64 .shr a (k 20)) (within a o) (sure (join v)) else .unset,
      if l.contains "writable" then sure (both (flat ".fits" [a, o, k 0, k 0]) (b64 .eq (b64 .and (.load 8 (flat ".entry" [a])) (k 2)) (k 0))) else .unset,
      if l.contains "dereferenceable_or_null" && !l.contains "nonnull" && !l.contains "dereferenceable" then .ite a (fits S v n al) (sure (b64 .eq o (k 0))) else fits S v n al].filter (· != .unset))
  | .int n, [x] => if l.contains "range" then ranged n x (numbers n ((inner "range").takeWhile (· != ")"))) else .unset
  | _, _ => sure' !(["nonnull", "align", "range", "dereferenceable", "dereferenceable_or_null"].any l.contains)
/-- Attributes of a function or call, groups put in, without their values -/
def attributes (l : List String) : List String :=
  let l := l.flatMap fun x => if x.front == '#' then M.groups.getD x ["?"] else [x]
  ((l.zip ("" :: l)).filter fun x => x.1 != "=" && x.2 != "=").map (·.1)
/-- The metadata of an instruction with the result v -/
def noted (t : T) (v : List Code) : List String → Code
  | x :: node :: r =>
    let l := M.groups.getD node []
    let c := if ["!align", "!range"].contains x && l.isEmpty then undefined else match x with
      | "!noundef" => promises M S t ["noundef"] v
      | "!nonnull" => promises M S t ["nonnull"] v
      | "!align" => promises M S t ("align" :: l) v
      | "!range" => (match t, v with | .int n, [y] => ranged n y (numbers n l) | _, _ => undefined)
      | _ => sure' (harmless.contains x)
    andThen c (noted t v r)
  | _ => .unset

def load (t : T) (al : Nat) (a o : Code) : Code :=
  let word (d : Nat) := if al ≥ 8 then Code.load 8 (at' a (if d == 0 then o else b64 .add o (k d))) else calls ".bytes" [at' a (b64 .add o (k d)), k 8]
  match t.size with
  | 1 => .load 1 (at' a o) | 8 => word 0 | 16 => .bin .or (u 128) (word 0) (.bin .shl (u 128) (word 8) (k 64))
  | n => let bytes := calls ".bytes" [at' a o, k n]; if n == 4 && al > 4 then .load 4 (at' a o) else if n == 4 && al == 4 then .ite (inB a) bytes (.load 4 (at' a o)) else bytes
def store (t : T) (al : Nat) (a o x : Code) : Code :=
  let word (d : Nat) (x : Code) := if al ≥ 8 then Code.store 8 (at' a (if d == 0 then o else b64 .add o (k d))) x else flat ".put" [b64 .add (join [a, o]) (k d), x, k 8]
  match t.size with
  | 8 => word 0 x | 16 => .seq (word 0 (.cast (u 128) (u 64) x)) (word 8 (.cast (u 128) (u 64) (.bin .shr (u 128) x (k 64))))
  | n => let by' (f : String) := flat f [join [a, o], x, k n]; if n == 4 && al > 4 then by' ".half" else if n == 4 && al == 4 then .ite (inB a) (by' ".put") (by' ".half") else by' ".put"
def escapes (a c : Code) : Code := if a matches .num _ then c else .seq (flat ".escapes" [a]) c
/-- The slots of a value that is stored or returned, by parts. -/
def byParts : List (T × Nat) → List Code → List (T × Nat × Code)
  | (.ptr, o) :: r, a :: b :: l => (.ptr, o, escapes a (join [a, b])) :: byParts r l
  | (t, o) :: r, a :: l => (t, o, a) :: byParts r l
  | _, _ => []
def whole (t : T) : Bool := t.known && (t.parts 0).all (·.1 != .int 1)

def arith (o : String) (n : Nat) (a b : Code) : Code :=
  let wrap (p : Op) := if n < 64 then Code.cast (u 64) (u n) (b64 p a b) else .bin p (u n) a b
  let keep (p : Op) := Code.bin p (u (max n 64)) a b
  match o with
  | "add" => wrap .add | "sub" => wrap .sub | "mul" => wrap .mul | "shl" => wrap .shl
  | "and" => keep .and | "or" => keep .or | "xor" => keep .xor | "lshr" => keep .shr | "udiv" => keep .div | "urem" => keep .mod
  | "ashr" => .bin .shr (sg n) a b | "sdiv" => .bin .div (sg n) a b | "srem" => .bin .mod (sg n) a b
  | _ => .stop
def compare (o : String) (n : Nat) (a b : Code) : Code :=
  let t := if o.front == 's' then sg n else u (max n 64)
  let differ := if b == k 0 then a else .bin .xor t a b
  match (o.drop (if o.length == 3 then 1 else 0)).toString with
  | "eq" => .bin .eq t differ (k 0) | "ne" => .bin .ne t differ (k 0)
  | "lt" => .bin .lt t a b | "gt" => .bin .lt t b a | "le" => b64 .eq (.bin .lt t b a) (k 0) | "ge" => b64 .eq (.bin .lt t a b) (k 0)
  | _ => .stop

/-- A call that says l of result, arguments and function.  Caller and function agree on the convention, and the caller promises no more of aliases than the function.  Before it,
what either promises of the arguments holds. -/
def direct (f : String) (sig : T × List T) (l : List (List String)) (ops : List (List Code)) : Code :=
  let says := M.says.getD f []
  let abi (x : List String) := x.filter ["fastcc", "zeroext", "signext"].contains ++ ["sret", "byval"].flatMap fun y => (x.dropWhile (· != y)).takeWhile (· != if y == "sret" then ")" else "")
  let agree := says.length == l.length && (let h := (says.headD []).filter (!["internal", "private", "dso_local", "hidden"].contains ·); h == l.headD [] || h == (l.headD []).erase "noundef") && (l.zip says).all fun x => abi x.1 == abi x.2 && (x.1.filter ["noalias", "readonly", "nocapture", "captures"].contains).all x.2.contains
  let quiet := (l.getLastD [] ++ says.getLastD []).all (fun x => harmless.contains x || x == "noreturn") || f.startsWith "@llvm." || !M.sigs.contains f && (f == "@strlen" || f.endsWith "___rust_dealloc")
  let before := ((sig.2.zip ops).zip (l.tail.zip says.tail)).foldr (fun x r => andThen (promises M S x.1.1 x.2.1 x.1.2) (andThen (if x.2.1 == x.2.2 then .unset else promises M S x.1.1 x.2.2 x.1.2) r)) .unset
  andThen (sure' (agree && quiet && !(l.headD [] ++ says.headD []).contains "noalias")) <| andThen before <| match M.views S.name f with
  | some v => if l.any (·.contains "byval") then .stop else v ops.flatten
  | none => if M.sigs[f]? == some sig then flat f ops.flatten else .stop

/-- A call: what is run, and the slots of the result after it; x is a variable for the first part.  head and tail: the attributes of result and call. -/
def call (t : T) (f : String) (l : List (List String)) (x : Nat) (head tail : List String) : Code × List Code :=
  let ops := l.map (operand M S)
  let args := ops.flatMap (·.2.2)
  let a (i : Nat) := join ((ops.getD i default).2.2)
  let n := (ops.getD 0 default).1.bits
  let carry (o : Op) (t : Ty) := Code.set x (.bin o t (.bin o t (a 1) (a 2)) (b64 .ne (a 0) (k 0)))
  let high := Code.cast (u 128) (u 64) (.bin .shr (u 128) (.get x) (k 64))
  let copy (_ : Unit) := if (ops.take 2).all (·.2.1 ≥ 8) then
      Code.ite (b64 .and (a 2) (k 7)) (flat ".copy" [a 0, a 1, a 2]) (.ite (a 2) (.copy true (at' (args.getD 0 .stop) (args.getD 1 .stop)) (at' (args.getD 2 .stop) (args.getD 3 .stop)) (a 2)) .unset) else flat ".copy" [a 0, a 1, a 2]
  let says := l.map fun p => said (M.type p).2
  let uses (w r : List Code) := andThen (use M w (a 2) 1) (if r.isEmpty then .unset else use M r (a 2) 0)
  let (p, q) := (address M (a 0), address M (a 1))
  let life (g : String) := (if S.locals[(l.getLastD []).getLastD ""]? == some true then flat g [args.getD (args.length - 2) .stop] else undefined, [])
  if f == "@llvm.experimental.noalias.scope.decl" then (.unset, []) else
  if !ops.all (·.1.known) then (.stop, []) else
  (fun r => if !f.startsWith "@llvm." then r else (andThen (sure' (tail.all harmless.contains && head.all harmless.contains && !(says.headD []).contains "readonly" && (f.startsWith "@llvm.memcpy" || !says.any (·.contains "noalias"))))
    ((ops.zip says).foldr (fun y c => andThen (promises M S y.1.1 y.2 y.1.2.2) c) (andThen r.1 (promises M S t head r.2))), r.2)) <|
  match f.splitOn "." with
  | ["@llvm", "memcpy", _, _, "i64"] => (.seq (.ite (same (bits (args.getD 0 .stop) 32 12) (bits (args.getD 2 .stop) 32 12)) (.ite (b64 .xor p q) (sure (.ite (b64 .lt p q) (b64 .le (b64 .add p (a 2)) q) (b64 .le (b64 .add q (a 2)) p))) .unset) .unset) (andThen (uses (args.take 2) ((args.drop 2).take 2)) (copy ())), [])
  | ["@llvm", "memmove", _, _, "i64"] => (andThen (uses (args.take 2) ((args.drop 2).take 2)) (copy ()), [])
  | ["@llvm", "memset", _, "i64"] => (andThen (uses (args.take 2) []) (flat ".fill" [a 0, a 1, a 2]), [])
  | ["@llvm", "lifetime", "start", _] => life ".start"
  | ["@llvm", "lifetime", "end", _] => life ".end"
  | ["@llvm", "prefetch", _] => (.probe 1 (at' (args.getD 0 .stop) (args.getD 1 .stop)), [])
  | ["@llvm", "assume"] => (must (a 0), [])
  | ["@llvm", o, "with", "overflow", _] =>
    (.unset, [.bin (match (o.drop 1).toString with | "add" => .add | "sub" => .sub | _ => .mul) ⟨n, o.front == 's', false⟩ (a 0) (a 1), k 0])
  | ["@llvm", "usub", "sat", _] => (.unset, [.ite (.bin .lt (u n) (a 0) (a 1)) (k 0) (.bin .sub (u n) (a 0) (a 1))])
  | ["@llvm", "umin", _] => (.unset, [.ite (.bin .lt (u n) (a 0) (a 1)) (a 0) (a 1)])
  | ["@llvm", "umax", _] => (.unset, [.ite (.bin .lt (u n) (a 0) (a 1)) (a 1) (a 0)])
  | ["@llvm", "cttz", _] => (.unset, [.bin .ctz (u n) (a 0) (k 0)])
  | ["@llvm", "x86", "addcarry", "64"] => (carry .add ⟨128, false, false⟩, [high, .cast (u 128) (u 64) (.get x)])
  | ["@llvm", "x86", "subborrow", "64"] => (carry .sub (u 128), [b64 .and high (k 1), .cast (u 128) (u 64) (.get x)])
  | _ =>
    let to (g : String) := direct M S g (t, ops.map (·.1)) (head :: says ++ [tail]) (ops.map (·.2.2))
    let c := if f.front == '@' then to f else
      (M.taken.filter fun g => M.sigs[g]? == some (t, ops.map (·.1))).foldr (fun g r => .ite (b64 .xor (join (value M S .ptr [f])) (k (M.address.getD g 0))) r (to g)) .stop
    let after := sure' !(tail ++ (M.says.getD f []).getLastD []).contains "noreturn"
    match t.parts 0 with
    | [] => (andThen c after, [])
    | p :: r => let v := unjoin p.1 (.get x) ++ r.zipIdx.flatMap fun y => unjoin y.1.1 (.load 8 (cell (k (3 + y.2))))
      (andThen (.set x c) (andThen after (promises M S t head v)), v)

/-- Assembly that is a comment or a prefetch. -/
def assembly (t : T) (l tail : List String) : Code × List Code :=
  match l.dropWhile (·.front != '"') with
  | text :: "," :: how :: "(" :: r =>
    let x := (group r).1.map (operand M S)
    if !((group r).2.isEmpty && (group r).1.all (fun p => let s := said (M.type p).2; s.isEmpty || s.head? == some "elementtype" && s.count ")" == 1 && s.getLast? == some ")") && tail.all fun y => harmless.contains y || !how.endsWith "~{memory}\"" && ["memory", "(", ")", "none", "inaccessiblemem", ":", "readwrite"].contains y) then (.stop, []) else
    if ["\"/* $" ++ "{0} */\"", "\"/* $" ++ "{0:q} */\""].contains text && ["\"=&r,0\"", "\"r,~{memory}\""].contains how && (t == .void || t == .int 64 && x.map (·.1) == [t]) then (.unset, if how == "\"=&r,0\"" then x.flatMap (·.2.2) else [])
    else if ["\"prefetcht0 [$" ++ "{0:q}]\"", "\"prfm pldl1keep, [$" ++ "{0}]\""].contains text && how == "\"r,~{memory}\"" then (match x with | [(.ptr, _, [a, o])] => .probe 1 (at' a o) | _ => .stop, [])
    else ((M.views S.name (text ++ how)).elim .stop (· (x.flatMap (·.2.2))), (t.parts 0).zipIdx.map fun p => match p.1.1 with
      | .int n => if n ≤ 64 ∧ p.2 < 13 then .cast (u 64) (u n) (.load 8 (cell (k (3 + p.2)))) else .stop
      | _ => .stop)
  | _ => (.stop, [])

/-- Indices with the sizes by which they are multiplied -/
def offsets : T → List (List String) → List (Code × Nat)
  | t@(.cons ..), i :: r => let f := t.field ((i.getLastD "").toNat?.getD 999999) 0; if f.1 == .other then [(.stop, 1)] else (k f.2, 1) :: match f.1, r with
      | _, [] => []
      | .arr _ e, [j] => [(one M S j, e.size)]
      | _, _ => [(.stop, 1)]
  | .arr _ e, i :: r => (one M S i, e.size) :: offsets e r
  | _, [] => []
  | _, _ => [(.stop, 1)]
def offset (l : List (Code × Nat)) (o : Code) : Code := l.foldl (fun o x => b64 .add o (if x.2 == 1 then x.1 else b64 .mul x.1 (k x.2))) o
/-- For inbounds, nusw and nuw: nothing is added, or the indices are small, not negative if there are several or if nuw, and the address stays in its object. -/
def inbounds (nuw : Bool) (l : List (Code × Nat)) (a o : Code) : Code :=
  let l := l.filter (·.1 != k 0)
  let small (x : Code) := if nuw || l.length > 1 then b64 .lt x (k (2 ^ 31)) else .ite (b64 .lt x (k (2 ^ 31))) (k 1) (b64 .lt (k (2 ^ 64 - 2 ^ 31)) x)
  let d := match l with | [(.num i, n)] => k (i * n % 2 ^ 64) | _ => offset l (k 0)
  let known (x : Code × Nat) := match x.1 with | .num i => i < 2 ^ 31 | _ => false
  let static := match a, d with | .get x, .num d => l.all known && d ≤ (S.known.getD x default).1 | _, _ => false
  if l.any (·.2 ≥ 2 ^ 20) then undefined else if l.isEmpty || static then .unset else
  .seq (seqs ((l.filter (!known ·)).map fun x => sure (small x.1))) (.ite (flat ".stays" [a, o, d]) .unset (sure (b64 .eq d (k 0))))

def parameters (l : List String) : List (List String) × List String := group ((((l.zip l.tail).dropWhile fun x => !(x.2 == "(" && (x.1.front == '@' || x.1.front == '%'))).drop 1).map (·.2))
/-- undef and poison are only moved, put into aggregates, stored or passed.  An address is taken as a number only to compare it with 0, to subtract another in its object, if the driver has chosen it,
or where views or strict allow it. -/
def exposed (l : List String) : Code :=
  let vague (x : List String) := x.contains "undef" || x.contains "poison"
  andThen (sure' !(vague l && (!(["insertvalue", "store", "call"].contains (l.headD "") || M.strict && ["and", "zext"].contains (l.headD "") && !l.contains "poison") || (parameters l).1.any fun x => vague x && x.contains "noundef"))) <|
  let p (x : String) := (S.places[x]?).map fun y => join (value M S .ptr y)
  match l.filter (!["nuw", "nsw"].contains ·) with
  | ["icmp", "eq", "i64", _, ",", "0"] | ["icmp", "ne", "i64", _, ",", "0"] => .unset
  | l => match l, p (l.getD 2 ""), p (l.getD 4 "") with
    | ["sub", "i64", _, ",", _], some a, some b => sure (flat ".compared" [a, b, k 1])
    | _, _, _ => if M.strict && l.head? == some "insertvalue" || (M.views S.name "ptrtoint").isSome then .unset else seqs ((l.filterMap p).map fun a => sure (flat ".marked" [a, k 16, k 0]))

/-- The type of the result, what is run, and the slots of the result; x is a spare variable.  tail: the groups of attributes. -/
def instruction (x : Nat) (l tail : List String) : T × Code × List Code :=
  let flags := ["nuw", "nsw", "exact", "inbounds", "nusw", "nneg", "disjoint", "samesign", "volatile"]
  let o := l.headD ""
  let has := (l.tail.takeWhile flags.contains).contains
  let r := l.tail.dropWhile flags.contains
  let g := (group r).1
  let nth (i : Nat) := g.getD i []
  let align (t : T) := (g.find? (·.head? == some "align")).elim t.align (·.getLastD "1" |>.toNat?.getD 1)
  let provided (f : String) (c : Code) := if has f then sure c else .unset
  match o with
  | "alloca" => let t := (M.type r).1; let al := align t
    (.ptr, must' (t.known && g.length == 2 && (nth 1).head? == some "align"), [flat "fastp_local" [k t.size, k (decide (al < 8)).toNat, k (8 + min al.log2 7)], k 0])
  | "load" => let t := (M.type r).1; let p := (operand M S (nth 1)).2.2
    (t, if whole t then access M S t (align t) p 0 else .stop, (t.parts 0).flatMap fun y => unjoin y.1 (load y.1 (align t) (p.getD 0 .stop) (if y.2 == 0 then (p.getD 1 .stop) else b64 .add (p.getD 1 .stop) (k y.2))))
  | "store" => let v := operand M S (nth 0); let p := (operand M S (nth 1)).2.2
    (.void, if whole v.1 && ((v.1.parts 0).map (·.1.size)).sum == v.1.size then andThen (access M S v.1 (align v.1) p 1) (seqs ((byParts (v.1.parts 0) v.2.2).map fun y => store y.1 (align v.1) (p.getD 0 .stop) (if y.2.1 == 0 then (p.getD 1 .stop) else b64 .add (p.getD 1 .stop) (k y.2.1)) y.2.2)) else .stop, [])
  | "getelementptr" => let p := (operand M S (nth 1)).2.2; let d := offsets M S (.arr 0 (M.type r).1) (g.drop 2)
    (.ptr, if !((M.type r).1.known && (g.drop 2).all fun i => i.head? == some "i64" || i.head? == some "i32" && (i.getLastD "").toNat?.any (· < 2 ^ 31)) then .stop else
      if ["inbounds", "nusw", "nuw"].any has then inbounds S (has "nuw") d (p.getD 0 .stop) (p.getD 1 .stop) else .unset, [(p.getD 0 .stop), offset d (p.getD 1 .stop)])
  | "icmp" => let t := M.type r.tail; let h := (group t.2).1; let n := t.1.bits
    let a := join (value M S t.1 (h.getD 0 [])); let b := join (value M S t.1 (h.getD 1 []))
    let null := b == k 0 && ["eq", "ne"].contains (r.headD "")
    if t.1 == .ptr then (.int 1, andThen (sure' (!has "samesign" && (r.headD "").front != 's')) (if null then .unset else sure (flat ".compared" [a, b, k (!["eq", "ne"].contains (r.headD "")).toNat])), [compare (r.headD "") 64 (address M a) (address M b)]) else
    (.int 1, andThen (must' t.1.scalar) (provided "samesign" (.bin .lt (u (max n 64)) (.bin .xor (u (max n 64)) a b) (k (2 ^ (n - 1))))), [compare (r.headD "") n a b])
  | "zext" | "sext" | "trunc" | "ptrtoint" | "inttoptr" | "freeze" =>
    let a := M.type r; let w := a.2.takeWhile (· != "to"); let v := join (value M S a.1 w); let t := if o == "freeze" then a.1 else (M.type (a.2.dropWhile (· != "to")).tail).1
    let below (n : Nat) := Code.bin .lt (u (max a.1.bits 64)) (plainly S a.1 w v) (k (2 ^ n))
    let y := if o == "sext" then .cast (sg a.1.bits) (u t.bits) v else if t.bits < a.1.bits then .cast (u a.1.bits) (u t.bits) v else if o == "ptrtoint" then (if M.strict then escapes ((value M S a.1 w).headD .stop) v else address M v) else v
    (t, [provided "nneg" (below (a.1.bits - 1)), provided "nuw" (below t.bits), provided "nsw" (same (.cast (sg t.bits) (u a.1.bits) y) v a.1.bits),
      if o == "inttoptr" && !M.strict then sure (below 20) else .unset].foldr andThen (must' (t.scalar && a.1.scalar && (o != "ptrtoint" || t == .int 64))), unjoin t y)
  | "select" => let c := one M S (nth 0); let a := operand M S (nth 1); let b := operand M S (nth 2)
    (a.1, must' ((nth 0).head? == some "i1"), if a.2.2 == [k 1] && b.2.2 == [k 0] then [c] else if a.2.2 == [k 0] && b.2.2 == [k 1] then [b64 .eq c (k 0)] else (a.2.2.zip b.2.2).map fun y => .ite c y.1 y.2)
  | "extractvalue" | "insertvalue" => let a := operand M S (nth 0); let i := (g.getLastD []).headD "" |>.toNat?.getD 999999
    let f := match a.1 with | .arr _ e => e | t => (t.field i 0).1
    let before := match a.1 with | .arr _ e => i * e.slots | t => ((List.range i).map fun j => (t.field j 0).1.slots).sum
    if o == "extractvalue" then (f, if g.length == 2 then .unset else .stop, (a.2.2.drop before).take f.slots)
    else (a.1, if g.length == 3 then .unset else .stop, a.2.2.take before ++ (operand M S (nth 1)).2.2 ++ a.2.2.drop (before + f.slots))
  | "call" => let t := M.type (toType 99 r)
    match t.2 with
    | "asm" :: s => (t.1, if (said r).isEmpty then assembly M S t.1 s tail else (.stop, []))
    | f :: "(" :: s => (t.1, if (group s).2.isEmpty then call M S t.1 f (group s).1 x (said r) tail else (.stop, []))
    | _ => (t.1, .stop, .replicate t.1.slots .stop)
  | _ => let t := M.type r; let h := (group t.2).1; let n := t.1.bits
    let a := join (value M S t.1 (h.getD 0 [])); let b := join (value M S t.1 (h.getD 1 []))
    let (a', b') := (plainly S t.1 (h.getD 0 []) a, plainly S t.1 (h.getD 1 []) b)
    let y := arith o n a' b'
    let zero (c : Code) := Code.bin .eq (u (max n 64)) c (k 0)
    -- the operation does not wrap around: at twice the width it gives the same
    let exact (p : Op) (s : Bool) := let wide (c : Code) := Code.cast ⟨n, s, true⟩ (u (2 * n)) c
      let test := sure (same (.bin p (u (2 * n)) (wide a') (if p == .shl then b' else wide b')) (wide y) (2 * n))
      if p == .shl then .ite (.bin .lt (u (max n 64)) b (k n)) test .unset else test
    let kept := ([("add", Op.add), ("sub", .sub), ("mul", .mul), ("shl", .shl)].lookup o).toList.flatMap fun p => ([("nuw", false), ("nsw", true)].filter (has ·.1)).map (p, ·.2)
    let (loud, silent) := kept.partition fun p => M.loud && !(M.strict && n == 128 && p.2)
    let silent := silent.map fun p => Code.bin p.1 ⟨n, p.2, false⟩ a b
    (t.1, if !(t.1 matches .int _) then .stop else
      ([if ["shl", "lshr"].contains o && n < 64 then (match b with | .num i => sure' (i < n) | _ => sure (b64 .lt b (k n))) else .unset, provided "disjoint" (zero (arith "and" n a' b')),
        provided "exact" (if o.endsWith "div" then zero (arith ((o.take 1).toString ++ "rem") n a' b') else same (arith "shl" n y b') a' n)] ++ loud.map (fun p => exact p.1 p.2) ++ silent.drop 1).foldr andThen .unset,
      [silent.headD (if o == "xor" && t.1 == .int 1 && b == k 1 then b64 .eq a (k 0) else y)])

structure Block where
  name : String
  phis : List (String × T × List (String × List String))      -- for each block before, the value
  body : Code
  last : List String
  deriving Inhabited

def targets (l : List String) : List String := (l.zip l.tail).filterMap fun x => if x.1 == "label" then some x.2 else none

/-- The code from a block on.  Blocks with one way in are put where it ends; the others are turns of a loop, chosen by variable 2 + params. -/
def emit (blocks : Names Block) (root : Names Nat) (pc spare : Nat) (leave : Code) (head : List String) : Nat → Block → Code
  | 0, _ => .stop
  | n + 1, b =>
    let go (to : String) : Code := match blocks[to]? with
      | none => .stop
      | some c =>
        let moves := c.phis.flatMap fun (x, t, l) => (List.range' (S.vars.getD x 0) t.slots).zip (value M S t ((l.lookup b.name).getD []))
        seqs (moves.zipIdx.map (fun m => .set (spare + m.2) m.1.2) ++ moves.zipIdx.map (fun m => .set m.1.1 (.get (spare + m.2))) ++
          [(root[to]?).elim (emit blocks root pc spare leave head n c) fun i => .set pc (k i)])
    .seq b.body <| match b.last with
      | ["br", "label", x] => go x
      | ["br", "i1", c, ",", "label", x, ",", "label", y] => .ite (join (value M S (.int 1) [c])) (go x) (go y)
      | "switch" :: t :: v :: "," :: "label" :: d :: "[" :: r =>
        let t := (M.type [t]).1
        (List.range (r.length / 5)).foldr (fun c e => match (r.drop (5 * c)).take 5 with
          | [_, i, ",", "label", x] => .ite (b64 .xor (join (value M S t [v])) (join (value M S t [i]))) e (go x)
          | _ => .stop) (go d)
      | ["ret", "void"] => .seq leave (.ret .unset)
      | "ret" :: r => let v := operand M S r
        andThen (promises M S v.1 head v.2.2) <| match byParts (v.1.parts 0) v.2.2 with
        | p :: q => seqs (q.zipIdx.map (fun y => if y.1.1.bits ≤ 64 ∧ y.2 < 12 then .store 8 (cell (k (3 + y.2))) y.1.2.2 else .stop) ++ if p.1 == .ptr then [.set spare p.2.2, leave, .ret (.get spare)] else [leave, .ret p.2.2])
        | [] => .stop
      | _ => .stop
end

def choose (pc : Nat) (l : Array Code) : Nat → Nat → Nat → Code
  | 0, _, _ => .stop
  | n + 1, lo, hi => if hi ≤ lo + 1 then l.getD lo .stop else
    .ite (b64 .lt (.get pc) (k ((lo + hi) / 2))) (choose pc l n lo ((lo + hi) / 2)) (choose pc l n ((lo + hi) / 2) hi)

def header (named : Names T) (l : List String) : String × T × List (T × String) :=
  let t := type named 9 (toType 99 l.tail)
  (t.2.headD "", t.1, (group t.2.tail.tail).1.map fun p => let q := type named 9 p; (if ((plain 99 q.2).2).length == 1 then q.1 else .other, p.getLastD ""))

def function (M : Module) (text : List (List String × List String)) : String × Func := Id.run do
  let lines := text.map (·.1)
  let (name, _, params) := header M.named (lines.headD [])
  let mut S : Scope := { vars := {}, tests := {}, name }
  let mut next := 2
  let says := M.says.getD name []
  for ((t, x), s) in params.zip says.tail do
    let n := (((s.dropWhile (· != "dereferenceable")).find? (·.isNat)).getD "0").toNat!
    S := { S with vars := S.vars.insert x next, known := if n > 0 then S.known.insert next (n, n, (plain 99 s).1) else S.known }; next := next + t.slots
  let count := next
  let (pc, spare) := (next, next + 4)
  next := next + 5
  let phi (r : List String) := (M.type r).1
  let started := (lines.filter (·.any (·.startsWith "@llvm.lifetime.start"))).map fun l => l.getD (l.length - 2) ""
  for l in lines.tail do
    if let x :: "=" :: o :: r := l then
      let t := if o == "phi" then phi r else (instruction M S spare (o :: r) []).1
      S := { S with vars := S.vars.insert x next, tests := if t.bits ≤ 8 || ["zext", "select"].contains o then S.tests.insert x () else S.tests,
                    places := if o == "ptrtoint" then S.places.insert x (r.tail.takeWhile (· != "to")) else S.places, locals := if o == "alloca" then S.locals.insert x (started.contains x) else S.locals }
      if let ("alloca", [_, ["align", a]]) := (o, (group r).1) then S := { S with known := S.known.insert next ((M.type r).1.size, 0, a.toNat?.getD 1) }
      if let ("getelementptr", [e, ["ptr", p], ["i64", i]]) := (o, (group (r.dropWhile ["inbounds", "nuw"].contains)).1) then if !i.isInt && (M.type e).1.known && (M.type e).1.size % 8 == 0 then
        let q := value M S .ptr [p]
        S := { S with words := S.words.insert next (match q with | .get y :: _ => S.words.getD y q | _ => q) }
      next := next + t.slots
  let mut blocks : Array Block := #[]
  let mut code : Array Code := #[]
  let mut cur : Block := { (default : Block) with name := s!"%{(params.filter fun p => (p.2.drop 1).isNat).length}" }
  let push (code : Array Code) (c : Code) := if c == .unset then code else code.push c
  for (l, notes) in text.tail do
    let (groups, nodes) := notes.partition (·.front == '#')
    let tail := attributes M groups
    match l with
    | [x, ":"] => cur := { cur with name := "%" ++ x }
    | x :: "=" :: "phi" :: r =>
      let t := M.type r
      code := push code (sure' (nodes.isEmpty && (!r.any S.places.contains || (M.views name "ptrtoint").isSome)))
      cur := { cur with phis := cur.phis ++ [(x, t.1, (group t.2).1.map fun e => let g := (group e.tail).1; ((g.getD 1 []).headD "", g.getD 0 []))] }
    | x :: "=" :: r =>
      let (t, c, v) := instruction M S spare r tail
      code := push (push code (exposed M S r)) c ++ (if v.length < t.slots then [Code.stop] else ((List.range' (S.vars.getD x 0) t.slots).zip v).map fun y => .set y.1 y.2)
      code := push (push code (noted M S t (value M S t [x]) nodes)) (if S.locals[x]? == some true then flat ".end" [.get (S.vars.getD x 0)] else .unset)
    | o :: _ =>
      code := push (push code (exposed M S l)) (noted M S .void [] nodes)
      if ["store", "call"].contains o then code := push code (instruction M S spare l tail).2.1
      else blocks := blocks.push { cur with body := seqs code.toList, last := l }; code := #[]; cur := default
    | [] => pure ()
  let ways := blocks.foldl (fun (h : Names Nat) b => (targets b.last).foldl (fun h x => h.insert x (h.getD x 0 + 1)) h) {}
  let roots := blocks.zipIdx.filter (fun b => b.2 == 0 || ways.getD b.1.name 0 > 1) |>.map (·.1)
  let root := roots.zipIdx.foldl (fun (h : Names Nat) b => h.insert b.1.name b.2) {}
  let table := blocks.foldl (fun (h : Names Block) b => h.insert b.name b) {}
  let most := (blocks.map fun b => (b.phis.map (·.2.1.slots)).sum).foldl max 0
  let given := (parameters (lines.headD [])).1.zip (params.zip says.tail)
  let at'' (x : String) := let i := S.vars.getD x 0; [Code.get i, .get (i + 1)]
  let become (x : String) (c : Code) := let i := S.vars.getD x 0; Code.seq (.set i c) (.set (i + 1) (k 0))
  -- what the drivers call is given what it expects
  let expected := if (says.headD []).contains "internal" then [] else given.map fun (_, (t, x), s) => promises M { S with known := {} } t s (value M S t [x])
  -- an argument byval is a copy of its own
  let copies := given.filterMap fun (p, (_, x), _) => match p.dropWhile (· != "byval") with
    | _ :: _ :: r => let t := (M.type r).1
      some (seqs [must' (t.known && (plain 99 (M.type p).2).1 == 8), use M (at'' x) (k t.size) 0, .set spare (flat "fastp_local" [k t.size, k 0, k 3]), flat ".copy" [.get spare, join (at'' x), k t.size], become x (.get spare)])
    | _ => none
  -- The bytes of a guard may be chosen freely: those that are promised, else those of a slice, else the rest of the object; for a prefetch all of it.
  let captures (s : List String) := s.contains "nocapture" || s.contains "captures"      -- such a pointer is not stored or returned
  let guards := if !M.aliases then [] else (given.zip (params.tail ++ [default])).filterMap fun ((_, (_, x), s), y) =>
    let n := ((s.dropWhile (!·.startsWith "dereferenceable")).find? (·.isNat)).elim
      (if y.1 == .int 64 && x.endsWith ".0" && y.2.endsWith ".1" then b64 .mul (.get (S.vars.getD y.2 0)) (k (plain 99 s).1) else k (2 ^ 20)) (k ·.toNat!)
    if s.contains "noalias" then some (.set (S.vars.getD x 0) (flat ".guard'" ((if name.endsWith "prefetch_line\"" then let a := (at'' x).headD .stop; [a, b64 .sub (k 0) (bits a 0 20), k (2 ^ 20)] else at'' x ++ [n]) ++ [k ((s.contains "readonly").toNat + 32 * (captures s).toNat)]))) else if captures s then some undefined else if s.contains "readonly" then some undefined else none
  let locals := !copies.isEmpty || !guards.isEmpty || !S.locals.isEmpty
  let keep (f : Nat → Code) := if locals then seqs ([0, 1, 2].map f) else .unset
  -- the numbers and the room of the local objects are given back
  let leave := andThen (if guards.isEmpty then .unset else flat ".release" [bits (.get (pc + 1)) 32 8]) <| andThen (sure' !(says.getLastD []).contains "noreturn") <| keep fun i => if i > 0 then .store 8 (cell (k i)) (.get (pc + 1 + i)) else flat ".leave" [.get (pc + 1)]
  let copies := must' (params.all (·.1.known)) :: sure' (started.all S.locals.contains && (says.getLastD []).all fun x => harmless.contains x || x == "noreturn") :: expected ++ copies ++ guards |>.filter (· != .unset)
  let turns := roots.map (emit M S table root pc next leave (if (says.headD []).contains "internal" then [] else says.headD []) blocks.size)
  return (name, ⟨count, next + most + 1, seqs [keep fun i => .set (pc + 1 + i) (.load 8 (cell (k i))), seqs copies, .set pc (k 0), .loop (choose pc turns 64 0 turns.size) .unset]⟩)

/-- Cases of a switch are joined to its line. -/
def Ir.lines (text : Ir) : Array (List String) := Id.run do
  let mut lines : Array (List String) := #[]
  let mut inSwitch := false
  for l in text.map (·.2) do
    if inSwitch then lines := lines.modify (lines.size - 1) (· ++ l); inSwitch := l.head? != some "]"
    else if !l.isEmpty then lines := lines.push l; inSwitch := l.head? == some "switch" && l.getLast? == some "["
  return lines

/-- What does not depend on views, strict, junk and aliases -/
structure Front where
  (named : Names T) (address : Names Nat) (sigs : Names (T × List T)) (taken : List String) (says : Names (List (List String))) (sizes : Names Nat) (groups : Names (List String)) (loud : Bool)
  (constants : List (String × List String × T × List String)) (bodies : List (List (List String × List String)))
def Ir.front (text : Ir) : Option Front := Id.run do
  let lines := text.lines
  let layout := (lines.find? (·.take 2 == ["target", "datalayout"])).elim [] fun l => (((l.getLastD "").drop 1).dropEnd 1).toString.splitOn "-"
  unless !layout.contains "E" && (layout.map fun x => (x.splitOn ":").headD "").eraseDups.length == layout.length && layout.head? == some "e" && layout.contains "i64:64" && layout.contains "i128:128" &&
    layout.all (fun x => !["p:", "p0:", "a", "i1:", "i32:"].any (x.startsWith ·) && (!x.startsWith "i8:" || x.startsWith "i8:8") && (!x.startsWith "i16:" || x.startsWith "i16:16")) do return none
  let mut named : Names T := {}
  for _ in [0, 1, 2] do
    for l in lines do if let x :: "=" :: "type" :: r := l then named := named.insert x (type named 9 r).1
  let constants := lines.toList.filterMap fun l => match l with
    | x :: "=" :: r => if x.front == '@' then (let (u, r) := r.span (· != "constant"); if r.isEmpty || !u.all ["private", "internal", "dso_local", "hidden", "unnamed_addr", "local_unnamed_addr"].contains then none else some (x, u, type named 9 r.tail)) else none
    | _ => none
  let nodes := lines.toList.filterMap fun
    | "attributes" :: x :: "=" :: "{" :: r | x :: "=" :: "!" :: "{" :: r => some (x, r)
    | _ => none
  let groups : Names (List String) := .ofList (nodes.map fun x => (x.1, x.2.dropLast))
  -- groups and nodes are defined once, and these and instructions on one line
  unless groups.size == nodes.length && nodes.all (·.2.getLast? == some "}") && lines.all (fun l => !(cut l).1.isEmpty) do return none
  let mut bodies : Array (Array (List String × List String)) := #[]
  let mut inside := false
  for l in lines do
    if l.head? == some "define" then bodies := bodies.push #[cut l]; inside := true
    else if l == ["}"] then inside := false
    else if inside then bodies := bodies.modify (bodies.size - 1) (·.push (cut l))
  let heads := bodies.toList.map fun b => header named (b.getD 0 default).1
  let n := constants.length + 1
  unless n + slots ≤ functions && !lines.any (·.take 2 == ["module", "asm"]) do return none
  let address : Names Nat := .ofList ((constants.map (·.1)).zipIdx.map (fun c => (c.1, (c.2 + 1) * 2 ^ 32)) ++ (heads.map (·.1)).zipIdx.map fun h => (h.1, functions * 2 ^ 32 + h.2 * 2 ^ 44))
  let sigs := heads.foldl (fun (h : Names (T × List T)) x => h.insert x.1 (x.2.1, x.2.2.map (·.1))) {}
  let M : Module := ⟨named, address, sigs, (constants.flatMap (·.2.2.2)).filter sigs.contains |>.eraseDups, fun _ _ => none, false, 0, {}, .ofList (constants.map fun c => (c.1, c.2.2.1.size)), groups,
    lines.contains ["!loud", "=", "!", "{", "}"], false⟩
  -- of a declaration, all words but the types
  let M : Module := { M with says := Std.HashMap.ofList <| (lines.toList.filter fun l : List String => [some "define", some "declare"].contains l.head?).map fun l : List String =>
    let p := parameters l
    ((l.find? (String.front · == '@')).getD "", said l.tail :: p.1.map (fun x => let y := (M.type x).2; if l.head? == some "declare" && said y != y then ["byval", "?"] else said y) ++ [attributes M p.2]) }
  return some ⟨named, address, sigs, M.taken, M.says, M.sizes, groups, M.loud, constants, bodies.toList.map (·.toList)⟩
def Front.module (F : Front) (views : String → String → Option (List Code → Code)) (strict : Bool) (junk : Nat) (aliases : Bool) : Module :=
  ⟨F.named, F.address, F.sigs, F.taken, views, strict, junk, F.says, F.sizes, F.groups, F.loud, aliases⟩
def Front.data (F : Front) (junk : Nat) : List (Nat × List Init) := Id.run do
  let (M, constants, n) := (F.module (fun _ _ => none) false junk false, F.constants, F.constants.length + 1)
  let mut table := #[entry 2 0 0, 0]
  let mut (words, loose) : Array (List Init) × Array Init := (#[], #[])
  for (_, u, t, r) in constants do
    let g := (group r).1
    let al := match g.tail with | [] => t.align | [["align", a]] => a.toNat?.getD 0 | _ => 0
    let c := (M.const 9 t (g.headD [])).filter fun _ => whole t && t.size < 2 ^ 20 && al > 0
    let bytes := laid (if junk == 257 then 256 else 0) T.size (fun x i => if x < 2 ^ 128 then x >>> (8 * i) % 256 else if junk == 257 then 256 else 255)      -- 256: the byte holds nothing
      ((t.parts 0).zip (c.getD [])) 0 (up t.size (if al < 8 then 1 else 8))
    table := table ++ [if al < 8 then entry 3 loose.size (if c.isSome then t.size else 0) else entry 2 (8 * (2 * n + words.size)) (if c.isSome then t.size else 0), min al.log2 7 + if u.any (·.endsWith "unnamed_addr") then 0 else 8]
    let each (l : List Nat) := l.map fun x => if x < 256 then Init.val 1 (.int x) else .pad 1
    if al < 8 then loose := loose ++ each bytes else
      words := words ++ (eights bytes).map fun w => if w.contains 256 then each w else [.val 8 (.int (w.foldr (fun x s => 256 * s + x) 0))]
  return [(8, table.toList.map (fun x => .val 8 (.int x)) ++ words.toList.flatten), (1, loose.toList)]
def Front.funcs (F : Front) (views : String → String → Option (List Code → Code)) (strict : Bool) (junk : Nat) (aliases : Bool) : List (String × Func) := F.bodies.map (function (F.module views strict junk aliases))

/-- The program, with g as the number of its constants among the data; the number of objects in them; their addresses. -/
def read (text : String) (g : Nat) (views : String → String → Option (List Code → Code)) (strict := false) (junk := 0) (aliases := false) : Program × Nat × Names Nat :=
  match if strict && aliases then none else (Ir.of (text.splitOn "\n")).front with
  | some F => let n := F.constants.length + 1; (⟨runtime g n junk aliases ++ F.funcs views strict junk aliases, F.data junk⟩, n, F.address)
  | none => (⟨[], []⟩, 0, {})

end NistP.Small.Llvm
