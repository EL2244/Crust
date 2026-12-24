import BlakeMatrices.Spec
import BlakeMatrices.DumpBlock
/-! Symbolic generator of the rows and the checker that compares it with the circuit's matrices (proof device; not part of the statements). -/
namespace GeneratorSemantics
open Bits
inductive E | zero | var (q : Nat) | bc (y : Nat) | xor (a b : E) | ror (a : E) (n : Nat) | msk (a : E) (c : Nat) | shl (a : E)
def sym : E → Nat → Nat
  | .zero, _ => 0
  | .var q, i => 1 <<< ((32 * (q % 2) + i) * 256 + (q / 2) % 256)
  | .bc y, _ => 1 <<< (y % 16384)
  | .xor a b, i => sym a i ^^^ sym b i
  | .ror a n, i => sym a ((n % 32 + i) % 32)
  | .msk a c, i => if c.testBit i then sym a i else 0
  | .shl a, i => if i = 0 then 0 else sym a (i - 1)
def P (q : Nat) : E := if q < 312 then .var q else if q % 6 = 5 then
    .xor (.var (368 + ((q - 312) / 6 + 2) % 4)) (.var (316 + 5 * (((q - 312) / 6 + 2) % 4))) else .var (q - (q - 312) / 6)
abbrev R := E × E × E
def rdE (s : List E) (i : Nat) : E := s.getD i .zero
def addR (s y o : E) : R := (.msk (.xor o y) 0x7fffffff, .msk (.xor o s) 0x7fffffff,
  .xor (.msk (.xor (.xor s y) o) 0x7fffffff) (.ror (.xor (.xor s y) o) 1))
structure St where (a b c d x r1 r2 : Nat)
def stepS (q : Nat) (s : List E) (t : St) : List E :=
  let s := s.set t.a (P (q+1))
  let s := s.set t.d (.ror (.xor (rdE s t.d) (rdE s t.a)) t.r1)
  let s := s.set t.c (P (q+2))
  s.set t.b (.ror (.xor (rdE s t.b) (rdE s t.c)) t.r2)
def stepR (q : Nat) (s m : List E) (t : St) : List R :=
  let a := rdE s t.a; let b := rdE s t.b; let x := rdE m t.x
  let s := s.set t.a (P (q+1))
  let s := s.set t.d (.ror (.xor (rdE s t.d) (rdE s t.a)) t.r1)
  [(.xor a x, .xor b x, .xor (P q) x), addR (.xor (.xor a b) x) (.shl (P q)) (P (q+1)), addR (rdE s t.c) (rdE s t.d) (P (q+2))]
def runS : List St → Nat → List E → List E
  | [], _, s => s
  | t :: l, q, s => runS l (q+3) (stepS q s t)
def runR (m : List E) : List St → Nat → List E → List R
  | [], _, _ => []
  | t :: l, q, s => stepR q s m t ++ runR m l (q+3) (stepS q s t)
def tab : List St := [⟨0,4,8,12,0,16,12⟩,⟨0,4,8,12,1,8,7⟩,⟨1,5,9,13,2,16,12⟩,⟨1,5,9,13,3,8,7⟩,⟨2,6,10,14,4,16,12⟩,⟨2,6,10,14,5,8,7⟩,⟨3,7,11,15,6,16,12⟩,⟨3,7,11,15,7,8,7⟩,
  ⟨0,5,10,15,8,16,12⟩,⟨0,5,10,15,9,8,7⟩,⟨1,6,11,12,10,16,12⟩,⟨1,6,11,12,11,8,7⟩,⟨2,7,8,13,12,16,12⟩,⟨2,7,8,13,13,8,7⟩,⟨3,4,9,14,14,16,12⟩,⟨3,4,9,14,15,8,7⟩]
def permE (m : List E) : List E := BlakeCompression.wordOrder.map (rdE m)
def allS : Nat → Nat → List E → List E
  | 0, _, s => s
  | n+1, q, s => allS n (q+48) (runS tab q s)
def allR : Nat → Nat → List E → List E → List R
  | 0, _, _, _ => []
  | n+1, q, s, m => runR m tab q s ++ allR n (q+48) (runS tab q s) (permE m)
def one : E := .bc (56*256+167)
def s0 : List E := [.var 352,.var 353,.var 354,.var 355,.var 356,.var 357,.var 358,.var 359,
  .msk one 0x6A09E667, .msk one 0xBB67AE85, .msk one 0x3C6EF372, .msk one 0xA54FF53A, .var 332, .var 333, .msk (.var 334) 0xff, .msk (.var 335) 0xff]
def m0 : List E := (List.range' 336 16).map .var
def mainR : List R := allR 7 0 s0 m0
def outR : List R := (List.range 8).map fun i => (.zero, .zero, .xor (.var (368+i)) (.xor (rdE (allS 7 0 s0) i) (rdE (allS 7 0 s0) (i+8))))
def bs : List Nat → Nat
  | [] => 0
  | y :: l => (1 <<< y) ^^^ bs l
def ix (j i : Nat) : Nat := i * 256 + j
def child (j : Nat) : Nat := if j < 4 then 176 + j else 164 + j
def tailR (j i : Nat) : List Nat × List Nat × List Nat :=
  if j < 180 then ([ix 167 (57 + (j-168)/2)], [ix (180 + j % 4) i, ix (child (j-168)) i], [])
  else if j = 184 then ([ix 188 i, ix 190 i], [ix 189 i, ix 190 i], [ix 190 i, if i < 63 then ix 190 (i+1) else ix 191 0])
  else if j = 185 then ([], [], if i = 0 then [] else if i = 1 then [ix 190 0, ix 191 1] else [ix 191 i])
  else if j = 186 then ([ix 188 i], [ix 189 i], [ix 192 i])
  else ([], [], [])
def ok (l : List Nat) (n : Nat) : Bool := l.all (· < 16384) && Nat.beq (bs l) n
def okE (q : Nat) (r : R) : Bool := (List.range 32).all fun i =>
  ok (row Dump.A (q/2) (32*(q%2)+i)) (sym r.1 i) && ok (row Dump.B (q/2) (32*(q%2)+i)) (sym r.2.1 i) && ok (row Dump.C (q/2) (32*(q%2)+i)) (sym r.2.2 i)
def zR : R := (.zero,.zero,.zero)
def chkMain (q0 n : Nat) : Bool := (List.range' q0 n).all fun q => okE q (mainR.getD q zR)
def chkOut : Bool := (List.range 8).all fun i => okE (360+i) (outR.getD i zR)
def okL (l l' : List Nat) : Bool := ok l (bs l') && l'.all (· < 16384)
def chkTail (j0 n : Nat) : Bool := (List.range' j0 n).all fun j => (List.range 64).all fun i =>
  okL (row Dump.A j i) (tailR j i).1 && okL (row Dump.B j i) (tailR j i).2.1 && okL (row Dump.C j i) (tailR j i).2.2
end GeneratorSemantics
