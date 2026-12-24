import NistP.Cert.Shell.VtMath
import Isa.Word.Text
/-!
# The recoder as a table of word functions

The functions are cut so that they can be proved.
Nothing here is trusted.
-/
namespace NistP.Vartime.Recode
open Isa Isa.Word

abbrev B := StateM (Nat × Array Stmt)

def emit (s : Stmt) : B (List Atom) :=
  modifyGet fun (n, b) => ((List.range' n s.width).map .n, (n + s.width, b.push s))
def op (o : Isa.Op) (a : Atom) (b : Atom := .c 0) (c : Atom := .c 0) : B Atom := (·.headD (.c 0)) <$> emit (.op o a b c)
def sel (x : Atom) (l : List Atom) : B Atom := (·.headD (.c 0)) <$> emit (.sel x l)
def call (f : Nat) (args : List Atom) (k : Nat) : B (List Atom) := emit (.app f args k)
def lit (n : Nat) : Atom := .c (.ofNat 64 n)
def at' (l : List Atom) (i : Nat) : Atom := l.getD i (.c 0)
def part (l : List Atom) (o n : Nat) : List Atom := (l.drop o).take n
def muxes (c : Atom) (a b : List Atom) : B (List Atom) := (a.zip b).mapM fun (x, y) => op .mux c x y
def less (a b : Atom) : B Atom := do op .sub (lit 0) (← op .ltu a b)
def build (n : Nat) (f : List Atom → B (List Atom)) : Fn :=
  let (outs, _, body) := (f ((List.range n).map .n)).run (n, #[])
  ⟨n, body.toList, outs⟩

/-- A word goes to place `n + skip` of 256, for `n < 128`. -/
def frontFn (skip : Nat) : Fn := build 258 fun a => do
  pure (part a 2 skip ++ (← call 0 (part a 0 2 ++ part a (2 + skip) 128) 128) ++ a.drop (130 + skip))

variable (c : SlotParams)

/-- Arguments: the position, the count, width, mask and tag, and `stride + 1` words of the doubled number. -/
def rowFn : Fn := build (6 + c.stride) fun a => do
  let (p, n, w, msk, tag) := (at' a 0, at' a 1, at' a 2, at' a 3, at' a 4)
  let q ← op .and (← op .shr p (lit 6)) (lit (c.stride - 1))
  let lo ← op .shr (← sel q (part a 5 c.stride)) (← op .and p (lit 63))
  let hi ← op .shl (← op .shl (← sel q (part a 6 c.stride)) (lit 1)) (← op .and (← op .xor p (.c (-1))) (lit 63))
  let v ← op .or lo hi
  let ch ← op .and (← op .xor v (← op .shr v (lit 1))) (lit 0x7fffffff)
  let z ← op .tzcnt ch
  let next ← op .add (← op .add p w) z
  let u ← op .shr v (← op .and z (lit 63))
  let minus ← op .sub (lit 0) (← op (.ext 0 1) (← op .shr u (← op .and w (lit 63))))
  let top ← op .shl (← op .add p z) (lit 48)
  let mid ← op .and (← op .xor (← op .shl u (lit 14)) minus) msk
  let e ← op .or (← op .or top mid) (← op .xor (← op .and minus (lit 0x1000000)) tag)
  let skip ← op (.tern 202) (← less p (lit (64 * c.W - 15))) (← op .add p (lit 31)) (lit (64 * c.W + 16))
  pure [ch, next, ← op .and n (lit 127), e, ← op .add n (lit 1), skip]

/-- 0 if both positions are at the stop, else `live`. -/
def leaveFn : Fn := build 3 fun a => do
  let e ← op .eqz (← op .xor (← op .add (at' a 0) (at' a 1)) (lit (128 * c.W + 32)))
  pure [← op .mux (← op .sub (lit 0) e) (lit 0) (at' a 2)]

def turnFn : Fn := build (268 + 2 * c.stride) fun a => do
  let s := c.stride
  let (live, p, q, n, m) := (at' a 0, at' a 1, at' a 2, at' a 3, at' a 4)
  let (la, lb, x, t) := (part a 5 128, part a 133 128, part a 261 (2 * s + 1), part a (262 + 2 * s) 6)
  let r ← call 4 ([p, n] ++ part t 0 3 ++ part x 0 (s + 1)) 6
  let la1 ← muxes (at' r 0) (← call 0 (at' r 2 :: at' r 3 :: la) 128) la
  let p1 ← op .mux (at' r 0) (at' r 1) (at' r 5)
  let n1 ← op .mux (at' r 0) (at' r 4) n
  let live1 ← op .mux (at' r 0) live (at' (← call 5 [at' r 5, q, live] 1) 0)
  let u ← call 4 ([q, m] ++ part t 3 3 ++ part x s (s + 1)) 6
  let lb1 ← muxes (at' u 0) (← call 0 (at' u 2 :: at' u 3 :: lb) 128) lb
  let q1 ← op .mux (at' u 0) (at' u 1) (at' u 5)
  let m1 ← op .mux (at' u 0) (at' u 4) m
  let live2 ← op .mux (at' u 0) live1 (at' (← call 5 [p1, at' u 5, live1] 1) 0)
  let lb2 ← muxes live1 lb1 lb
  let m2 ← op .mux live1 m1 m
  let q2 ← op .mux live1 q1 q
  let live3 ← op .mux live1 live2 live1
  let la3 ← muxes live la1 la
  let lb3 ← muxes live lb2 lb
  let m3 ← op .mux live m2 m
  let n3 ← op .mux live n1 n
  let q3 ← op .mux live q2 q
  let p3 ← op .mux live p1 p
  pure ([← op .mux live live3 live, p3, q3, n3, m3] ++ la3 ++ lb3)

/-- Arguments: the words of row `t`, the widths and the signs. Results: the doubled number, width, mask and tag. -/
def headFn (t : Nat) : Fn := build (c.W + 4) fun a => do
  let first ← op .shl (at' a 0) (lit 1)
  let rest ← (List.range (c.W + 1)).mapM fun j => do op .or (← op .shr (at' a j) (lit 63)) (← op .shl (at' a (j + 1)) (lit 1))
  let w ← op .and (← if t = 0 then pure (at' a (c.W + 2)) else op .shr (at' a (c.W + 2)) (lit (8 * t))) (lit 255)
  let msk ← op .shl (← op .sub (← op .shl (lit 1) (← op .and (← op .sub w (lit 2)) (lit 63))) (lit 1)) (lit 16)
  let sign ← op .and (← if t = 0 then pure (at' a (c.W + 3)) else op .shr (at' a (c.W + 3)) (lit t)) (lit 1)
  let tag ← op .or (← op .or (← op .shl sign (lit 24)) (lit (t * 2 ^ 32))) (lit (2 ^ 40))
  pure (first :: rest ++ [w, msk, tag])

def windowsFn (turn t u : Nat) : Fn := build (258 + 4 * c.stride) fun a => do
  let s := c.stride
  let ws := part a (256 + 4 * s) 2
  let zeros := List.replicate (s - c.W - 2) (lit 0)
  let h ← call (6 + t) (part a (256 + t * s) (c.W + 2) ++ ws) (c.W + 5)
  let k ← call (6 + u) (part a (256 + u * s) (c.W + 2) ++ ws) (c.W + 5)
  let fixed := part h 0 (c.W + 2) ++ zeros ++ part k 0 (c.W + 2) ++ zeros ++ [lit 0] ++ part h (c.W + 2) 3 ++ part k (c.W + 2) 3
  let start := [lit 1, lit 0, lit 0, lit 1, lit 1] ++ lit 0 :: part a 1 127 ++ lit 0 :: part a 129 127
  let y ← (List.range 126).foldlM (fun y _ => call turn (y ++ fixed) 261) start
  let far := lit 0x7fffffffffffffff
  let la ← call 0 ((← op .and (at' y 3) (lit 127)) :: far :: part y 5 128) 128
  let lb ← call 0 ((← op .and (at' y 4) (lit 127)) :: far :: part y 133 128) 128
  pure (la ++ lb ++ [← op .sub (at' y 3) (lit 1), ← op .sub (at' y 4) (lit 1)])

/-- Arguments: the four places, the last place of the result, the turn, and the lists. Results: the two words, the places, and
where the second word goes. -/
def pickFn (room : Nat) (last : Bool) : Fn := build (6 + 2 * room) fun a => do
  let (i, j, k, l) := (at' a 0, at' a 1, at' a 2, at' a 3)
  let get (v : Atom) : B Atom := do sel (← op .and v (lit (2 * room - 1))) (part a 6 (2 * room))
  let form (w : Atom) : B Atom := if last then do op .or (← op .shr w (lit 48)) (← op .and w (lit 0x3ffff0000)) else pure w
  let (x, y) := (← get i, ← get j)
  let first ← less x y
  let front ← form (← op (.tern 202) first x y)
  let (x, y) := (← get k, ← get l)
  let second ← less x y
  let back ← form (← op (.tern 202) second y x)
  pure [front, back, ← op .sub i first, ← op .add (← op .add j (lit 1)) first, ← op .sub (← op .sub k (lit 1)) second, ← op .add l second,
    ← op .and (← op .sub (at' a 4) (at' a 5)) (lit 255)]

def mturnFn (pick room : Nat) (last : Bool) : Fn := build (263 + 2 * room) fun a => do
  let skip := if last then 0 else 1
  let (out, top, trips, n) := (part a 4 256, at' a (260 + 2 * room), at' a (261 + 2 * room), at' a (262 + 2 * room))
  let due ← op .ltu n trips
  let r ← call pick (part a 0 4 ++ [top, n] ++ part a 260 (2 * room)) 7
  let o2 ← call 1 (at' r 6 :: at' r 1 :: (← call (2 + skip) (n :: at' r 0 :: out) 256)) 256
  let o3 ← muxes due o2 out
  pure ((← muxes due (part r 2 4) (part a 0 4)) ++ o3)

def mergeFn (turn room : Nat) (last : Bool) : Fn := build (258 + 2 * room) fun a => do
  let (x, y) := (at' a (256 + 2 * room), at' a (257 + 2 * room))
  let l ← op .add (lit room) y
  let top ← op .add (← op .sub (← op .add x y) (lit 1)) (lit (if last then 0 else 1))
  let trips ← op .shr (← op .add (← op .add x y) (lit 1)) (lit 1)
  let z ← (List.range 128).foldlM (fun z n => call turn (z ++ (part a 256 (2 * room) ++ [top, trips, lit n])) 260)
    ([lit 1, lit (room + 1), x, l] ++ part a 0 256)
  let out ← if last then pure (part z 4 256) else do
    call 1 ((← op .and (← op .add top (lit 1)) (lit 255)) :: lit 0x7fffffffffffffff :: lit 0 :: part z 5 255) 256
  pure (out ++ [← op .add x y])

def zeros (n : Nat) : List Atom := List.replicate n (lit 0)

def recode2Fn : Fn := build (258 + 4 * c.stride) fun a => do
  call 18 (part a 0 256 ++ (← call 13 (zeros 256 ++ a.drop 256) 258)) 257

def recode4Fn : Fn := build (258 + 4 * c.stride) fun a => do
  let u ← call 14 (zeros 256 ++ a.drop 256) 258
  let p ← call 21 (zeros 256 ++ u) 257
  let v ← call 15 (part u 0 256 ++ a.drop 256) 258
  let q ← call 21 (zeros 256 ++ v) 257
  call 24 (part a 0 256 ++ part p 0 256 ++ part q 0 256 ++ [at' p 256, at' q 256]) 257

def planFn (recode check : Nat) : Fn := build (258 + 4 * c.stride) fun a => do
  let r ← call recode a 257
  let ok ← call check (part r 0 c.most ++ at' r 256 :: a.drop 256) 1
  pure (part r 0 256 ++ [← op .and (at' r 256) (at' ok 0)])

def tableOf : Array (String × Option Fn) := #[
  ("set128", some (Shell.setFn 128)), ("set256", some (Shell.setFn 256)), ("front0", some (frontFn 0)), ("front1", some (frontFn 1)),
  ("row", some (rowFn c)), ("leave", some (leaveFn c)),
  ("head0", some (headFn c 0)), ("head1", some (headFn c 1)), ("head2", some (headFn c 2)), ("head3", some (headFn c 3)),
  ("turn02", some (turnFn c)), ("turn01", some (turnFn c)), ("turn23", some (turnFn c)),
  ("windows02", some (windowsFn c 10 0 2)), ("windows01", some (windowsFn c 11 0 1)), ("windows23", some (windowsFn c 12 2 3)),
  ("pick2", some (pickFn 128 true)), ("mturn2", some (mturnFn 16 128 true)), ("merge2", some (mergeFn 17 128 true)),
  ("pickH", some (pickFn 128 false)), ("mturnH", some (mturnFn 19 128 false)), ("mergeH", some (mergeFn 20 128 false)),
  ("pick4", some (pickFn 256 true)), ("mturn4", some (mturnFn 22 256 true)), ("merge4", some (mergeFn 23 256 true)),
  ("recode2", some (recode2Fn c)), ("recode4", some (recode4Fn c)), ("check2", none), ("check4", none),
  ("plan2", some (planFn c 25 27)), ("plan4", some (planFn c 26 28))]

open Lean Elab Command in
/-- `recode_table N 384` defines the table `N` and its functions as literals. -/
elab "recode_table " name:ident bits:num : command => do
  liftCoreM (addTable ((← getCurrNamespace) ++ name.getId) (tableOf (if bits.getNat = 384 then slots384 else slots521)))

end NistP.Vartime.Recode
