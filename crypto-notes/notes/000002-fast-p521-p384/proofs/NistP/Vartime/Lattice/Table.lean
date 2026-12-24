import NistP.Vartime.Recode.Table
/-!
# The lattice reduction as a table of word functions

The functions are cut so that they can be proved.
Nothing here is trusted.
-/
namespace NistP.Vartime.Lattice
open Isa Isa.Word Recode

def choose (m a b : Atom) : B Atom := op (.tern 202) m a b
def isZero (a : Atom) : B Atom := do op .sub (lit 0) (← op .eqz a)
def turnBy (v m : Atom) : B Atom := do op .sub (← op .xor v m) m
def shlBy (v n : Atom) : B Atom := do op .shl v (← op .and n (lit 63))
def window (hi lo up : Atom) : B Atom := do
  op .or (← shlBy hi up) (← op .shr (← op .shr lo (lit 1)) (← op .and (← op .xor up (.c (-1))) (lit 63)))
def limitBy (d : Atom) : B Atom := do op .mul (lit 2) (← choose (← less d (lit 31)) d (lit 31))
def halves (w : Atom) : B (Atom × Atom) := do
  let lo ← op .sar (← op .shl w (lit 32)) (lit 32)
  pure (lo, ← op .sar (← op .sub w lo) (lit 32))
def chain (o c : Isa.Op) (a b : List Atom) : B (List Atom) := do
  let mut k := lit 0
  let mut r := []
  for (x, y) in a.zip b do
    r := r ++ [← op o x y k]
    k ← op c x y k
  pure r

def initFn : Fn := build 2 fun a => do
  let (x, y) := (at' a 0, at' a 1)
  let (sx, sy) := (← op .lzcnt x, ← op .lzcnt y)
  let o ← less sy sx
  let (x', y') := (← shlBy x sx, ← shlBy y sy)
  pure [← choose o y' x', ← choose o x' y', ← choose o (lit (2 ^ 32)) (lit 1), ← choose o (lit 1) (lit (2 ^ 32)),
    ← choose o (← op .sub sx sy) (← op .sub sy sx), ← op .add sx sy]

def coreFn : Fn := build 6 fun a => do
  let (l, g, pl, pg, e, z) := (at' a 0, at' a 1, at' a 2, at' a 3, at' a 4, at' a 5)
  let below ← less l g
  let d ← turnBy (← op .sub l g) below
  let w ← turnBy (← op .sub pl (← shlBy pg e)) below
  let c ← op .lzcnt (← op .or d (lit 1))
  let d' ← shlBy d c
  let o ← less e c
  pure [← choose o g d', ← choose o d' g, ← choose o pg w, ← choose o w pg, ← turnBy (← op .sub e c) o, ← op .add z c]

def stepFn : Fn := build 8 fun a => do
  let live := at' a 0
  let over ← op .xor (← less (← op .add (at' a 6) (at' a 5)) (at' a 7)) (.c (-1))
  let live1 ← op .mux over (lit 0) live
  let r ← muxes live1 (← call 1 (part a 1 6) 6) (part a 1 6)
  muxes live (live1 :: r) (part a 0 7)

def stepsFn : Fn := build 3 fun a => do
  let s ← call 0 (part a 0 2) 6
  let y ← (List.range 64).foldlM (fun y _ => call 2 (y ++ [at' a 2]) 7) (lit 1 :: s)
  pure (part y 3 2)

/-- A word times `k` words, as `m` words. -/
def scaleFn (k m : Nat) : Fn := build (k + 1) fun a => do
  let ps ← (part a 1 k).mapM fun w => do pure (← op .mul (at' a 0) w, ← op .umulh (at' a 0) w)
  chain .adc (.carry 64) ((ps.map (·.1) ++ [lit 0]).take m) (lit 0 :: ps.map (·.2))

def minusFn (k : Nat) : Fn := build (2 * k) fun a => chain .sbb (.borrow 64) (part a 0 k) (part a k k)

def negFn (k : Nat) : Fn := build (k + 1) fun a => do
  chain .sbb (.borrow 64) (← (part a 1 k).mapM (op .xor · (at' a 0))) (List.replicate k (at' a 0))

variable (w h stop rounds : Nat)

def rowFn : Fn := build (2 + 2 * w + 2 * h) fun a => do
  let p ← turnBy (at' a 0) (← op .sar (at' a 0) (lit 63))
  let q ← turnBy (at' a 1) (← op .sar (at' a 1) (lit 63))
  let d ← call 5 ((← call 4 (p :: part a 2 w) (w + 1)) ++ (← call 4 (q :: part a (2 + w) w) (w + 1))) (w + 1)
  let sign ← op .sar (at' d w) (lit 63)
  let x ← call 6 (sign :: part d 0 w) w
  let e ← call 8 ((← call 7 (p :: part a (2 + 2 * w) h) h) ++ (← call 7 (q :: part a (2 + 2 * w + h) h) h)) h
  pure (x ++ (← call 9 (sign :: e) h))

/-- The mask of `b < 2 ^ stop`. -/
def doneFn : Fn := build w fun b => do
  let low := stop / 64
  let first ← if stop % 64 = 0 then pure (at' b low) else op .shr (at' b low) (lit (stop % 64))
  pure [← isZero (← (b.drop (low + 1)).foldlM (op .or · ·) first)]

/-- The three top words of each number, and the places above the stop up to the end of the top word. -/
def topFn : Fn := build (2 * w) fun a => do
  let three (i : Nat) := [at' a i, at' a (i - 1), at' a (i - 2), at' a (w + i), at' a (w + i - 1), at' a (w + i - 2), lit (64 * i + 64 - stop)]
  (List.range' (stop / 64 + 1) (w - 1 - stop / 64)).foldlM (fun top i => do
    let empty ← isZero (← op .or (at' a i) (at' a (w + i)))
    (top.zip (three i)).mapM fun (u, v) => choose empty u v) (three (stop / 64))

def windowsFn : Fn := build 7 fun t => do
  let up ← op .lzcnt (← op .or (at' t 0) (at' t 3))
  let down ← op .sub (at' t 6) up
  pure [← window (at' t 0) (at' t 1) up, ← window (at' t 1) (at' t 2) up, ← window (at' t 3) (at' t 4) up, ← window (at' t 4) (at' t 5) up, down,
    ← limitBy down]

/-- Arguments: a row and the windows. Results: the row with its sign, and the size of its value on the top 127 bits. -/
def wideFn : Fn := build 5 fun a => do
  let (p, q) ← halves (at' a 0)
  let v ← op .add (← op .mul p (at' a 1)) (← op .mul q (at' a 3))
  let add (x y : Atom × Atom) : B (Atom × Atom) := do pure (← op .add x.1 y.1, ← op .adc x.2 y.2 (← op (.carry 64) x.1 y.1))
  let smul (c x : Atom) : B (Atom × Atom) := do let x ← op .shr x (lit 1); pure (← op .mul c x, ← op .smulh c x)
  let t ← add (← add (← op .shl v (lit 63), ← op .or (← op .shr v (lit 1)) (← op .shl (lit 0) (lit 63))) (← smul p (at' a 2))) (← smul q (at' a 4))
  let s ← op .sar t.2 (lit 63)
  pure [← turnBy p s, ← turnBy q s, ← op .xor t.2 s, ← op .xor t.1 s]

def midFn : Fn := build 7 fun a => do
  let r ← call 14 (at' a 0 :: part a 2 4) 4
  let s ← call 14 (at' a 1 :: part a 2 4) 4
  let up ← op .lzcnt (← op .or (← op .or (at' r 2) (at' s 2)) (lit 1))
  pure (part r 0 2 ++ part s 0 2 ++ [up, ← window (at' r 2) (at' r 3) up, ← window (at' s 2) (at' s 3) up,
    ← less (← op .sub up (lit 1)) (at' a 6), ← limitBy (← op .add (← op .sub (at' a 6) up) (lit 1))])

def matrixFn : Fn := build 6 fun a => do
  let row (k : Atom) : B (List Atom) := do
    let (p, q) ← halves k
    pure [← op .add (← op .mul p (at' a 2)) (← op .mul q (at' a 4)), ← op .add (← op .mul p (at' a 3)) (← op .mul q (at' a 5))]
  pure ((← row (at' a 0)) ++ (← row (at' a 1)))

def roundFn : Fn := build (2 * w + 2 * h) fun a => do
  let t ← call 13 (← call 12 (part a 0 (2 * w)) 7) 6
  let r ← call 3 [at' t 0, at' t 2, at' t 5] 2
  let m ← call 15 (r ++ part t 0 5) 9
  let k ← muxes (at' m 7) (← call 3 [at' m 5, at' m 6, at' m 8] 2) [lit 1, lit (2 ^ 32)]
  let x ← call 16 (k ++ part m 0 4) 4
  let u ← call 10 (part x 0 2 ++ a) (w + h)
  let v ← call 10 (part x 2 2 ++ a) (w + h)
  pure (part u 0 w ++ part v 0 w ++ part u w h ++ part v w h)

def turnFn : Fn := build (1 + 2 * w + 2 * h) fun a => do
  let live := at' a 0
  let live1 ← op .mux (at' (← call 11 (part a (1 + w) w) 1) 0) (lit 0) live
  let r ← muxes live1 (← call 17 a.tail (2 * w + 2 * h)) a.tail
  muxes live (live1 :: r) a

def reduceFn : Fn := build (2 * w + 2 * h) fun a => do
  pure (← (List.range rounds).foldlM (fun y _ => call 18 y (1 + 2 * w + 2 * h)) (lit 1 :: a)).tail

def tableOf : Array (String × Option Fn) := #[
  ("init", some initFn), ("core", some coreFn), ("step", some stepFn), ("steps", some stepsFn),
  ("scaleA", some (scaleFn w (w + 1))), ("minusA", some (minusFn (w + 1))), ("negA", some (negFn w)),
  ("scaleS", some (scaleFn h h)), ("minusS", some (minusFn h)), ("negS", some (negFn h)), ("row", some (rowFn w h)),
  ("done", some (doneFn w stop)), ("top", some (topFn w stop)), ("windows", some windowsFn), ("wide", some wideFn), ("mid", some midFn),
  ("matrix", some matrixFn), ("round", some (roundFn w h)), ("turn", some (turnFn w h)), ("reduce", some (reduceFn w h rounds))]

open Lean Elab Command in
/-- `lattice_table N 384` defines the table `N` and its functions as literals. -/
elab "lattice_table " name:ident bits:num : command => do
  liftCoreM (addTable ((← getCurrNamespace) ++ name.getId) (if bits.getNat = 384 then tableOf 6 4 192 10 else tableOf 9 5 261 15))

end NistP.Vartime.Lattice
