import Graupel.Trace.Statement.List.Calls
import Graupel.Trace.Statement.List.Tables
/-! # The list of calls: residues, look-ups, lifts and signs

Each definition copies the one of its name in `Graupel/Statement/Circuit/LookUps`. -/
namespace Graupel.Trace.Copy
open Function
open Graupel.Proof.Noise.Slots (Ct U Scheme odd767 all384 lifts rk mid)

def seedSum (k : Fin 48 → ℕ) (i : Fin 8) : Draw Ct := do
  let inner ← each fun g : Fin 8 => ptdot ⟨0, 29, 1, 1⟩ (List.ofFn fun b => (⟨k b, 29, 1, 1⟩, .stream i g b))
  let y ← loop (fun i y => do add (← apply y (.dealt 2)) (inner (.ofNat 8 (6 - i)))) (inner 7) 7
  absorb y i
def seedTrace (k : Fin 48 → ℕ) (i : Fin 8) : Draw Ct := do
  let y ← seedSum k i
  let image ← apply y .frob
  rescale (← add y image) 1
def inputs : Draw (Fin 8 → Ct) := do
  let k ← each fun b => put (.seed b) 29 0 1
  each (seedTrace k)
def powers (w : ℕ → Ct) : List (ℕ × ℕ × ℕ × ℕ) → Draw (ℕ → Ct)
  | [] => pure w
  | (e, a, b, l) :: t => do powers (update w e (← mulSum [(w a, w b)] none l ((w a).factor * (w b).factor) 1 rk 1)) t
def piece (p : Scheme) (c : ℕ → ZP) (w : ℕ → Ct) (j l : ℕ) (f : U) : Draw Ct := do
  let babies := (List.range' 1 (p.b - 1)).filter fun r => !p.odd || r % 2 == 1
  let job (i : ℕ) (g : U) := let n := 8 * p.b * j + p.b * i
    lincomb (babies.map fun r => (w r, ((c (n + r)).val : ZMod P4))) (c n).val l g 1 1
  let leaves ← each fun i : Fin 7 => job (i + 1) (f * gone l 1 / (w (p.b * (i + 1))).factor)
  mulSum (List.ofFn fun i : Fin 7 => (leaves i, w (p.b * (i + 1)))) (← job 0 (f * gone l 1)) l (f * gone l 1) 1 rk 1
def lookUp (p : Scheme) (c : ℕ → ZP) (x : Ct) : Draw Ct := do
  let w ← powers (fun _ => x) p.recipes
  let s := 8 * p.b; let top := gone 19 1; let rest := top / (w (4 * s)).factor * gone 20 1
  let q ← each fun j : Fin 3 => piece p c w (j + 1) 21 (top / (w (s * (j + 1))).factor)
  let q5 ← piece p c w 5 21 (rest / (w s).factor)
  let q4 ← piece p c w 4 21 rest
  let q4 ← if p.odd then pure q4 else lincomb [(q4, 1), (w (2 * s), (c (6 * s)).val)] 0 20 rest 1 1
  let r ← mulSum [(q5, w s)] q4 20 rest 1 rk 1
  mulSum [(q 0, w s), (q 1, w (2 * s)), (q 2, w (3 * s)), (r, w (4 * s))] (← piece p c w 0 20 top) 19 top 1 rk 1
def cellWire (t : Fin 2) : Ct → Draw Ct := lookUp odd767 fun e => if e % 2 = 1 then ((cellList t).getD (e / 2) 0 : ℕ) else 0
def quarter (x : Ct) : Draw Ct := do lookUp all384 (fun e => (signList.getD e 0 : ℕ)) (← mul x x 1 rk)
def liftTable (t : Fin 2) (y : Ct) : Draw Ct := do
  let y ← widen y
  let z ← mul y y 0
  let zz ← mul z z 0
  let last ← mul y (← lincomb [(z, 1)] (-225) z.level z.factor 4 4) 2
  let leaf ← each fun i : Fin 7 => let a : ZMod P4 := (i + 1) ^ 2; let b : ZMod P4 := (14 - i) ^ 2
    do rescale (← lincomb [(zz, 1), (z, -(a + b))] (a * b) z.level zz.factor 4 4) 2
  let z2 ← rescale zz 2
  let z1 ← rescale z 2
  let node (i : ℕ) := if h : i < 7 then leaf ⟨i, h⟩ else last
  let four ← each fun i : Fin 4 => mul (node (2 * i)) (node (2 * i + 1)) 1
  let z3 ← mul z2 z1 1
  let z4 ← mul z2 z2 1
  let n0 ← mul (four 0) (four 1) 2
  let n1 ← mul (four 2) (four 3) 2
  let high ← each fun i : Fin 4 => mul z4 (![z1, z2, z3, z4] i) 2
  let base := [z1, z2, ← rescale z3 2, ← rescale z4 2, high 0, high 1, high 2]
  let wf := n0.factor * n1.factor / gone 13 1; let stop := gone 10 1; let wd := wf / gone 12 2
  let inner := stop / (wd * wd)
  let part ← each fun i : Fin 4 => do
    let d := if i.val < 2 then 3 else 1
    let f := ![stop, stop / wd, inner, inner / wf] i * gone 13 d
    let c (n : ℕ) : ZMod P4 := (lifts t i).getD n 0
    let upper ← lincomb (base.zip ((List.range' 9 7).map c)) (c 8) 13 (f / (high 3).factor) 4 (4 - i)
    let lower ← lincomb (base.zip ((List.range' 1 7).map c)) (c 0) 13 f 4 (4 - i)
    mulSum [(upper, high 3)] lower 13 f 4 mid d
  let w ← mul n0 n1 1
  let w2 ← mul w w 2
  let w1 ← rescale w 2
  let both ← mulSum [(w, part 3), (y, part 2)] none 12 inner 4 mid 2
  mulSum [(w2, both), (w1, part 1), (y, part 0)] none 10 stop 4 mid 1
def cosetProduct (c : Ct) : Draw Ct := do
  let one ← apply c .z2
  let two ← apply c .z4
  let first ← mul c one 1
  mul first (← rescale (← lincomb [(two, 1)] 0 c.level (gone c.level 2 / first.factor) 1 1) 1) 1
def liftSign (x : Ct) : Draw Ct := do
  let e ← widen x
  let e2 ← mul e e 0
  let e3 ← mul e2 e 0
  let e4 ← mul e2 e2 2
  let a ← rescale (← lincomb [(e, 35), (e3, -35)] 0 e.level 1 4 4) 2
  let b ← rescale (← lincomb [(e, 21), (e3, -5)] 0 e.level 1 4 4) 2
  let rest ← lincomb [(a, 1)] 0 (e.level - 2) (e4.factor * b.factor) 4 4
  let c ← mulSum [(e4, b)] rest (e.level - 2) (e4.factor * b.factor) 4 mid 2
  pure { c with factor := c.factor * unitOf 16 }
def signPair (u : Ct) : Draw (Ct × Ct) := do
  let u2 ← mul u u 1
  let odd ← rescale (← lincomb [(u, 354)] 0 u.level (gone u.level 1) 1 1) 1
  let rest ← lincomb [(u, 416)] 0 u2.level u2.factor 1 1
  let first ← mulSum [(u2, odd)] rest u2.level u2.factor 1 mid 1
  pure (← cosetProduct first, ← cosetProduct (← truncate u2 first.level))
end Graupel.Trace.Copy
