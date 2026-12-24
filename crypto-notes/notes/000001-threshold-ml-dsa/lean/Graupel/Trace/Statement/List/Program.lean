import Graupel.Trace.Statement.List.LookUps
/-! # The list of calls: mixing, heads, outputs and the whole block

Each definition with no comment copies the one of its name in `Graupel/Statement/Circuit/Program`. -/
namespace Graupel.Trace
namespace Copy
open Function
open Graupel.Proof.Noise (Outputs)
open Graupel.Proof.Noise.Slots (Ct U Slot Ends mid mixerSign)
open Graupel (maskSpot)

/-- The free rows of the seven attempts. -/
def hotRows : List (Fin 3 × Fin 20) := List.ofFn fun k : Fin 7 => (⟨k / 3, by omega⟩, (maskSpot k 0 false).1)
/-- The slots of the five leading mask bits of the attempts 3 g to 3 g + 2. -/
def picks (g : Fin 3) : List Slot := ((List.finRange 7).filter fun k => k.val / 3 = g.val).flatMap fun k =>
  ((List.finRange 12).filter fun i => i.val < 5).map fun i => (0, maskSpot k i false)
/-- One half or minus one half modulo 769, by bit 4 - i of the position. -/
def halves (i : ℕ) : List (ZMod P4) := (List.range 32).map fun a => if a / 2 ^ (4 - i) % 2 = 0 then 385 else 384
def onehot (x : Ct) : Draw Ct := do
  let x ← rescale x 1
  let bits ← mul x (← apply x (.rs 0)) 1
  let group ← each fun g : Fin 3 => do
    let picked ← ptdot bits [(bits, .plain 1 (.spots (picks g)))]
    if g.val = 0 then pure picked else do apply (← apply picked (if g.val = 1 then .z4 else .z2)) (.rs g)
  let y ← loop (fun k y => do add y (← apply y (.rs k))) (← add (← add (group 0) (group 1)) (group 2)) 5
  let image ← each fun i : Fin 4 => apply y (![.rs 5, .rs 6, .made 1, .rs 7] i)
  let c ← each fun i : Fin 5 => do
    let a := ![y, image 0, image 1, image 2, image 3] i
    rescale (← ptdot a [(a, .plain 1 (.rows hotRows (halves i) 0))]
      (.plain 1 (.rows hotRows (List.replicate 32 (385 * y.factor)) 0))) 1
  let a ← mul (c 0) (c 1) 1
  let b ← mul (c 2) (c 3) 1
  mul (← mul a b 1) (c 4) 2
def mix (x y : Ct) : Draw (Ct × Ct) := do
  let shift ← each fun i : Fin 10 => let w := if i.val < 5 then x.wire else y.wire
    put (.shift w (if i.val % 5 = 0 then none else some (.gol (i % 5)))) (if i.val < 5 then x.level else y.level)
      (count x.level (.gol 1) 0) x.e
  let part ← each fun q : Fin 4 => do
    let c ← mixsum x (List.ofFn fun i : Fin 10 =>
      (shift i, .int (mixerSign (q / 2) (i / 5) (.ofNat 10 (i % 5 + 5 * (q % 2)))))) (count x.level (.gol 1) 0)
    if q.val % 2 = 1 then apply c (.gol 5) else pure c
  loop (fun k m => do let image ← apply m.2 (.rs k); let low ← sub m.1 image; pure (← add m.1 image, low))
    (← add (part 0) (part 1), ← add (part 2) (part 3)) 9
def wires (T : Fin 6 → Ct) : Draw (Fin 5 → Ct) := do
  let pair ← each fun i : Fin 3 => add (T (i.castAdd 3)) (T (i.natAdd 3))
  let one ← each fun i => apply (pair i) .z2
  let two ← each fun i => apply (pair i) .z4
  pure ![← add (pair 0) (one 0), ← add (two 0) (pair 1), ← add (one 1) (two 1), ← add (pair 2) (one 2), two 2]
def nonce (t : Fin 5 → Ct) (sign : Fin 4 → Ct) : Draw (Fin 4 → Ct) := do
  let m ← mix (t 0) (t 1)
  let m' ← mix (t 2) (t 3)
  each fun w : Fin 4 => do
    let s := sign w; let pick (m : Ct × Ct) := if w.val % 2 = 0 then m.1 else m.2
    let masked ← rescale (← ptdot s [(s, .plain 4 (.rows (if w.val < 3 then [] else hotRows) [] (gone s.level 1)))]) 1
    mul (← if w.val < 2 then add (pick m) (pick m') else sub (pick m) (pick m')) { masked with factor := s.factor } 2
def toCoefficients (z : Ct) : Draw Ct := do
  let baby ← loop (fun i w => do pure (update w (i + 1) (← apply (w (i + 1 - 2 ^ (i + 1).log2)) (.rs (i + 1).log2))))
    (fun _ => z) 15
  let part ← each fun g : Fin 16 => ptdot z ((List.range 16).map fun b => (baby b, .diagonal g b))
  let half (o : ℕ) := loop (fun i a => do add (← apply a (.rs 4)) (part (.ofNat 16 (o + 6 - i)))) (part (.ofNat 16 (o + 7))) 7
  let a ← half 0
  add a (← apply (← half 8) (.rs 7))
/-- The slots at which `headWeight k n` is not 0, with its values. -/
def headMarks (k : Fin 7) : Fin 4 → List (Slot × ZMod P4) := ![
  List.ofFn fun i : Fin 12 => ((0, maskSpot k i false), -(((P4 + 2 ^ i.val) / 2 ^ (i.val + 1) * (P4 / 2 + 1) : ℕ) : ZMod P4)),
  List.ofFn fun i : Fin 219 => ((0, noiseSpot k (.inr i)),
    if i.val < 40 then 1 else if i.val < 80 then 300 else if i.val < 120 then 90000 else 385727),
  [((0, noiseSpot k (.inl 0)), 17365)], [((0, noiseSpot k (.inl 0)), 31483)]]
def firsts (c : ℕ → Ct) : List ℕ → Draw Ct
  | [] => pure (c 0)
  | [b] => pure (c b)
  | b :: t => do add (c b) (← apply (← firsts c t) (.rs b))
def heads (unit sign : Ct) : Draw (Fin 7 → Ct) := do
  let sums ← loop (fun k c => do pure (update c (k + 1) (← add (c k) (← apply (c k) (.rs k))))) (fun _ => unit) 8
  let all ← firsts sums [8, 6, 4, 3, 1]
  let second ← firsts sums [6, 5, 4, 3, 1, 0]
  let first ← sub all second
  let x := ![← rescale (← mul sign (← apply sign (.rs 0)) 2) 1, ← rescale unit 2, ← mul first first 2, ← mul second second 2]
  each fun k => do
    rescale (← ptdot ⟨0, 7, 1, 4⟩ (List.ofFn fun n => (x n, .plain 4 (.marks (headMarks k n) (256 * ((x n).factor⁻¹ : U)))))) 1
def finish (x : Fin 4 → Ct) (hot : Ct) : Draw Ends := do
  let sbar ← each fun i => do rescale ⟨← put (.sbar i) 8 0 4, 8, 1, 4⟩ 1
  let last ← add (x 3) { (← raise hot) with factor := (x 3).factor }
  let wide ← each fun g : Fin 2 => do
    let b := ![x 1, last] g
    toCoefficients (← add (![x 0, x 2] g) (← ptdot b [(b, .delta)]))
  let under ← each fun g => rescale (wide g) 1
  let u ← each fun k : Fin 7 => if k.val < 6 then mul (wide (.ofNat 2 (k / 3))) (sbar (.ofNat 5 (k % 3))) 1 else
    mulSum [(wide 0, sbar 3), (wide 1, sbar 4)] none 7 ((wide 0).factor * (sbar 3).factor) 4 mid 1
  pure ⟨← each fun g => apply (under g) .ks1, u, under 1⟩
def sample : Draw Outputs := do
  let φ ← inputs
  let table ← each fun i : Fin 6 => do liftTable (.ofNat 2 (i / 3)) (← cellWire (.ofNat 2 (i / 3)) (φ (i.castAdd 2)))
  let pairs ← each fun i : Fin 2 => do signPair (← quarter (φ (i.natAdd 6)))
  let sign := ![(pairs 0).1, (pairs 0).2, (pairs 1).1, (pairs 1).2]
  let hot ← onehot (sign 3)
  let lifted ← each fun w => liftSign (sign w)
  let t ← wires table
  let x ← nonce t lifted
  let h ← heads (t 4) (lifted 3)
  let e ← finish x hot
  pure ⟨fun g => (e.x (.ofNat 2 g)).wire, fun k => (e.u k).wire, fun k => (h k).wire, e.holder.wire⟩
end Copy

/-- The calls of one block, in order. -/
def lines : List Line := (Copy.sample 0 []).2.2.reverse
/-- The wires of the block's outputs. -/
def results : Proof.Noise.Outputs := (Copy.sample 0 []).1
end Graupel.Trace
