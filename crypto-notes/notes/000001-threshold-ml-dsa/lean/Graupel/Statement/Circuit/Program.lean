import Graupel.Statement.Circuit.Follows
import Graupel.Statement.Circuit.LookUps
/-! # Graupel's circuit: mixing, heads, outputs and the whole block

This is the second part of the program of a block, down to level 6. It forms the one-hot vectors of the masks' cells,
mixes the four arrays and multiplies them by the arrays of signs, forms the heads, moves the nonces from slots to
coefficients, and multiplies them by the key rows. `program` is the list of all steps and `outputs` names the wires of
the results. The last stage, which forms strands and joins the heads at level 6, is not part of the list: it stands in
`ctL` and `ctB`.

The program is a transcription of the reference code, and no proof shows that the code runs it. The claims of
`Graupel.Trace` give it as a list of calls, which a test in code/graupel/fhe/src/circuit/listed.rs replays beside the reference code. -/
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Function Graupel.Proof.Rows
open Graupel (maskSpot)

/-- The slot lies on the free row of attempt `k`, which holds its one-hot vector. -/
def OnRow (k : Fin 7) (s : Slot) : Prop := s.1.val = k.val / 3 ∧ s.2.1 = (maskSpot k 0 false).1
open Classical in
/-- The one-hot vectors of all seven attempts, modulo 769, from the array sign₃ at level 14. It multiplies neighbouring
signs, keeps the five leading mask bits of each attempt as signs e, moves them to the attempt's free row and spreads
each over 32 positions. The product of five factors (1 + e) / 2 or (1 - e) / 2 is then a known unit at the position of
the cell and 0 elsewhere, at level 7. -/
def onehot (x : Ct) : Build Ct := do
  let x ← rescale x 1
  let bits ← mul x (← apply x (.rs 0)) 1
  let group ← each fun g : Fin 3 => do
    let picked ← ptdot bits [(bits, plain 1 fun s =>
      if s.1 = 0 ∧ ∃ k : Fin 7, k.val / 3 = g ∧ ∃ i : Fin 12, i.val < 5 ∧ maskSpot k i false = s.2 then 1 else 0)]
    if g.val = 0 then pure picked else do apply (← apply picked (if g.val = 1 then .z4 else .z2)) (.rs g)
  let y ← loop (fun k y => do add y (← apply y (.rs k))) (← add (← add (group 0) (group 1)) (group 2)) 5
  let image ← each fun i : Fin 4 => apply y (![.rs 5, .rs 6, .made 1, .rs 7] i)
  let inside (s : Slot) (v : ZMod P4) := if s.2.2.val < 32 ∧ ∃ k, OnRow k s then v else 0
  let c ← each fun i : Fin 5 => do
    let a := ![y, image 0, image 1, image 2, image 3] i
    rescale (← ptdot a [(a, plain 1 fun s => inside s (if s.2.2.val / 2 ^ (4 - i.val) % 2 = 0 then 385 else 384))]
      (plain 1 fun s => inside s (385 * y.factor))) 1
  let a ← mul (c 0) (c 1) 1
  let b ← mul (c 2) (c 3) 1
  mul (← mul a b 1) (c 4) 2

/-- The sign with which row shift `z` of input `source` enters output `target` in the first stage of the mixing. -/
def mixerSign (target source : ℕ) (z : Fin 10) : ℤ :=
  if target = 0 then (if source = 0 then golay0 z else golay1 z) else if source = 0 then -golay1 (-z) else golay0 (-z)
/-- The mixing of two arrays. The first stage adds row shifts of both arrays with the signs of the complementary pair, and
it divides by the special primes once for each sum of ten shifts. The shifts by five to nine rows are formed as shifts
by zero to four rows, whose sum is then shifted by five. Nine butterfly stages follow. -/
def mix (x y : Ct) : Build (Ct × Ct) := do
  let shift ← each fun i : Fin 10 => let w := if i.val < 5 then x.wire else y.wire
    emit (if i.val % 5 = 0 then .extend w else .image w (.gol (i % 5)))
  let part ← each fun q : Fin 4 => do
    let w ← combine (List.ofFn fun i : Fin 10 =>
      (shift i, fun _ => (mixerSign (q / 2) (i / 5) (.ofNat 10 (i % 5 + 5 * (q % 2))) : RingSk))) 0
    let c ← down { x with wire := w } 0
    if q.val % 2 = 1 then apply c (.gol 5) else pure c
  loop (fun k m => do let image ← apply m.2 (.rs k); let low ← sub m.1 image; pure (← add m.1 image, low))
    (← add (part 0) (part 1), ← add (part 2) (part 3)) 9
/-- From the six lifted step maps, the four inputs W₀ + W₁, W₂ + W₃, W₄ + W₅ and W₆ + W₇ of the mixing and the array W₈,
on the slot rows with z = 0. -/
def wires (T : Fin 6 → Ct) : Build (Fin 5 → Ct) := do
  let pair ← each fun i : Fin 3 => add (T (i.castAdd 3)) (T (i.natAdd 3))
  let one ← each fun i => apply (pair i) .z2
  let two ← each fun i => apply (pair i) .z4
  pure ![← add (pair 0) (one 0), ← add (two 0) (pair 1), ← add (one 1) (two 1), ← add (pair 2) (one 2), two 2]
/-- Array `w` is kept at the slot `s`. The last array is cleared on the free rows. -/
def Used (w : Fin 4) (s : Slot) : Prop := w.val < 3 ∨ ∀ k, ¬ OnRow k s
open Classical in
/-- The four mixed arrays: two runs of `mix`, the tenth butterfly stage and the product of each array with its sign. A
product with a plaintext first lowers each sign by one level and clears the free rows of the last one. -/
def nonce (t : Fin 5 → Ct) (sign : Fin 4 → Ct) : Build (Fin 4 → Ct) := do
  let m ← mix (t 0) (t 1)
  let m' ← mix (t 2) (t 3)
  each fun w : Fin 4 => do
    let s := sign w; let pick (m : Ct × Ct) := if w.val % 2 = 0 then m.1 else m.2
    let masked ← rescale (← ptdot s [(s, plain 4 fun z => if Used w z then gone s.level 1 else 0)]) 1
    mul (← if w.val < 2 then add (pick m) (pick m') else sub (pick m) (pick m')) { masked with factor := s.factor } 2

/-- The exponent of giant step `g` modulo 512: 5 ^ (16 (g mod 8)), negated from g = 8 on. -/
def giant (g : ℕ) : ℕ := 5 ^ (16 * (g % 8)) * (if 8 ≤ g then 511 else 1) % 512
/-- The constant for giant step `g` and baby step `b` of the map from slots to coefficients. It has the same values on all
slot rows, and `giant g ^ 127` is the inverse of `giant g` modulo 512. -/
def diagonal (g b : ℕ) : Const := fun E => E.C.equal fun a => point (slotExponent a * (giant g ^ 127 % 512) * rotate a b)
/-- Sends the value at position a of each slot row to the coefficient of X ^ a. It forms the rotations by 0 to 15
positions and 16 sums of them with diagonals. It joins the sums by Horner's rule in two halves, and it adds the image
of the second half under X ↦ X ^ 511 to the first. It drops no level. -/
def toCoefficients (z : Ct) : Build Ct := do
  let baby ← loop (fun i w => do pure (update w (i + 1) (← apply (w (i + 1 - 2 ^ (i + 1).log2)) (.rs (i + 1).log2))))
    (fun _ => z) 15
  let part ← each fun g : Fin 16 => ptdot z ((List.range 16).map fun b => (baby b, diagonal g b))
  let half (o : ℕ) := loop (fun i a => do add (← apply a (.rs 4)) (part (.ofNat 16 (o + 6 - i)))) (part (.ofNat 16 (o + 7))) 7
  let a ← half 0
  add a (← apply (← half 8) (.rs 7))

/-- The weight at slot `s` of term `n` in the head of attempt `k`, which is 0 off the rows with z = 0. The four terms are
the products of neighbouring signs, the smoothing values and the two squares. Such a product is 1 less twice a mask
bit, so its weight is minus half of the bit's weight modulo 769 ^ 4. -/
def headWeight (k : Fin 7) (n : Fin 4) (s : Slot) : ZMod P4 := if s.1 ≠ 0 then 0 else ![
  ∑ i : Fin 12, if maskSpot k i false = s.2 then -(((P4 + 2 ^ i.val) / 2 ^ (i.val + 1) * (P4 / 2 + 1) : ℕ) : ZMod P4) else 0,
  ∑ i : Fin 219, if noiseSpot k (.inr i) = s.2 then
    (if i.val < 40 then 1 else if i.val < 80 then 300 else if i.val < 120 then 90000 else 385727) else 0,
  if noiseSpot k (.inl 0) = s.2 then 17365 else 0, if noiseSpot k (.inl 0) = s.2 then 31483 else 0] n
/-- The sum of the first n values from a position on, where n is the sum of 2 ^ b over the list, which falls and is not
empty. `c b` holds sums of 2 ^ b values. After the 256 values of a slot row the sum goes on ten rows further. -/
def firsts (c : ℕ → Ct) : List ℕ → Build Ct
  | [] => pure (c 0)
  | [b] => pure (c b)
  | b :: t => do add (c b) (← apply (← firsts c t) (.rs b))
/-- The heads of the seven attempts, from W₈ and the lifted array sign₃. It forms the sums of 346 and of 123 values, the
squares of U₁ and U₂ and the products of neighbouring signs. Each head is a sum with plaintext weights at level 7,
which then drops one level. Its terms stay in their slots, times 256, and the weights of the read-out add them. -/
def heads (unit sign : Ct) : Build (Fin 7 → Ct) := do
  let sums ← loop (fun k c => do pure (update c (k + 1) (← add (c k) (← apply (c k) (.rs k))))) (fun _ => unit) 8
  let all ← firsts sums [8, 6, 4, 3, 1]
  let second ← firsts sums [6, 5, 4, 3, 1, 0]
  let first ← sub all second
  let x := ![← rescale (← mul sign (← apply sign (.rs 0)) 2) 1, ← rescale unit 2, ← mul first first 2, ← mul second second 2]
  each fun k => do
    rescale (← ptdot ⟨0, 7, 1, 4⟩ (List.ofFn fun n => (x n, plain 4 fun s => headWeight k n s * (256 * ((x n).factor⁻¹ : U))))) 1

/-- The records of the two ciphertexts of the nonces under ok, of u for each attempt, and of the ciphertext that holds the
one-hot vectors. -/
structure Ends where (x : Fin 2 → Ct) (u : Fin 7 → Ct) (holder : Ct)
/-- The outputs on the nonces. The one-hot vectors join the last array at the scale π ^ 3, arrays 0 and 1 and arrays 2 and
3 join as x + √-7 x', and both results move to coefficients. Products with the key rows give 40 u, and a switch to ok
gives the two ciphertexts of the nonces. -/
def finish (x : Fin 4 → Ct) (hot : Ct) : Build Ends := do
  let sbar ← each fun i => do rescale ⟨← emit (.sbar i), 8, 1, 4⟩ 1
  let last ← add (x 3) { (← raise hot) with factor := (x 3).factor }
  let wide ← each fun g : Fin 2 => do
    let b := ![x 1, last] g
    toCoefficients (← add (![x 0, x 2] g) (← ptdot b [(b, fun _ => ∑ i ∈ .range 6, (-1) ^ i * RingSk.ofOk RingOk.zeta7 ^ 3 ^ i)]))
  let under ← each fun g => rescale (wide g) 1
  let u ← each fun k : Fin 7 => if k.val < 6 then mul (wide (.ofNat 2 (k / 3))) (sbar (.ofNat 5 (k % 3))) 1 else
    mulSum [(wide 0, sbar 3), (wide 1, sbar 4)] none 7 ((wide 0).factor * (sbar 3).factor) 4 mid 1
  pure ⟨← each fun g => apply (under g) .ks1, u, under 1⟩
/-- The whole block, with the wires of its outputs. -/
def sample : Build Outputs := do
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
/-- The steps of a block, for a choice of constants and the block's streams. -/
def program (C : Short) (α : Streams) : Program := (sample 0).2.map (·.step ⟨C, α⟩)
/-- The wires of the outputs, which are the same for all constants and streams. -/
def outputs : Outputs := (sample 0).1
end Graupel.Proof.Noise.Slots
