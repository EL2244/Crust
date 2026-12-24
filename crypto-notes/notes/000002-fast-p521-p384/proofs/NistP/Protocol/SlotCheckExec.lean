import NistP.Protocol.StepsExec

/-!
# The check of a list of steps, on 64-bit words

The digits of each table are added into signed 64-bit slots, one for 32 positions; a carry chain
compares the slots with the 32-bit halves of the scalar. This is a transcription by hand of the
design. Arithmetic wraps modulo `2^64`, and a variable shift takes its count modulo 64.
This file needs no library beyond Lean's core; `SlotCheck.lean` proves that it implies `checkSteps`.
-/
namespace NistP.Vartime

abbrev Word := BitVec 64

/-- The constants of a curve: words of a scalar, bit length of `n`, room for steps, slots of a table,
and the distance in words between the scalars. -/
structure SlotParams where
  W : Nat
  bits : Nat
  most : Nat
  slots : Nat
  stride : Nat

/-- All ones or zero. -/
def mask (b : Bool) : Word := if b then BitVec.allOnes 64 else 0

/-- Byte `t` of `widths`: the digits of table `t` are below `2^(width - 1)`. -/
def widthOf (widths : Word) (t : Nat) : Word := widths >>> (t <<< 3) &&& 255

structure SlotState where
  bad : Word
  last : Word
  total : Nat → Word

variable (c : SlotParams)

/-- One step word: tests, and the digit into its slot. -/
def slotStep (widths signs : Word) (s : SlotState) (w : Word) : SlotState :=
  let p := w &&& 0xffff
  let digit := w >>> 15 &&& 510 ||| 1
  let t := (w >>> 32 &&& 3).toNat
  let minus := mask ((w >>> 24 ^^^ signs >>> t).getLsbD 0)
  let j := t * c.slots + (p.toNat >>> 5 &&& (c.slots - 1))
  { bad := s.bad ||| w &&& ~~~0x301ffffff ||| mask (p.ult s.last) |||
      digit >>> ((widthOf widths t - 1).toNat % 64)
    last := p
    total := fun i =>
      if i = j then s.total i + ((digit <<< (p &&& 31).toNat ^^^ minus) - minus) else s.total i }

/-- Half number `j` of the scalar of table `t`. -/
def halfWord (k : Nat → Word) (t j : Nat) : Word :=
  if 2 * c.W ≤ j then 0
  else if j % 2 = 1 then k (t * c.stride + j / 2) >>> 32 else k (t * c.stride + j / 2) &&& 0xffffffff

/-- The carry chain over `len` slots from slot `j` on; zero if slots and halves agree. -/
def carryChain (total part : Nat → Word) : (len j : Nat) → (carry : Word) → Word
  | 0, _, carry => carry
  | len + 1, j, carry =>
    let x := total j - part j + carry
    x &&& 0xffffffff ||| carryChain total part len (j + 1) (x.sshiftRight 32)

/-- The number of slots that are compared. -/
def SlotParams.used : Nat := max (c.bits / 32 + 1) (2 * c.W)

/-- The check. `steps` is the array of step words, `k` the array of the scalars' words, `rows` the
tables whose sums are compared; bit `t` of `signs` says that the scalar of table `t` is negative. -/
def slotCheck (rows : List Nat) (steps : List Word) (count : Word) (k : Nat → Word)
    (widths signs : Word) : Bool :=
  let s := (steps.take (min count.toNat c.most)).foldl (slotStep c widths signs)
    ⟨mask (count == 0) ||| mask ((BitVec.ofNat 64 c.most).ult count), 0, fun _ => 0⟩
  let wrong := rows.foldl
    (fun a t => a ||| carryChain (fun j => s.total (t * c.slots + j)) (halfWord c k t) c.used 0 0)
    (s.bad ||| mask ((BitVec.ofNat 64 c.bits).ult s.last))
  wrong == 0

/-- The number held in `len` words from place `o` on, least significant first. -/
def wordsValue (k : Nat → Word) : (len o : Nat) → Nat
  | 0, _ => 0
  | len + 1, o => (k o).toNat + 2 ^ 64 * wordsValue k len (o + 1)

def slots384 : SlotParams := ⟨6, 384, 120, 16, 8⟩
def slots521 : SlotParams := ⟨9, 521, 176, 32, 16⟩

/-! `13 P₀ - 6 P₂` passes; a pair of steps that cancel in table 1, which has the width 1, does not. -/
#guard slotCheck slots384 [0, 2] [0x0, 0x201010001, 0x10002] 3
  (fun i => if i = 0 then 13 else if i = 16 then 6 else 0) 0x01030103 4
#guard !slotCheck slots384 [0, 2] [0x0, 0x100000000, 0x101000000, 0x201010001, 0x10002] 5
  (fun i => if i = 0 then 13 else if i = 16 then 6 else 0) 0x01030103 4

end NistP.Vartime
