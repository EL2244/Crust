import Glaze.Lasting.Copies.Statement

/-! # A small core on digits, at 17 of 25, for plays of game L

The party has the number 0 among 25. Its store holds 31 digits of 11 bits for each partner. A part names its kind by its
residue modulo 4: tests on tags (1), an answer on the nonce (2), an act on digits (3), and the writes of step 11 (0, after
the start). An adversary is a list of moves. -/

namespace Glaze.Lasting.Copies.Witness

/-- A store: 31 digits of 11 bits for each of 25 parties. -/
abbrev Digits : Type := Fin 25 → Fin 31 → Fin (2 ^ 11)

/-- The digits that a number holds in base `2^11`. -/
def digitsOf (r : ℕ) : Digits := fun j c => ⟨r / (2 ^ 11) ^ (31 * j.val + c.val) % 2 ^ 11, Nat.mod_lt _ (by decide)⟩

/-- The cap `2^10` on set-ups, with resume. -/
def shape : Shape :=
  ⟨2 ^ 10, true, fun _ parts => match parts.getLast?.getD 0 % 4 with | 0 => .store | 1 => .free | 2 => .other | _ => .digits⟩

/-- The message of partner `j` holds a number `g` in base `2^11 + 1`. At a column with the entry 0 it fits all digits, and at
a column with the entry `d + 1` it fits the digit `d` alone. -/
def fits (Δ : Digits) (j : Fin 25) (g : ℕ) : Bool :=
  (List.finRange 31).all fun c => g / (2 ^ 11 + 1) ^ c.val % (2 ^ 11 + 1) = 0 || g / (2 ^ 11 + 1) ^ c.val % (2 ^ 11 + 1) = (Δ j c).val + 1

/-- The start draws a nonce, and in a set-up the digits, and shows the upper half of the nonce's square. An answer on a
challenge `e > 0` shows the nonce plus `e` times the key and ends the run, and at `e = 0` the step is empty. An act tests one partner on a guess and all others on true messages. -/
def code (key : ℕ) : Code (Option Digits × ℕ) Digits ℕ where
  load _ _ f := (f, 0)
  call m x r :=
    if x = 0 then (⟨∅, (r % 2 ^ 256) ^ 2 / 2 ^ 256, true⟩, some (m.1.getD (digitsOf r)), r % 2 ^ 256)
    else if x % 4 = 1 then (⟨∅, 0, x = 1⟩, m)
    else if x = 2 then (⟨∅, 0, true⟩, m)
    else if x % 4 = 2 then (⟨∅, m.2 + x / 4 * key, false⟩, m)
    else
      let ok := fits (m.1.getD fun _ _ => 0) ⟨x / 4 % 25, Nat.mod_lt _ (by decide)⟩ (x / 100)
      (⟨if ok then ∅ else {x / 4 % 25}, 0, ok⟩, m)
  file m := m.1.getD fun _ _ => 0

/-- A table of coins. -/
def coins (h : Hist) (i : ℕ) : ℕ := 3 ^ (6000 + 7 * h.count + 101 * i + h.requests.flatten.sum % 997) % 2 ^ 8525

/-- The answer on the challenge `e`. -/
def answer (e : ℕ) : ℕ := 4 * e + 2

/-- An act in which partner `j` guesses the digit `d` at column 0. -/
def guess (j d : ℕ) : ℕ := 3 + 4 * j + 100 * (d + 1)

/-- A pool of 17 signers on the store `n`. -/
def pool (n : ℕ) : Task := ⟨some (n, Finset.range 17), 0⟩

/-- A set-up. -/
def setup : Task := ⟨none, 0⟩

/-- The core with the key 12345, a dealt store or none, and a list of moves. All bytes `r` are zero. -/
def setting (dealt : Bool) (moves : List Move) : Setting (Option Digits × ℕ) Digits ℕ :=
  ⟨shape, code 12345, coins, if dealt then some (digitsOf (5 ^ 3671)) else none, fun vs => moves.getD vs.length (.close 0)⟩

/-- All rules. -/
def rules : Test → Bool := fun _ => false

/-- All rules but one. -/
def without (x : Test) : Test → Bool := fun y => y = x

/-- What an event shows. -/
def out : Event → Option Shown
  | .showed _ _ o => some o
  | _ => none

/-- The event of the last move in a list of views. -/
def last (vs : List View) : Option Event := vs.head?.map Prod.snd

end Glaze.Lasting.Copies.Witness
