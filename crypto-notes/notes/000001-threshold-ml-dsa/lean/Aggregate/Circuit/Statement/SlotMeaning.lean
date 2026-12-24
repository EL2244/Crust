import Aggregate.Circuit.Statement.Slot
import Aggregate.Circuit.Statement.WordBytes
/-! # The meaning of the slot circuit

This module states what the slot circuit of section 2 of specs/aggregate-inner-proof.md forces, in the terms of FIPS
204, Algorithm 8. It reads tr, mu, c~, the masks of c and the values k', x and h from a slot's words. `SlotMeans`
lists what the circuit forces on a slot for a given message. `SlotSound` claims this meaning for every message of at
most 207 bytes and every slot that meets all calls of the permutation and all generic rows. The module does not state
the converse. -/

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

/-- The 64 bytes of tr, read from the eight words `trW` of the slot `z`. -/
def trB (z : ℕ → W) : List Octet := wbytes z trW 8
/-- The 64 bytes of mu, read from the eight mu words `xmuW` of the slot `z`. -/
def muB (z : ℕ → W) : List Octet := wbytes z xmuW 8
/-- The 48 bytes of c~, read from lanes 0 to 5 of the Keccak state that the slot `z` holds at `tCt`. -/
def ctB (z : ℕ → W) : List Octet := wbytes z (fun l => st l tCt) 6

/-- The number of stream bytes that SampleInBall may read for the message `m`. It is 264 if `m` has at most 71 bytes, and
136 otherwise. -/
def capOf (m : List Octet) : ℕ := if m.length ≤ 71 then 264 else 136

/-- The bit pos of coefficient `n`, read at bit 4 (n mod 16) + 2 of word `cBase + n / 16` of the slot `z`. This is the
third plane of block 62 of the plane block. Under `SlotMeans` it is set exactly where coefficient `n` of c is 1. -/
def posBit (z : ℕ → W) (n : ℕ) : Bool := (z (cBase + n / 16)).getLsbD (4 * (n % 16) + 2)
/-- The bit neg of coefficient `n`, read at bit 4 (n mod 16) + 3 of word `cBase + n / 16` of the slot `z`. This is the
fourth plane of block 62 of the plane block. Under `SlotMeans` it is set exactly where coefficient `n` of c is -1. -/
def negBit (z : ℕ → W) (n : ℕ) : Bool := (z (cBase + n / 16)).getLsbD (4 * (n % 16) + 3)

/-- Nibble n mod 16 of the word `jw (16 * k + n / 16)`, which holds bits 1 to 4 of k' for coefficient `n` of polynomial
`k` of w. -/
def jN (z : ℕ → W) (k n : ℕ) : Nib := nib (z (jw (16 * k + n / 16))) ⟨n % 16, Nat.mod_lt _ (by norm_num)⟩
/-- Nibble n mod 16 of the word `mw (16 * k + n / 16)`, which holds bit 0 of k', x, h_k and bit 16 of v' for coefficient
`n` of polynomial `k` of w. -/
def mN (z : ℕ → W) (k n : ℕ) : Nib := nib (z (mw (16 * k + n / 16))) ⟨n % 16, Nat.mod_lt _ (by norm_num)⟩

/-- The value k' of coefficient `n` of polynomial `k`, built from bit 0 of `mN` and bits 1 to 4 from `jN`. -/
def kP (z : ℕ → W) (k n : ℕ) : ℕ := nK (jN z k n) (mN z k n)
/-- The bit x of coefficient `n` of polynomial `k`, which is bit 1 of the nibble `mN z k n`. -/
def xB (z : ℕ → W) (k n : ℕ) : Bool := (mN z k n).b1
/-- The hint bit h_k of coefficient `n`, which is bit 2 of the nibble `mN z k n`. -/
def hB (z : ℕ → W) (k : Fin 6) (n : Fin 256) : Bool := (mN z k n).b2

/-- The polynomials `w` agree with the slot's k' and x. For every coefficient (k, n) some v' with 0 <= v' < `γ2` gives 32
w = k' + 32 (v' + x) + 1 modulo q. -/
def Agrees (z : ℕ → W) (w : Fin 6 → Fin 256 → ℤ) : Prop :=
  ∀ k n, ∃ v : ℤ, 0 ≤ v ∧ v < γ2 ∧ 32 * w k n ≡ (kP z k n : ℤ) + 32 * (v + bit (xB z k n)) + 1 [ZMOD q]

/-- What the slot circuit forces on the slot `z` for the message `m`. `mu` says `muB z` is SHAKE256(tr || m, 64), and `xk`
says x = 1 only where k' = 0, for k < 6 and n < 256. `ct` says `ctB z` is SHAKE256(mu || w1Encode(UseHint(h, w)), 48)
for every `w` with `Agrees z w`. `sib` says SampleInBall(c~) returns some c within `capOf m` stream bytes, with
`outPairs sL.proj z` equal to `pairsOf c` and with `posBit`, `negBit` set exactly where c is 1, -1. `hint` says at
most `ω` hint bits are set. -/
structure SlotMeans (m : List Octet) (z : ℕ → W) : Prop where
  mu : muB z = Shake.shake256 (bytesToBits (trB z ++ m)) 64
  xk : ∀ k n, k < 6 → n < 256 → xB z k n = true → kP z k n = 0
  ct : ∀ w, Agrees z w →
    ctB z = Shake.shake256 (bytesToBits (muB z ++ w1Encode fun k n => useHint (hB z k n) (w k n))) 48
  sib : ∃ c, Ring.sibCap Shake.shake256 (capOf m) (ctB z) = some c ∧ outPairs sL.proj z = pairsOf c ∧
    ∀ n : Fin 256, posBit z n = decide (c n = 1) ∧ negBit z n = decide (c n = -1)
  hint : weight (hB z) ≤ ω

/-- The soundness of the slot circuit. Take any message `m` of at most 207 bytes and any slot `z` with `(slotCirc m).check
z`, so that `z` meets every call of the permutation and every generic row. Then `SlotMeans m z` holds. The converse is
not claimed. -/
def SlotSound : Prop := ∀ m : List Octet, m.length ≤ 207 → ∀ z : ℕ → W, (slotCirc m).check z → SlotMeans m z

end Aggregate.Circuit.Rounds.Circ.Slot
