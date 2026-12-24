import Rep3.Spec.Streams
import Faest.Spec.IdealCipher
/-!
# Counter mode under many keys, for an ideal cipher (`app:mpc-e2e`)

The cipher of `IdealCipher.lean` replaces AES in the streams; the distinguisher makes counted forward and inverse calls to it. Because
every probability is an average over the cipher, the results do not bound `advCtr` or `advPerm` for AES. The proofs are in
`Rep3/EndToEnd/IdealStreams.lean` and `Rep3/EndToEnd/StreamSearch.lean`.
-/
namespace Faest.Rep3.E2E

/-- As `ctrStreams`, over any cipher. -/
def cipherStreams (E : BitVec 128 → Block → Block) (counter : Nat → BitVec 128) (n : Nat) : Prog Sig.empty (BitVec n) :=
  (Prog.bits 256).bind fun seed => .pure (bvOfFn n fun k =>
    (E (seed.extractLsb' 0 128) (seed.extractLsb' 128 128 ^^^ counter (k / 128))).getLsbD (k % 128))

def StreamShape : Prop := ∀ counter n, ctrStreams counter n = cipherStreams (aes 128) counter n

abbrev CipherDistinguisher := Prog (Streams.cipher 128 128) Bool

namespace CipherDistinguisher
variable (B : CipherDistinguisher)

/-- At most `W` blocks of the streams in all. -/
def Reads (W : Nat) : Prop := B.Spends (S := Streams.cipher 128 128) (Sum.elim blocks fun _ => 0) W

/-- The probability that `B` accepts when `O E` gives its streams. -/
def accepts (O : Cipher 128 128 → (n : Nat) → Prog Sig.empty (BitVec n)) : Rat :=
  icm fun E => ((B.given E).lift (S := Streams) (O E)).prob

end CipherDistinguisher

/-- With `p` calls and `W` blocks, however they are spread over streams, the advantage against random permutations is at most
about `p / 2^128` as long as `W` is well below `2^64`. The value of `Example` holds for up to `2^58` blocks and twice the calls that it charges. -/
def IdealStreams : Prop := ∀ counter (B : CipherDistinguisher) (p W : Nat), InjectiveBelow (2 ^ 64) counter → B.Calls p → B.Reads W →
  let real := B.accepts fun E => cipherStreams E.enc counter
  let perm := B.accepts fun _ => permStreams counter
  let unif := B.accepts fun _ => Prog.bits
  let ε : Rat := (p * (1 + (W ^ 2 + 4 * W) / 2 ^ 128) + 2 * W ^ 2 / 2 ^ 128) / 2 ^ 128
  (W ≤ 2 ^ 64 → real - perm ≤ ε ∧ perm - real ≤ ε) ∧
  (W ≤ 2 ^ 58 → ∀ t : Nat, p ≤ 2 * t → real - (1 + 1 / 2 ^ 11) * unif ≤ (2.01 * t + 1) / 2 ^ 128)

/-- Trying `g` keys on three blocks of one stream takes `3 g` calls and has advantage about `g / 2^128`. -/
def StreamKeySearch : Prop := ∀ counter, InjectiveBelow (2 ^ 64) counter → ∀ g ≤ 2 ^ 128, ∃ B : CipherDistinguisher,
  B.Calls (3 * g) ∧ B.Reads 3 ∧ g / 2 ^ 128 * (1 - 2 / 2 ^ 128) ≤
    (B.accepts fun E => cipherStreams E.enc counter) - B.accepts fun _ => permStreams counter

end Faest.Rep3.E2E
