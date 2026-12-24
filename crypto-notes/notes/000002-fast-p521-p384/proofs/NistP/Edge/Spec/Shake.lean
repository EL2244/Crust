import NistP.Edge.Spec.Buffers
import NistP.Protocol.Keccak
/-! # What is claimed of the functions of shake256.h -/
namespace NistP.Edge
open NistP.Hash

/-- The call ends without a value in the memory `m` with the strings of `l` written. -/
def WritesAll (P : Program) (X : Outside) (f : String) (args : List Val) (m : Mem) (l : List (Ptr × Bytes)) : Prop :=
  ∃ seen, Runs P X f args m .unset (m.writes l) seen

/-- The call ends without a value; it leaves 384 cells that meet `T` at `s`, writes the strings of `l` and changes nothing else. -/
def Leaves (P : Program) (X : Outside) (f : String) (args : List Val) (m : Mem) (s : Ptr) (T : List Cell → Prop) (l : List (Ptr × Bytes)) : Prop :=
  ∃ c seen, c.length = 384 ∧ T c ∧ Runs P X f args m .unset ((m.write s c).writes l) seen

/-- There are states of 384 cells that stand for a message taken in (`Takes msg`) and for its hash after `k` bytes were given (`Gives msg k`), such that:
`init` makes one for the empty message; `absorb` adds a string to the message; `finish` ends it; and `squeeze` writes the next bytes of SHAKE256
of the message. -/
def Shakes (P : Program) (X : Outside) (init absorb finish squeeze : String) : Prop :=
  ∃ (Takes : Bytes → List Cell → Prop) (Gives : Bytes → Nat → List Cell → Prop),
    ∀ (m : Mem) (s : Ptr), P.Loaded m → m.room s 384 8 = true →
      Leaves P X init [.ptr s] m s (Takes []) [] ∧
      (∀ msg, Takes msg (m.read s 384) →
        (∀ v l, m.Buf v l → (∀ p, v = .ptr p → p.apart l.length s 384 = true) → l.length < 2 ^ 62 →
          Leaves P X absorb [.ptr s, v, .int l.length] m s (Takes (msg ++ l)) []) ∧
        Leaves P X finish [.ptr s] m s (Gives msg 0) []) ∧
      ∀ msg k p n, Gives msg k (m.read s 384) → m.room p n 1 = true → p.apart n s 384 = true → n < 2 ^ 62 →
        Leaves P X squeeze [.ptr s, .ptr p, .int n] m s (Gives msg (k + n)) [(p, (shake256 msg (k + n)).drop k)]

/-- The `N` pointers `p` lie at `t`. -/
def Mem.Points (m : Mem) (t : Ptr) (N : Nat) (p : Nat → Ptr) : Prop :=
  m.ok t (8 * N) 8 = true ∧ m.read t (8 * N) = (List.range N).flatMap fun j => (List.range 8).map (.part (.ptr (p j)))

/-- For `N` strings of one length, each with room up to the end of its last block, the function pads them in place and
then writes `n ≤ 136` bytes of SHAKE256 of each. -/
def ShakesMany (P : Program) (X : Outside) (f : String) (N : Nat) : Prop :=
  ∀ (m : Mem) (pin pout : Ptr) (ins outs : Nat → Ptr) (msg : Nat → Bytes) (len n : Nat), P.Loaded m → n ≤ 136 → len < 2 ^ 32 →
    m.Points pin N ins → m.Points pout N outs →
    let E := len / 136 * 136 + 136
    (∀ j, j < N → m.Holds (ins j) (msg j) ∧ (msg j).length = len ∧ m.room (ins j) E 1 = true ∧ m.room (outs j) n 1 = true ∧
      pin.apart (8 * N) (ins j) E = true ∧ pout.apart (8 * N) (ins j) E = true ∧ pout.apart (8 * N) (outs j) n = true) →
    (∀ i j, i < N → j < N → i ≠ j → (ins i).apart E (ins j) E = true) →
    WritesAll P X f [.ptr pout, .int n, .ptr pin, .int len] m
      ((List.range N).map (fun j => (ins j, Keccak.pad 136 0x1f (msg j))) ++ (List.range N).map fun j => (outs j, shake256 (msg j) n))

end NistP.Edge
