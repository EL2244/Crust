import NistP.Edge.Tactic
import NistP.Edge.Spec.Shake
import NistP.Edge.Sponge.Model
/-! # What a caller takes from the functions of shake256.h -/
namespace NistP.Edge
open Isa

/-- The functions of shake256.h on a state of `S` cells at an address that is a multiple of 8: the cells stand for the input `a`
(`Takes a c`), or for the output of the input `a` after `k` bytes (`Gives a k c`). -/
structure Hashing (P : Program) (X : Outside) (ρ : String → String) (S : Nat) (Takes : Bytes → List Cell → Prop)
    (Gives : Bytes → Nat → List Cell → Prop) : Prop where
  takes_len : ∀ {a c}, Takes a c → c.length = S
  gives_len : ∀ {a k c}, Gives a k c → c.length = S
  init : ∀ {m : Mem} {s : Ptr}, P.Loaded m → m.room s S 8 = true →
    Call P X (ρ "shake256_init") [.ptr s] m fun r m' => ∃ c, Takes [] c ∧ r = .unset ∧ m' = m.write s c
  absorb : ∀ {m : Mem} {s : Ptr} {a l : Bytes} {v : Val} {c : List Cell}, P.Loaded m → m.room s S 8 = true → m.read s S = c → Takes a c →
    m.Buf v l → v.clear l.length s S → l.length < 2 ^ 62 →
    Call P X (ρ "shake256_absorb") [.ptr s, v, .int l.length] m fun r m' => ∃ c', Takes (a ++ l) c' ∧ r = .unset ∧ m' = m.write s c'
  finish : ∀ {m : Mem} {s : Ptr} {a : Bytes} {c : List Cell}, P.Loaded m → m.room s S 8 = true → m.read s S = c → Takes a c →
    Call P X (ρ "shake256_finish") [.ptr s] m fun r m' => ∃ c', Gives a 0 c' ∧ r = .unset ∧ m' = m.write s c'
  squeeze : ∀ {m : Mem} {s o : Ptr} {a : Bytes} {k n : Nat} {c : List Cell}, P.Loaded m → m.room s S 8 = true → m.read s S = c →
    Gives a k c → m.room o n 1 = true → o.apart n s S = true → n < 2 ^ 62 →
    Call P X (ρ "shake256_squeeze") [.ptr s, .ptr o, .int n] m fun r m' =>
      ∃ c', Gives a (k + n) c' ∧ r = .unset ∧ m' = (m.write s c').write o (bytes ((Hash.shake256 a (k + n)).drop k))

attribute [edge_simp] Sponge.length_shake256

end NistP.Edge
