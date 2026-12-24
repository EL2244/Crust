import Sylvanite.Gen.T.Zq
import Mathlib.Algebra.Polynomial.Eval.Degree
/-! Vocabulary for the statements about arithmetic modulo q. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

/-- The moduli that zq.rs supports. -/
def QOk (q : ℕ) : Prop :=
  (q % 2 = 1 ∧ 2 ^ 27 < q ∧ q < 2 ^ 32) ∨ (q % 2 ^ 32 = 1 ∧ 2 ^ 32 < q ∧ q < 2 ^ 48)

instance (q : ℕ) : Decidable (QOk q) := by unfold QOk; infer_instance

/-- `t` is the prepared multiplier for `w`. -/
structure Tw.Rep (q : ℕ) (t : zq.Tw) (w : ZMod q) : Prop where
  a_lt : t.a.val < q
  b_lt : t.b.val < q
  a_eq : (t.a.val : ZMod q) = w * 2 ^ 32
  b_eq : (t.b.val : ZMod q) = w * 2 ^ 58

/-- `z` holds the constants for the modulus `q`; `Zq::new` establishes it. -/
structure Zq.WF (z : zq.Zq) (q : ℕ) : Prop where
  ok : QOk q
  q_eq : z.q.val = q
  bits_lo : 2 ^ (z.bits.val - 1) ≤ q
  bits_hi : q < 2 ^ z.bits.val
  small : z.small = true ↔ q < 2 ^ 32
  c_eq : z.c.val = q / 2 ^ 32
  qi_lt : z.qi.val < 2 ^ 32
  qi_eq : z.qi.val * q % 2 ^ 32 = 1
  mu_eq : z.mu.val = 2 ^ (z.bits.val + 10) / q
  t24 : Tw.Rep q z.t24 (2 ^ 24)
  t32 : Tw.Rep q z.t32 (2 ^ 32)
  t58 : Tw.Rep q z.t58 (2 ^ 58)
  t64 : Tw.Rep q z.t64 (2 ^ 64)

/-- Every entry is below `B`. -/
def Bd (B : ℕ) (l : List U64) : Prop := ∀ i < l.length, l[i]!.val < B

/-- Entry `i` modulo `q` (zero past the end). -/
def vw (q : ℕ) (l : List U64) (i : ℕ) : ZMod q := (l[i]!.val : ZMod q)

end Sylvanite.Impl
