import Sylvanite.Spec.Code.FpDefs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Sylvanite.Gen.T.Fp
/-! Vocabulary for the statements about arithmetic modulo p. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize}

def g64 (a : Array U64 L) (i : ℕ) : ℕ := a.val[i]!.val
def cv (a : Array U64 L) : ℕ := val29 (g64 a) L.val
def bytesVal (b : List U8) : ℕ := Nat.ofDigits 256 (b.map (·.val))

/-- As Rep, for a value below 2p. -/
structure Fp.Rep2 (p : ℕ) (a : fp.Fp L) (x : ZMod p) : Prop where
  norm : Norm a.v
  lt : lv a.v < 2 * p
  eq : (lv a.v : ZMod p) = x * 2 ^ (29 * L.val)

theorem Fp.Rep.rep2 {p : ℕ} {a : fp.Fp L} {x : ZMod p} (h : Fp.Rep p a x) : Fp.Rep2 p a x :=
  ⟨h.norm, by have := h.lt; omega, h.eq⟩

theorem POk.lt {L p : ℕ} (h : POk L p) : 2 * p ≤ 2 ^ (29 * L) := by have := h.lt4; omega

end Sylvanite.Impl
