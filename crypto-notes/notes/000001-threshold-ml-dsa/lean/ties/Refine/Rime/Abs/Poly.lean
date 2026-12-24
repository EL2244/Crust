import Rust.Rime.Types
import Rust.Std.Bytes
import Rime.Model.Functions
/-! # Polynomials and pairs of the crate as the model's vectors

A polynomial is an array of 256 words, a vector is a list of them, and the model holds vectors flat. This part of the
readings names only the types Pair and Level, so that the kernels' proofs need no more of the translation. -/
noncomputable section
namespace Rime.Tie
open Aeneas Aeneas.Std Common Rust

abbrev Poly := Array I32 256#usize
/-- Coefficient k of a polynomial, and coefficient i of a vector held flat. -/
def co1 (a : Poly) (k : ℕ) : ℤ := (a.val[k]!).val
def coef (v : List Poly) (i : ℕ) : ℤ := co1 v[i / 256]! (i % 256)
def pz (a : Poly) : Fin 256 → ℤ := fun k => co1 a k
def vz (n : ℕ) (v : List Poly) : Vec n ℤ := fun i => coef v i
def vq (n : ℕ) (v : List Poly) : Vec n Fq := fun i => (coef v i : Fq)
/-- Each coefficient lies in [lo, hi). -/
def In1 (lo hi : ℤ) (a : Poly) : Prop := ∀ k < 256, lo ≤ co1 a k ∧ co1 a k < hi
def In (lo hi : ℤ) (v : List Poly) : Prop := ∀ a ∈ v, In1 lo hi a
def pair (x : rime.arith.Pair) : Pair := (vz 5 x.one.val, vz 6 x.two.val)
def Sized (x : rime.arith.Pair) : Prop := x.one.val.length = 5 ∧ x.two.val.length = 6
/-- The constants of ML-DSA-65. -/
structure Is65 (l : rime.params.Level) : Prop where
  (k : l.k.val = 6) (l' : l.l.val = 5) (eta : l.eta.val = 4) (tau : l.tau.val = 49)
  (hash : l.hash.val = 48) (spread : l.spread.val = 112896) (cap : l.cap.val = 4)
  (filter : l.filter.val = 2048)
end Rime.Tie
