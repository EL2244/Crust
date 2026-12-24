import Refine.RimeWider.Proof.Piece
import Refine.RimeWider.Proof.Sets
import Refine.AllLive.Proof.Accept
/-! # Words of shares and rests -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range)

/-- Word c of a list of signed words. -/
def wd {ty : IScalarTy} (v : List (IScalar ty)) (c : ℕ) : ℤ := (v[c]!).val
/-- The number of holders of the m-th held piece in the set s. -/
def meet (held : List U64) (s : U64) (m : ℕ) : ℕ := (setOf (held[m]!).val ∩ setOf s.val).card
/-- Coefficient c of the sum of the held pieces that k members of s hold. -/
def classSum (held : List U64) (pieces : List I32) (s : U64) (k c : ℕ) : ℤ :=
  ∑ m ∈ range held.length with meet held s m = k, wd pieces (2816 * m + c)
/-- The words v hold the sums of the g classes in s, mod 2^64. -/
def Classes (g : ℕ) (held : List U64) (pieces : List I32) (s : U64) (v : List I64) : Prop :=
  v.length = g * 2816 ∧ ∀ k < g, ∀ c < 2816, wd v (k * 2816 + c) ≡ classSum held pieces s (k + 1) c [ZMOD 2 ^ 64]
end Refine.RimeWider.Share
