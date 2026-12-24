import Refine.Rime.Abs.Poly
import Rime.Mldsa87.Masked.Model.Functions
/-! # Polynomials and pairs of the crate as the model's vectors

A polynomial is an array of 256 words, a vector is a list of them, and the model holds vectors flat. This part of the
readings names only the types Pair and Level, so that the kernels' proofs need no more of the translation. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
open Aeneas Aeneas.Std Common Rust

export Rime.Tie (Poly co1 coef pz vz vq In1 In)
def pair (x : rime.arith.Pair) : Pair := (vz 7 x.one.val, vz 8 x.two.val)
def Sized (x : rime.arith.Pair) : Prop := x.one.val.length = 7 ∧ x.two.val.length = 8
/-- The low part of a key. -/
def low (t : Vec 8 Fq) : Vec 8 ℤ := fun i => (Standards.Fips204.Power2Round (t i)).2
theorem low_fun : low = fun t i => modpm (t i).val 8192 := by funext t i; rw [low, Standard.power2Round_eq]
theorem low_form (t : Vec 8 Fq) (i) : low t i = modpm (t i).val 8192 := congrFun₂ low_fun t i
/-- The constants of ML-DSA-87. -/
structure Is87 (l : rime.params.Level) : Prop where
  (k : l.k.val = 8) (l' : l.l.val = 7) (eta : l.eta.val = 2) (tau : l.tau.val = 60)
  (hash : l.hash.val = 64) (spread : l.spread.val = 208860) (cap : l.cap.val = 5)
  (filter : l.filter.val = 3042)
end Rime.Mldsa87.MaskedForm.Tie
