import Rust.NunatakStateless.Funs.Pieces
import Rust.NunatakStateless.Funs.Sign
import Rust.NunatakStateless.Funs.Tags
import Refine.Nunatak.Statement.Values
import Stateless.Statement
/-!
# Words of the crate nunatak-stateless, read as values of the model

The terms on words, tags, keys and the hash are those of the tie of the three-party signer (Refine.Nunatak).
-/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (Fins IsPair IsTag RustTag)

/-- The place of a polynomial among the eleven: ψ first. -/
def place : Poly → ℕ | .inl p => p | .inr p => 5 + p
/-- 2816 words: s₁, then s₂. -/
def IsPiece (l : List U32) (s : KeyPiece) : Prop := IsPair (l.take 1280) (l.drop 1280) s
/-- 2816 tags, at place 256 p + k. -/
def IsLasting (l : List RustTag) (U : Poly → Fin 256 → Tag) : Prop :=
  l.length = 2816 ∧ ∀ p k, IsTag l[256 * place p + k.val]! (U p k)
/-- Nine rows of 2816 words, with χ_p in columns 256 p to 256 p + 255. -/
def IsRows (l : List U32) (χ : Poly → Fin 9 → Fin 256 → Fq) : Prop :=
  l.length = 9 * 2816 ∧ ∀ p r k, (l[2816 * r.val + 256 * place p + k.val]!).val = (χ p r k).val
def IsMasks (m m' : List I32) (u : List U8) (x : AttemptPiece) : Prop :=
  IntsAre m (maskOf x) ∧ IntsAre m' (mask'Of x) ∧ Fins u x.2.2

end Refine.Stateless
