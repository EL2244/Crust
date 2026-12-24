import Sylvanite.Proof.Impl.ZqDefs
import Sylvanite.Proof.Impl.HashView
import Sylvanite.Spec.Ext
/-! How the vectors of the proof-system code are read as vectors over `ZMod q` and over `K`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

abbrev VecU := alloc.vec.Vec U64

/-- `l` holds the reduced values `f 0, …, f (n - 1)`. -/
structure IsVec (q n : ℕ) (l : List U64) (f : ℕ → ZMod q) : Prop where
  len : l.length = n
  bd : Bd q l
  val : ∀ i < n, vw q l i = f i

/-- `M` holds `r` rows of `c` reduced values. -/
structure IsMat (q r c : ℕ) (M : List VecU) (f : ℕ → ℕ → ZMod q) : Prop where
  len : M.length = r
  row : ∀ i < r, IsVec q c M[i]!.val (f i)

variable {q : ℕ}

theorem IsVec.self {l : List U64} (h : Bd q l) : IsVec q l.length l (vw q l) := ⟨rfl, h, fun _ _ => rfl⟩

theorem IsVec.congr {n l} {f g : ℕ → ZMod q} (h : IsVec q n l f) (hfg : ∀ i < n, f i = g i) :
    IsVec q n l g := ⟨h.len, h.bd, fun i hi => (h.val i hi).trans (hfg i hi)⟩

theorem IsMat.congr {r c M} {f g : ℕ → ℕ → ZMod q} (h : IsMat q r c M f)
    (hfg : ∀ i < r, ∀ j < c, f i j = g i j) : IsMat q r c M g :=
  ⟨h.len, fun i hi => (h.row i hi).congr (hfg i hi)⟩

deriving instance Inhabited for zq.AccVec

variable [Fact q.Prime] {e : ℕ} [NeZero e] {β : ZMod q}

/-- Coefficient `i` of an element of `K`; zero from `e` on. -/
noncomputable def kco (x : Kx e β) (i : ℕ) : ZMod q :=
  if h : i < e then (Kx.basis e β).repr x ⟨i, h⟩ else 0

/-- `l` holds the `e` coefficients of `x`. -/
def IsK (l : List U64) (x : Kx e β) : Prop := IsVec q e l (kco x)

/-- `M` holds the first planes of a vector of length `n` over `K`; the other planes are zero. -/
structure IsKVec (n : ℕ) (M : List VecU) (g : ℕ → Kx e β) : Prop where
  le : M.length ≤ e
  row : ∀ i < M.length, IsVec q n M[i]!.val fun c => kco (g c) i
  zero : ∀ i, M.length ≤ i → ∀ c < n, kco (g c) i = 0

/-- `M` is the matrix of multiplication by `r`. -/
def IsKMul (M : List VecU) (r : Kx e β) : Prop :=
  IsMat q e e M fun k i => kco (r * Kx.y e β ^ i) k

end Sylvanite.Impl
