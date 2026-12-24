import Sylvanite.Proof.Impl.NizkWf
import Sylvanite.Proof.Impl.RingDefs
/-! Ring-level views for nizk_stmt.rs. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
variable {q N logn : ℕ} {ψ : ZMod q}

/-- Value number `c` of a ring element. -/
noncomputable def nv (logn : ℕ) (h : ψ ^ N = -1) (c : ℕ) : Neg (ZMod q) N →+* ZMod q :=
  Neg.evalAt (RingHom.id _) (nttPoint logn ψ c) (Neg.nttPoint_pow logn h c)

/-- The tables `t` compute the transform of size `N`. -/
structure NttOk (z : zq.Zq) (t : ntt.Ntt) (q N logn : ℕ) (ψ : ZMod q) : Prop where
  prime : q.Prime
  zq : Zq.WF z q
  hN : N = 2 ^ logn
  root : ψ ^ N = -1
  does : Ntt.Does t z q logn ψ

theorem Ring.WF.nttOk {r : ring.Ring} (h : Ring.WF r q N logn ψ) : NttOk r.zq r.ntt q N logn ψ :=
  ⟨h.prime, h.zq, h.hN, h.root, h.ntt⟩

/-- `l` holds the values of `a`. -/
def HatV (logn : ℕ) (h : ψ ^ N = -1) (l : List U64) (a : Neg (ZMod q) N) : Prop :=
  IsVec q N l fun c => nv logn h c a

/-- `l` holds the values of `a 0, …, a (n - 1)`, one vector each. -/
def HatRows (logn : ℕ) (h : ψ ^ N = -1) (n : ℕ) (l : List VecU) (a : ℕ → Neg (ZMod q) N) : Prop :=
  IsMat q n N l fun i c => nv logn h c (a i)

/-- `l` holds the values of `a 0, …, a (n - 1)`, one after another. -/
def HatFlat (logn : ℕ) (h : ψ ^ N = -1) (n : ℕ) (l : List U64) (a : ℕ → Neg (ZMod q) N) : Prop :=
  IsVec q (n * N) l fun j => nv logn h (j % N) (a (j / N))

/-- The coefficients of `a 0, a 1, …`, one after another. -/
noncomputable def coefF [NeZero N] (a : ℕ → Neg (ZMod q) N) (j : ℕ) : ZMod q :=
  ext0 (Neg.coeff (a (j / N))) (j % N)

/-- The ring elements whose coefficients are `f`. -/
noncomputable def ringF (N : ℕ) (f : ℕ → ZMod q) (i : ℕ) : Neg (ZMod q) N :=
  Neg.ofCoeff fun c : Fin N => f (i * N + c)

/-- `a`, conjugated if `b`. -/
noncomputable def cj [NeZero N] (b : Bool) (a : Neg (ZMod q) N) : Neg (ZMod q) N := if b then Neg.conj a else a

structure Shape.WF (s : nizk_stmt.Shape) (N : ℕ) : Prop where
  deg : s.deg.val = N
  small : N ≤ 1024 ∧ s.copies.val ≤ 16 ∧ s.n.val ≤ 16 ∧ s.m.val ≤ 16 ∧ s.nb.val ≤ 32
  tag : s.nx.val = 0 ∨ (s.nx.val = s.m.val ∧ s.nb.val = 2 * s.m.val)

/-- The place in `w` of column `j` of copy `g`. -/
def Shape.wpos (s : nizk_stmt.Shape) (g j : ℕ) : ℕ :=
  if j < s.n.val then g * s.n.val + j else s.copies.val * s.n.val + g * s.nb.val + (j - s.n.val)

/-- The place among the derived values of row `i` of copy `g`. -/
def Shape.epos (s : nizk_stmt.Shape) (g i : ℕ) : ℕ :=
  if i < s.n.val then g * s.n.val + i
  else if i < s.n.val + s.m.val then s.copies.val * s.n.val + g * s.m.val + (i - s.n.val)
  else s.copies.val * s.n.val + s.copies.val * s.m.val + g * s.nx.val + (i - s.n.val - s.m.val)

/-- The key matrix `M` with the tag rows below it. -/
noncomputable def Shape.full (s : nizk_stmt.Shape) (M : ℕ → ℕ → Neg (ZMod q) N) (x0 x1 : Neg (ZMod q) N)
    (i j : ℕ) : Neg (ZMod q) N :=
  if i < s.n.val + s.m.val then M i j else if j + s.m.val = i then x0 else if j = i then x1 else 0

/-- `key` holds the values of the entries of `M`. -/
def KeyMat (logn : ℕ) (h : ψ ^ N = -1) (s : nizk_stmt.Shape) (key : List (alloc.vec.Vec VecU))
    (M : ℕ → ℕ → Neg (ZMod q) N) : Prop :=
  key.length = s.n.val + s.m.val ∧
    ∀ i < s.n.val + s.m.val, HatRows logn h (s.n.val + s.nb.val) key[i]!.val (M i)

end Sylvanite.Impl
