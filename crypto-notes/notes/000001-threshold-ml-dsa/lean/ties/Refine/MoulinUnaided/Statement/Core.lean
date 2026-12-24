import Rust.MoulinUnaided.Funs
import Rust.Std.Bytes
import Fips204.Statement.Model
import Moulin.Statement.Pick
import Moulin.Statement.Size
/-! # How values of moulin-core read as values of the model

Each reading is a relation. It fixes lengths and says that each word is the least residue of its class, so it is also the
invariant that the code keeps. Below and IntsAre (Rust.Std.Bytes) read lists of words. -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_core Finset

/-! ## Words and elements -/
/-- The word w holds x. -/
def Word {ty : UScalarTy} {m : ℕ} (w : UScalar ty) (x : ZMod m) : Prop := w.val = x.val
/-- Three words hold the coordinates of x. -/
def Elt (a : field.F3) (x : F) : Prop := Below P a.val (coords x)
/-- The list l holds the n elements x. -/
def Elts {n : ℕ} (l : List field.F3) (x : Fin n → F) : Prop := List.Forall₂ Elt l (List.ofFn x)
/-- A table, row by row. -/
def flat {α : Type} {n w : ℕ} (f : Fin n → Fin w → α) : Fin (n * w) → α := fun i => f i.divNat i.modNat

/-! ## Slots -/
/-- A primitive 512-th root of unity modulo P. -/
def psi : Fp := 7 ^ ((Moulin.P - 1) / 512)
/-- Slot k of a polynomial is its value at the root psi^(2k + 1) of X^256 + 1. -/
def slot {S : Type} [AddCommGroup S] [Module Fp S] (a : Fin 256 → S) (k : Fin 256) : S :=
  ∑ i, psi ^ ((2 * k.val + 1) * i.val) • a i
/-- The slots of each polynomial of a vector. -/
def slots {S : Type} [AddCommGroup S] [Module Fp S] {n : ℕ} (v : Vec n S) : Vec n S :=
  fun c => slot (fun i => v (finProdFinEquiv (c.divNat, i))) c.modNat

/-! ## The public key, the parameters and the pick -/
/-- The roots of X^256 + 1 modulo q, in the order of FIPS 204's transform. -/
def root (i : ℕ) : Fq := 1753 ^ (2 * Fips204.bitRev8 i + 1)
/-- The matrix holds its seed, and the transform of each entry of A, row by row. -/
def MatrixIs (m : fips.Matrix) (rho : Rho) (A : Mat) : Prop :=
  Rust.fixed 32 m.rho.val = rho ∧
    Below q m.entries.val (flat (flat fun r c (i : Fin 256) => ∑ u, A r c u * root i ^ u.val))
/-- The key holds A, the bytes of pk, and a vector t whose high part is t₁. -/
def KeyIs (k : fips.PublicKey) (pk : PK) : Prop :=
  MatrixIs k.matrix pk.rho pk.A ∧ bytes k.bytes.val = pk.encode ∧ ∃ t, Below q k.t.val t ∧ high t = pk.t1
/-- The parameter sets FIPS_SMALL and FIPS_LARGE, for keys of FIPS 204. -/
def ParamsAre (p : params.Params) : Size → Prop
  | .small => params.FIPS_SMALL = ok p
  | .large => params.FIPS_LARGE = ok p
/-- The code's pick holds the model's pick y on the digits w, with its high bits w₁ and c c*. -/
def PickIs (p : pick.Pick) (A : Mat) (w : Digits) (y : Moulin.Pick) : Prop :=
  p.offset.val = y.offset.val ∧ Below 16 p.w1.val (bucket (offsetBy A w y.offset)) ∧ bytes p.ctilde.val = y.ct ∧
    IntsAre p.c.val y.c ∧ IntsAre p.cc.val (y.c.mul y.c.conj)
/-- The bytes of a signature: sigEncode of FIPS 204. -/
def sigBytes (σ : Sig) : Bytes :=
  Fips204.sigEncode Fips204.ml65 σ.ct
    (Vector.ofFn fun (i : Fin 5) => Vector.ofFn fun k => centred σ.z (finProdFinEquiv (i, k)))
    (Vector.ofFn fun (i : Fin 6) => Vector.ofFn fun k => σ.h (finProdFinEquiv (i, k)))

/-! ## The hash H and the calls that leave the code -/
/-- The program p, which calls H alone, gives a when the function H answers. -/
def Gives {α : Type} (H : Bytes → Out) (p : Prog Bytes (fun _ => Out) α) (a : α) : Prop :=
  Common.fixed (fun y => H y) p = .pure a

variable [X : moulin_unaided.Ext]
/-- The stream s gives the bytes f from now on: the rest of its block, and then those of its sponge. -/
structure Yields (s : hash.Stream) (f : Xof) : Prop where
  le : s.at.val ≤ s.held.val.length
  room : 8 ≤ s.held.val.length
  eq : (fun i => if h : s.at.val + i < s.held.val.length then byte s.held.val[s.at.val + i]
    else s.sponge.out (s.at.val + i - s.held.val.length)) = f
/-- H gives the first 256 bytes of the code's SHAKE256. -/
def Reads (H : Bytes → Out) : Prop := ∀ y i, H y i = X.shake256 y i.val
/-- ExpandA of FIPS 204 on the code's SHAKE128 gives A for the seed rho, on at most 2^20 candidates of three bytes for each entry. -/
def Expands (rho : Rho) (A : Mat) : Prop := ∃ b : Fips204.Bound, b.ntt ≤ 2 ^ 20 ∧
  ∃ M ∈ Fips204.expandA Fips204.ml65 ⟨X.shake256, X.shake128⟩ b (List.ofFn rho), Fips204.toMat M = A
end Refine.MoulinUnaided
