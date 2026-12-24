import Sylvanite.Spec.Concrete
import Sylvanite.Spec.Pack
import Sylvanite.Spec.Val
/-! Byte encodings of SPEC 3.2 and 9, and the typed hash functions as calls of one function `O` on byte strings. -/
namespace Sylvanite
open Params

/-- The tag word `tg(kind, index)` of suite `id`. -/
def tg (id kind index : ℕ) : Word :=
  BitVec.ofNat 64 (0x5301 * 2 ^ 48 + id * 2 ^ 40 + kind * 2 ^ 32 + index)

/-- A family with three indices, the last running fastest. -/
def flat3 {α : Type} {a b c : ℕ} (f : Fin a → Fin b → Fin c → α) : List α :=
  (List.finRange a).flatMap fun i => (List.finRange b).flatMap fun j => List.ofFn (f i j)

/-- One `Pack` section. -/
def packW (bits : ℕ) (v : List ℕ) : List Word := (pack bits v).map (BitVec.ofNat 64)

/-- The bytes of a digest. -/
def encD (d : Digest) : List Byte := Hash.bytes (List.ofFn d)

namespace Params
variable {P : Params}

/-- `fpBytes` bytes, little-endian. -/
def encF (x : P.F) : List Byte := (digitsN 256 num(fpBytes) x.val).map (BitVec.ofNat 8)

def encFs {n : ℕ} (x : Fin n → P.F) : List Byte := (List.ofFn x).flatMap encF

def Ct.words (c : P.Ct) : List Word :=
  packW P.du (flat3 fun γ a i => (c.cu γ a i).val) ++ packW P.dv (flat3 fun γ a i => (c.cv γ a i).val)

def Ct.enc (c : P.Ct) : List Byte := Hash.bytes c.words

end Params

namespace Consts
variable {P : Params} (C : Consts P)

/-- A matrix in value form, row by row; `ix` numbers the columns. -/
noncomputable def matWords {r c : ℕ} {κ : Type} (ix : κ ≃ Fin c) (M : Matrix (Fin r) κ P.Rq) :
    List Word :=
  packW C.qb (flat3 fun i j u => (Neg.ntt C.logN C.ψ C.hψ (M i (ix.symm j)) u).val)

/-- `rho | B | U | V`. -/
noncomputable def bodyWords (pk : PubKey C.hashes) : List Word :=
  List.ofFn (show Digest from pk.seed) ++ C.matWords (Equiv.refl _) pk.mat.B ++
    C.matWords finProdFinEquiv pk.mat.U ++ C.matWords finProdFinEquiv pk.mat.V

/-- The version and suite bytes. -/
def header : List Byte := [1, BitVec.ofNat 8 C.id]

/-- `pk`, for a proof given by its words. -/
noncomputable def encPk (pk : PubKey C.hashes) (π : List Word) : List Byte :=
  C.header ++ Hash.bytes (C.bodyWords pk ++ π)

/-- `sk`: seed, attempt number, digest of the key proof, key id. -/
def encSk (seed : Digest) (a : ℕ) (dProof kid : Digest) : List Byte :=
  C.header ++ encD seed ++ [BitVec.ofNat 8 a] ++ encD dProof ++ encD kid

/-- `ek`. -/
def encEk (kid : Digest) (k : P.Blk → P.F) : List Byte := C.header ++ encD kid ++ encFs k

/-- A request, for a proof given by its words. -/
def encRequest (ct : P.Ct) (π : List Word) : List Byte := ct.enc ++ Hash.bytes π

variable (N : Proofs P C.hashes)

noncomputable def encResponse (r : (C.suite N).Response) : List Byte :=
  encFs r.y ++ (r.hc.map fun d => encD d).getD []

/-! ### The typed hash functions as calls of one function `O` on byte strings (SPEC 3.1) -/

open Hash
variable (O : List Byte → Block)

/-- The first `B` blocks of `Stream(tg(kind), seed, sid)`. -/
def strm (kind : ℕ) (seed : Digest) (sid : ℕ) : Strm C.B :=
  fun j => O (streamIn (tg C.id kind 0) seed (BitVec.ofNat 64 sid) (BitVec.ofNat 64 j))

/-- `HF`. -/
def hf (kind index : ℕ) (fields : List (List Byte)) : Digest :=
  digest (O (frame (tg C.id kind index) fields))

/-- The 12 words that `HP` reduces modulo `p`. -/
def hp (kind index : ℕ) (fields : List (List Byte)) (i : Fin 12) : Word :=
  O (frame (tg C.id kind index) fields) (i.castLE (by decide))

def keyTape (σ : Digest) : KeyId P → Strm C.B
  | .inl i => C.strm O 0x11 σ i
  | .inr (.inl b) => C.strm O 0x12 σ b
  | .inr (.inr (.inl _)) => C.strm O 0x13 σ 0
  | .inr (.inr (.inr _)) => C.strm O 0x87 σ 0

def blindTape (σ : Digest) : BlindId P → Strm C.B
  | .inl _ => C.strm O 0x18 σ 0
  | .inr (.inl γ) => C.strm O 0x19 σ γ
  | .inr (.inr (.inl γb)) => C.strm O 0x1a σ (γb.1 * (P.e + 1) + γb.2)
  | .inr (.inr (.inr (.inl γ))) => C.strm O 0x1b σ γ
  | .inr (.inr (.inr (.inr (.inl γ)))) => C.strm O 0x1c σ γ
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => C.strm O 0x1d σ i
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => C.strm O 0x47 σ 0

/-- `h₀` of the client proof. -/
def h0Cl (st : ClSt C.hashes) : Digest :=
  C.hf O 0x40 0 [encD st.kid, st.tag.1.1, encFs st.h, st.ct.enc]

/-- `h₀` of the key proof. -/
noncomputable def h0Pk (pk : PubKey C.hashes) : Digest :=
  hash O (tg C.id 0x80 0) (List.ofFn C.pd ++ C.bodyWords pk)

/-- `H` answers the protocol's own queries as SPEC 3.1 says; `w` gives the words of a key proof. -/
structure HashEqs (w : N.pk.Proof → List Word) (H : ∀ q, (C.seeding N).R q) : Prop where
  expA : ∀ ρ, H (.inl (.inl (.expA ρ))) = fun ij => C.strm O 0x10 ρ (ij.1 * P.n + ij.2)
  h1 : ∀ kid tag x, H (.inl (.inl (.h1 kid tag x))) = C.hp O 1 0 [encD kid, tag.1.1, x.1]
  ht : ∀ kid tag, H (.inl (.inl (.ht kid tag))) = fun _ c => C.hp O 3 c.val [encD kid, tag.1.1]
  hc : ∀ kid tag ct y z, H (.inl (.inl (.hc kid tag ct y z))) =
    C.hf O 4 0 [encD kid, tag.1.1, ct.enc, encFs y ++ encFs z]
  h2 : ∀ kid tag x F, H (.inl (.inl (.h2 kid tag x F))) =
    C.hf O 2 0 [encD kid, tag.1.1, x.1, encF F]
  kid0 : ∀ d d', H (.inr (.kid0 d d')) =
    hash O (tg C.id 0 0) (List.ofFn (show Digest from d) ++ List.ofFn (show Digest from d'))
  kid1 : ∀ pk, H (.inr (.kid1 pk)) = hash O (tg C.id 0 1) (C.bodyWords pk)
  kid2 : ∀ π, H (.inr (.kid2 π)) = hash O (tg C.id 0 2) (w π)
  kseed : ∀ a s, H (.inr (.kseed a s)) =
    hash O (tg C.id 5 a) (List.ofFn (show Digest from s) ++ List.ofFn C.pd)
  ktape : ∀ σ, H (.inr (.ktape σ)) =
    (hash O (tg C.id 6 0) (List.ofFn (show Digest from σ)), C.keyTape O σ)
  hedge : ∀ rnd kid tag xs, H (.inr (.hedge rnd kid tag xs)) =
    C.hf O 7 0 ([encD rnd, encD kid, tag.1.1] ++ List.ofFn fun i => (xs i).1)
  bseed : ∀ a s, H (.inr (.bseed a s)) = hash O (tg C.id 8 a) (List.ofFn (show Digest from s))
  btape : ∀ σ, H (.inr (.btape σ)) = C.blindTape O σ

end Consts
end Sylvanite
