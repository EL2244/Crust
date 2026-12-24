import Sylvanite.Spec.Seeded
import Sylvanite.Spec.Select
import Sylvanite.Spec.Sample
import Sylvanite.Spec.Lemmas.Math.Sampler.UniformMore
import Sylvanite.Spec.Lemmas.Math.Ring.Params
/-!
The hash ranges, samplers and tapes of SPEC 3, 5 and 9. A sampler's law is the image of a uniform
stream under the function that the code computes.
-/
open ENNReal
namespace Sylvanite
open Params Spec.Sample
open Privacy (piPMF)

/-- The first `B` blocks of a stream. -/
abbrev Strm (B : ℕ) := Fin B → Block

namespace Strm
variable {B : ℕ}
def word (s : Strm B) : ℕ → Word := Hash.flat (Sampler.extend s)
/-- The first `n` words. -/
def take (s : Strm B) (n : ℕ) : List Word := List.ofFn fun i : Fin n => s.word i
noncomputable abbrev law {α} (B : ℕ) (f : Strm B → α) : PMF α :=
  (PMF.uniformOfFintype (Strm B)).map f
end Strm

/-- The constants of a suite that `Params` does not hold. -/
structure Consts (P : Params) where
  id : ℕ
  /-- Blocks that a stream may use. -/
  B : ℕ
  qb : ℕ
  logN : ℕ
  ψ : ZMod P.q
  (ladR ladW ladβ ladY0 ladY1 ladG : Ladder)
  (κβ J0 J1 Jg : ℕ)
  /-- Copies of each main slot in batch mode; 0 otherwise. -/
  reps : ℕ
  pd : Digest
  hN : P.N = 2 ^ logN
  hψ : ψ ^ P.N = -1
  h2 : (-1 : ZMod P.q) ≠ 1
  hmain : 0 < P.nMain

/-- The two proof systems, with how masks and coins are read. -/
structure Proofs (P : Params) (H : Hashes P) where
  cl : ProofSys (ClSt H) P.FullKey P.ClWit
  pk : ProofSys (PubKey H) P.MatA P.PkWit
  cert : P.PkWit → Prop
  clMask : List ℤ → List ℤ → cl.Mask
  pkMask : List ℤ → pk.Mask
  (CCl CPk : Type)
  proveCl : ClSt H → P.FullKey → P.ClWit → cl.Mask → CCl → Comp cl.Q cl.R (Option cl.Proof)
  provePk : PubKey H → P.MatA → P.PkWit → pk.Mask → CPk → Comp pk.Q pk.R (Option pk.Proof)
  coinsCl : Sampler (Option CCl)
  coinsPk : Sampler (Option CPk)

/-- Byte strings shorter than 65535 bytes. -/
abbrev Short := {l : List Byte // l.length < 65535}
noncomputable instance : Fintype Short := (List.finite_length_lt Byte 65535).fintype

namespace Consts
variable {P : Params} (C : Consts P)

/-- Tags; only the empty one if the suite has no tags. -/
abbrev Tag (P : Params) := {l : Short // P.e = 0 → l.1 = []}

/-- Twelve words as an integer modulo `p`. -/
def wideP (P : Params) (w : Fin 12 → Word) : P.F := (wide (List.ofFn w) : ℕ)

noncomputable def intt : (Fin P.N → ZMod P.q) ≃+* P.Rq := (Neg.nttEquiv C.h2 C.hN C.ψ C.hψ).symm

/-- `N` uniform values from a stream. -/
def unifN (s : Strm C.B) : Option (Fin P.N → ZMod P.q) :=
  ((Sampler.vec P.q C.qb P.N).run s.word).1

noncomputable def toA (r : Fin P.n × Fin P.n → Strm C.B) : Option P.MatA :=
  if ∀ ij, (C.unifN (r ij)).isSome then
    some (Matrix.of fun i j => C.intt ((C.unifN (r (i, j))).getD 0))
  else none

/-- The first of 64 values whose lift is short. -/
noncomputable def firstShort (P : Params) (r : Fin 64 → Fin 12 → Word) : Option P.F :=
  (List.ofFn fun c => wideP P (r c)).find? fun h => decide (Neg.nsq (P.short h) ≤ P.Fh2)

noncomputable def toH (P : Params) (r : Fin P.e → Fin 64 → Fin 12 → Word) :
    Option (Fin P.e → P.F) :=
  if ∀ b, (firstShort P (r b)).isSome then some fun b => (firstShort P (r b)).getD 0 else none

noncomputable def hashes : Hashes P where
  Seed := Digest
  Kid := Digest
  Tag := Tag P
  Input := Short
  Dig := Digest
  Out := Digest
  RA := Fin P.n × Fin P.n → Strm C.B
  R1 := Fin 12 → Word
  RT := Fin P.e → Fin 64 → Fin 12 → Word
  i3 := Fintype.ofFinite _
  toA := C.toA
  toX := wideP P
  toH := toH P
  toH_short r h hr b := by
    unfold toH at hr
    split_ifs at hr with hs
    obtain rfl := Option.some.inj hr
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs b)
    simpa [hv] using List.find?_some hv

/-- Ring element number `u` of a list of coefficients. -/
noncomputable def elt (P : Params) (l : List ℤ) (u : ℕ) : P.Rz :=
  Neg.ofCoeff fun j => l.getD (u * P.N + j) 0

/-- `r` ring elements of the ladder's width. -/
noncomputable def gaussV (lad : Ladder) (r : ℕ) (s : Strm C.B) (i : Fin r) : P.Rz :=
  elt P (gauss lad (r * P.N) (s.take (gaussWords lad (r * P.N)))) i

def gaussL (lad : Ladder) (n : ℕ) (s : Strm C.B) : List ℤ :=
  gauss lad n (s.take (gaussWords lad n))

/-- A matrix of CBD(2) elements, row-major; `ix` numbers the columns. -/
noncomputable def cbdMat (r : ℕ) {κ : Type} {c : ℕ} (ix : κ ≃ Fin c) (s : Strm C.B) :
    Matrix (Fin r) κ P.Rz :=
  Matrix.of fun i k =>
    elt P (cbd2 (r * c * P.N) (s.take ((r * c * P.N + 15) / 16))) (i * c + ix k)

/-- `Frac(μ)[c]`. -/
noncomputable def frac (P : Params) (μ : P.F) (c : Fin P.d) : ℕ :=
  2 ^ 128 * ((μ.val * Neg.coeff P.t' c) % P.p).toNat / P.p

/-- The slot of ciphertext `γ`, column `c`, position `i`. -/
def slotAt (P : Params) (γ : Fin P.G) (c : Fin P.m) (i : Fin P.s) : P.Slot :=
  P.slotPos.symm ((γ, c), i)

/-- One block of `β` for ciphertext `γ`: slot `j` is `t k_j + Lift(μ_j)`. -/
noncomputable def betaV (μ : P.Slot → P.F) (γ : Fin P.G) (s : Strm C.B) (c : Fin P.m) : P.Rz :=
  let cs := (List.finRange P.m).flatMap fun c => (List.finRange P.s).flatMap fun i =>
    List.ofFn (frac P (μ (slotAt P γ c i)))
  let kv := coset C.ladβ C.κβ cs (s.take (cosetWords C.ladβ cs.length))
  Neg.ofSlots P.hN fun i =>
    P.t * Neg.ofCoeff (fun u => kv.getD ((c * P.s + i) * P.d + u) 0) + P.short (μ (slotAt P γ c i))

noncomputable def beta (μ : P.Blk → P.Slot → P.F) (s : Fin P.G × P.Blk → Strm C.B)
    (γ : Fin P.G) (c : P.Col) : P.Rz := C.betaV (μ c.1) γ (s (γ, c.1)) c.2

theorem beta_slots (μ : P.Blk → P.Slot → P.F) (s) (b : P.Blk) :
    (P.slots fun γ i => C.beta μ s γ (b, i)) = μ b := by
  funext j
  simp only [Params.slots, beta, betaV, Neg.slot_ofSlots, map_add, map_mul, P.pi_t, zero_mul,
    zero_add, P.pi_short, slotAt]
  exact congrArg _ (P.slotPos.symm_apply_apply j)

def sel (s : Strm C.B) (j : Fin P.nChk) : Option (Fin P.nMain) :=
  if C.reps = 0 then
    if (bits P.nChk (s.take ((P.nChk + 63) / 64))).getD j 0 = 1 then some ⟨0, C.hmain⟩ else none
  else (shuffle (s.take P.nChk) (List.ofFn (batchList P.nMain C.reps P.nChk))).getD j none

variable (N : Proofs P C.hashes)

noncomputable def suite : Suite where
  P := P
  H := C.hashes
  cl := N.cl
  pk := N.pk
  η := Strm.law C.B fun s => C.cbdMat 1 (Equiv.refl (Fin 1)) s 0 0
  Dk := (PMF.uniformOfFintype _).map (wideP P)
  cert := N.cert
  DpkMask := Strm.law C.B fun s => N.pkMask (C.gaussL C.ladG C.Jg s)
  Dw := piPMF fun _ => Strm.law C.B (C.gaussV C.ladW P.m)
  Dr := piPMF fun _ => Strm.law C.B (C.gaussV C.ladR P.n)
  De := piPMF fun _ => Strm.law C.B (C.gaussV C.ladR P.n)
  Dβ μ := (PMF.uniformOfFintype _).map (C.beta μ)
  Dβ_slots μ β hβ b := by
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hβ
    exact C.beta_slots μ s b
  Dmask := (Strm.law C.B (C.gaussL C.ladY0 C.J0)).bind fun y₀ =>
    Strm.law C.B fun s => N.clMask y₀ (C.gaussL C.ladY1 C.J1 s)
  Dsel := Strm.law C.B C.sel

/-- The streams of a KeyGen attempt: X_KEY, X_PRF_KEY, X_GUARD, prover coins. -/
abbrev KeyId (P : Params) := Fin 5 ⊕ P.Blk ⊕ Unit ⊕ Unit
/-- The streams of a Blind attempt: X_SLOTS, X_W, X_BETA, X_R, X_E, X_Y, prover coins. -/
abbrev BlindId (P : Params) :=
  Unit ⊕ Fin P.G ⊕ (Fin P.G × P.Blk) ⊕ Fin P.G ⊕ Fin P.G ⊕ Fin 2 ⊕ Unit

noncomputable def keyCoins (t : KeyId P → Strm C.B) : P.KeyCoins where
  S := C.cbdMat _ (Equiv.refl _) (t (.inl 0))
  E := C.cbdMat _ (Equiv.refl _) (t (.inl 1))
  Pr := C.cbdMat _ finProdFinEquiv (t (.inl 2))
  Pu := C.cbdMat _ finProdFinEquiv (t (.inl 3))
  Pv := C.cbdMat _ finProdFinEquiv (t (.inl 4))
  k b := wideP P fun i => (t (.inr (.inl b))).word i

open Classical in
noncomputable def enc (h : Fin P.e → P.F) (xs : P.Slot → Option P.F)
    (t : BlindId P → Strm C.B) : Option (C.suite N).Enc :=
  let w := fun γ => C.gaussV C.ladW P.m (t (.inr (.inl γ)))
  if ∃ j, P.slots w j = 0 then none else some
    { w := w
      β := C.beta (fun b j => P.mult h b * (show P.F from (C.suite N).muOf xs (P.slots w) j))
        fun γb => t (.inr (.inr (.inl γb)))
      r := fun γ => C.gaussV C.ladR P.n (t (.inr (.inr (.inr (.inl γ)))))
      e₀ := fun γ => C.gaussV C.ladR P.n (t (.inr (.inr (.inr (.inr (.inl γ))))))
      mask := N.clMask (C.gaussL C.ladY0 C.J0 (t (.inr (.inr (.inr (.inr (.inr (.inl 0))))))))
        (C.gaussL C.ladY1 C.J1 (t (.inr (.inr (.inr (.inr (.inr (.inl 1)))))))) }

noncomputable def seeding : Seeding (C.suite N) where
  Sd := Digest
  KT := Digest × (KeyId P → Strm C.B)
  BT := BlindId P → Strm C.B
  CCl := N.CCl
  CPk := N.CPk
  proveCl := N.proveCl
  provePk := N.provePk
  rho t := t.1
  keyCoins t := C.keyCoins t.2
  keyMask t := N.pkMask (C.gaussL C.ladG C.Jg (t.2 (.inr (.inr (.inl ())))))
  keyProver t := (N.coinsPk.run (t.2 (.inr (.inr (.inr ())))).word).1
  sel t := C.sel (t (.inl ()))
  enc := C.enc N
  prover t := (N.coinsCl.run (t (.inr (.inr (.inr (.inr (.inr (.inr ()))))))).word).1

end Consts
end Sylvanite
