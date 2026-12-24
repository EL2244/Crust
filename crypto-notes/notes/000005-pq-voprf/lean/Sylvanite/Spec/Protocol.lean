import Sylvanite.Spec.Ring
import Sylvanite.Spec.Math.Privacy.Defs
/-!
The Sylvanite protocol as mathematics: KeyGen, Blind, Evaluate, Finalize and direct evaluation,
with tags, folded check slots and batches. The two proof systems and the samplers are parameters.
-/
open Matrix
namespace Sylvanite
open Privacy (piPMF)

/-- Sizes and constants of a suite, with the facts about them that the algebra needs. -/
structure Params where
  (N d s n m G : ℕ)
  /-- Extra key blocks: 0 without tags, 1 with tags. -/
  e : ℕ
  (q p l g : ℕ)
  /-- Main slots, check slots, check slots per hashed value, hashed values. -/
  (nMain nChk f nGrp : ℕ)
  (du dv : ℕ)
  /-- Bounds: `‖ξ‖ ≤ B`, `‖ŵ‖ ≤ W`, key rows `≤ CL / L`, `‖h~‖² ≤ Fh2`. -/
  (L B W CL Fh2 : ℕ)
  (blindTries keyTries : ℕ)
  [neN : NeZero N] [ned : NeZero d] [primeq : Fact q.Prime] [primep : Fact p.Prime]
  (t t' : Neg ℤ d)
  y0 : ZMod p
  hN : N = s * d
  hslots : G * (m * s) = nMain + nChk
  hf : 0 < f
  hgrp : nChk ≤ nGrp * f
  hqp : q ≠ p
  hlg : l * g + 1 = p
  hy0 : y0 ^ d = -1
  htt : t * t' = p
  /-- The kernel of evaluation at `y0` is the ideal of `t`. -/
  hker : ∀ a : Neg ℤ d, Neg.evalAt (Int.castRingHom (ZMod p)) y0 hy0 a = 0 ↔ t ∣ a

namespace Params
attribute [instance] neN ned primeq primep
variable (P : Params)

abbrev Rz := Neg ℤ P.N
abbrev Rq := Neg (ZMod P.q) P.N
abbrev Rd := Neg ℤ P.d
abbrev F := ZMod P.p
/-- Key blocks; block 0 always exists. -/
abbrev Blk := Fin (P.e + 1)
/-- Columns of `U` and `V`: block, then column. -/
abbrev Col := P.Blk × Fin P.m
abbrev Slot := Fin (P.nMain + P.nChk)
abbrev MatA := Matrix (Fin P.n) (Fin P.n) P.Rq

/-- `π : R_d → F_p`. -/
noncomputable def pi : P.Rd →+* P.F := Neg.evalAt (Int.castRingHom _) P.y0 P.hy0
/-- `R_d → R`. -/
noncomputable def incl : P.Rd →+* P.Rz := Neg.incl P.hN
/-- Reduction modulo `q`. -/
noncomputable abbrev red : P.Rz →+* P.Rq := Neg.cast _
/-- `t` in `R`. -/
noncomputable def tz : P.Rz := P.incl P.t
/-- `t` in `R_q`. -/
noncomputable def tq : P.Rq := P.red P.tz
/-- `t⁻¹ = t' / p` in `R_q`. -/
noncomputable def tinv : P.Rq := (P.p : ZMod P.q)⁻¹ • P.red (P.incl P.t')
/-- The power-residue symbol. -/
def chi (z : P.F) : P.F := z ^ P.g

/-- The short lift `t (c - round c)` of `μ`, for `c = μ t' / p`. -/
noncomputable def short (μ : P.F) : P.Rd :=
  (μ.val : P.Rd) - P.t * Neg.ofCoeff fun i => round ((μ.val * Neg.coeff P.t' i : ℚ) / P.p)

/-- Slot number `(g * m + c) * s + i` is slot `i` of column `c` of ciphertext `g`. -/
def slotPos : P.Slot ≃ (Fin P.G × Fin P.m) × Fin P.s :=
  ((finCongr (by rw [← P.hslots, mul_assoc])).trans finProdFinEquiv.symm).trans
    (finProdFinEquiv.symm.prodCongr (Equiv.refl _))

/-- The field elements held by a vector of ring elements. -/
noncomputable def slots (a : Fin P.G → Fin P.m → P.Rz) (j : P.Slot) : P.F :=
  P.pi (Neg.slot P.hN (a (P.slotPos j).1.1 (P.slotPos j).1.2) (P.slotPos j).2)

abbrev main (i : Fin P.nMain) : P.Slot := Fin.castAdd _ i
abbrev chk (j : Fin P.nChk) : P.Slot := Fin.natAdd _ j

/-- Check slots are multiplied together `f` at a time, the `i`-th with exponent `2^i`. -/
def fold (z : Fin P.nChk → P.F) (γ : Fin P.nGrp) : P.F :=
  ∏ j : Fin P.nChk with j.val / P.f = γ.val, z j ^ 2 ^ (j.val % P.f)

/-- Multipliers of the key blocks: `(1, h)`. -/
def mult (h : Fin P.e → P.F) : P.Blk → P.F := Fin.cons 1 h
/-- The key for tag value `h`: `k₀ + h k₁`. -/
def tagKey (k : P.Blk → P.F) (h : Fin P.e → P.F) : P.F := P.mult h ⬝ᵥ k

/-! ### Compression, as in ML-KEM -/

def compress (D : ℕ) (x : ZMod P.q) : Fin (2 ^ D) :=
  ⟨(2 ^ (D + 1) * x.val + P.q) / (2 * P.q) % 2 ^ D, Nat.mod_lt _ (Nat.two_pow_pos D)⟩
def decompress (D : ℕ) (y : Fin (2 ^ D)) : ZMod P.q := ((2 * P.q * y.val + 2 ^ D) / 2 ^ (D + 1) : ℕ)
noncomputable def compressR (D : ℕ) (a : P.Rq) (i : Fin P.N) : Fin (2 ^ D) :=
  P.compress D (Neg.coeff a i)
noncomputable def decompressR (D : ℕ) (c : Fin P.N → Fin (2 ^ D)) : P.Rq :=
  Neg.ofCoeff fun i => P.decompress D (c i)

/-! ### Keys -/

/-- The matrices that are published. -/
@[ext] structure PubMat where
  B : Matrix (Fin P.n) (Fin P.m) P.Rq
  U : Matrix (Fin P.n) P.Col P.Rq
  V : Matrix (Fin P.m) P.Col P.Rq

/-- The matrices that client and server compute with. -/
structure FullKey extends P.PubMat where
  A : P.MatA

/-- What `π_pk` is about: the encryption randomness and the lifted keys, over the integers. -/
structure PkWit where
  Pr : Matrix (Fin P.n) P.Col P.Rz
  Pu : Matrix (Fin P.n) P.Col P.Rz
  Pv : Matrix (Fin P.m) P.Col P.Rz
  kt : P.Blk → P.Rd

/-- The secrets drawn by KeyGen. -/
structure KeyCoins where
  S : Matrix (Fin P.n) (Fin P.m) P.Rz
  E : Matrix (Fin P.n) (Fin P.m) P.Rz
  Pr : Matrix (Fin P.n) P.Col P.Rz
  Pu : Matrix (Fin P.n) P.Col P.Rz
  Pv : Matrix (Fin P.m) P.Col P.Rz
  k : P.Blk → P.F

variable {P}
noncomputable def KeyCoins.wit (c : P.KeyCoins) : P.PkWit := ⟨c.Pr, c.Pu, c.Pv, fun b => P.short (c.k b)⟩

/-- `[k~₀ I | k~₁ I]`. -/
noncomputable def PkWit.diag (w : P.PkWit) : Matrix (Fin P.m) P.Col P.Rz :=
  Matrix.of fun i c => if i = c.2 then P.incl (w.kt c.1) else 0
/-- `K = k~ I + t P_v`. -/
noncomputable def PkWit.K (w : P.PkWit) : Matrix (Fin P.m) P.Col P.Rz := w.diag + P.tz • w.Pv
/-- The PRF key that a witness defines. -/
noncomputable def PkWit.key (w : P.PkWit) (b : P.Blk) : P.F := P.pi (w.kt b)

/-- `(U, V)` encrypts the witness's keys under `(A, B)`. -/
def PkWit.Encrypts (w : P.PkWit) (K : P.FullKey) : Prop :=
  K.U = K.Aᵀ * w.Pr.map P.red + w.Pu.map P.red ∧
  K.V = K.Bᵀ * w.Pr.map P.red + w.Pv.map P.red + P.tinv • w.diag.map P.red

/-- Condition (K1), at every complex embedding. -/
def PkWit.K1 (σ₁ σ₂ : ℝ) (w : P.PkWit) : Prop :=
  ∀ (ω : ℂ) (hω : ω ^ P.N = -1),
    ‖Neg.emb ω hω P.tz‖ ^ 2 * (∑ i, ∑ c, ‖Neg.emb ω hω (w.Pr i c)‖ ^ 2
      + ∑ i, ∑ c, ‖Neg.emb ω hω (w.Pu i c)‖ ^ 2) ≤ σ₁ ^ 2 ∧
    ‖Neg.emb ω hω P.tz‖ * (‖Neg.emb ω hω P.tz‖ * √(∑ i, ∑ c, ‖Neg.emb ω hω (w.Pv i c)‖ ^ 2)
      + √(∑ b, ‖Neg.emb ω hω (P.incl (w.kt b))‖ ^ 2)) ≤ σ₂

noncomputable def KeyCoins.pub (c : P.KeyCoins) (A : P.MatA) : P.PubMat :=
  let B := A * c.S.map P.red + c.E.map P.red
  { B := B
    U := Aᵀ * c.Pr.map P.red + c.Pu.map P.red
    V := Bᵀ * c.Pr.map P.red + c.Pv.map P.red + P.tinv • c.wit.diag.map P.red }

/-- `G' = t (Eᵀ P_r - Sᵀ P_u) + K`. -/
noncomputable def KeyCoins.G' (c : P.KeyCoins) : Matrix (Fin P.m) P.Col P.Rz :=
  P.tz • (c.Eᵀ * c.Pr - c.Sᵀ * c.Pu) + c.wit.K

/-- Condition (K2). -/
def KeyCoins.K2 (c : P.KeyCoins) : Prop :=
  ∀ i, (P.L : ℤ) ^ 2 * (Neg.nsqV (fun a => P.tz * c.E a i) + Neg.nsqV fun a => P.tz * c.S a i)
    + Neg.nsqV (c.G' i) ≤ (P.CL : ℤ) ^ 2

variable (P)

/-! ### Ciphertexts and the client's relation -/

@[ext] structure Ct where
  cu : Fin P.G → Fin P.n → Fin P.N → Fin (2 ^ P.du)
  cv : Fin P.G → Fin P.m → Fin P.N → Fin (2 ^ P.dv)
  deriving DecidableEq, Fintype

/-- What the client commits to, besides masks. -/
structure ClWit where
  r : Fin P.G → Fin P.n → P.Rq
  β : Fin P.G → P.Col → P.Rq

variable {P}
noncomputable def Ct.u (c : P.Ct) (γ : Fin P.G) (a : Fin P.n) : P.Rq := P.decompressR _ (c.cu γ a)
noncomputable def Ct.v (c : P.Ct) (γ : Fin P.G) (i : Fin P.m) : P.Rq := P.decompressR _ (c.cv γ i)

noncomputable def encrypt (K : P.FullKey) (r e₀ : Fin P.G → Fin P.n → P.Rz)
    (β : Fin P.G → P.Col → P.Rz) (w : Fin P.G → Fin P.m → P.Rz) : P.Ct where
  cu γ a := P.compressR _ ((K.Aᵀ *ᵥ (P.red ∘ r γ) + K.U *ᵥ (P.red ∘ β γ) + P.red ∘ e₀ γ) a)
  cv γ i := P.compressR _
    ((K.Bᵀ *ᵥ (P.red ∘ r γ) + K.V *ᵥ (P.red ∘ β γ) + P.tinv • (P.red ∘ w γ)) i)

/-- The slot values that the server decrypts. -/
noncomputable def decrypt (S : Matrix (Fin P.n) (Fin P.m) P.Rz) (c : P.Ct) : P.Slot → P.F :=
  P.slots fun γ i => Neg.lift ((P.tq • (c.v γ - (S.map P.red)ᵀ *ᵥ c.u γ)) i)

/-- `e = u - Aᵀ r - U β`. -/
noncomputable def ClWit.e (w : P.ClWit) (K : P.FullKey) (c : P.Ct) (γ : Fin P.G) : Fin P.n → P.Rq :=
  c.u γ - K.Aᵀ *ᵥ w.r γ - K.U *ᵥ w.β γ
/-- `ŵ = t (v - Bᵀ r - V β)`. -/
noncomputable def ClWit.wh (w : P.ClWit) (K : P.FullKey) (c : P.Ct) (γ : Fin P.G) : Fin P.m → P.Rq :=
  P.tq • (c.v γ - K.Bᵀ *ᵥ w.r γ - K.V *ᵥ w.β γ)
/-- `e' = t⁻¹ (β₁ - h~ β₀)`. -/
noncomputable def ClWit.e' (w : P.ClWit) (h : Fin P.e → P.F) (γ : Fin P.G)
    (c : Fin P.e × Fin P.m) : P.Rq :=
  P.tinv * (w.β γ (c.1.succ, c.2) - P.red (P.incl (P.short (h c.1))) * w.β γ (0, c.2))

/-- Squared norm of the centred lift of a family of vectors. -/
noncomputable def nsqq {ι : Type} [Fintype ι] (v : Fin P.G → ι → P.Rq) : ℤ :=
  ∑ γ, Neg.nsqV fun i => Neg.lift (v γ i)

/-- The client's relation: `ξ = (r, e, β, L β, e')` and `ŵ` are short. -/
def ClWit.Short (w : P.ClWit) (K : P.FullKey) (h : Fin P.e → P.F) (c : P.Ct) : Prop :=
  nsqq w.r + nsqq (w.e K c) + nsqq w.β + nsqq (fun γ i => (P.L : P.Rq) * w.β γ i)
    + nsqq (w.e' h) ≤ (P.B : ℤ) ^ 2 ∧ nsqq (w.wh K c) ≤ (P.W : ℤ) ^ 2

/-- The multipliers `μ` that a witness holds. -/
noncomputable def ClWit.mu (w : P.ClWit) : P.Slot → P.F := P.slots fun γ i => Neg.lift (w.β γ (0, i))
/-- The offsets `γ` that a witness holds. -/
noncomputable def ClWit.gamma (w : P.ClWit) (K : P.FullKey) (c : P.Ct) : P.Slot → P.F :=
  P.slots fun γ i => Neg.lift (w.wh K c γ i)

/-- The numeric conditions of zero-failure decryption. -/
structure NoWrap (P : Params) : Prop where
  scaled : 2 * P.L * P.B < P.q
  phase : 2 * (P.CL * P.B + P.L * P.W) < P.L * P.q
  tag : P.e ≠ 0 → 4 * (1 + P.Fh2 + Neg.nsq P.t) * (P.B : ℤ) ^ 2 < (P.q : ℤ) ^ 2

end Params

/-- A non-interactive proof system with its own random oracle. `St` is hashed; `Ctx` is
public data that prover and verifier share and that is not hashed. -/
structure ProofSys (St Ctx Wit : Type) where
  (Q Proof Mask : Type)
  R : Q → Type
  [decQ : DecidableEq Q] [finR : ∀ q, Fintype (R q)] [neR : ∀ q, Nonempty (R q)]
  [decP : DecidableEq Proof]
  /-- `none` asks the caller to start again from fresh coins. -/
  prove : St → Ctx → Wit → Mask → Comp Q R (Option Proof)
  verify : St → Ctx → Proof → Comp Q R Bool
attribute [instance] ProofSys.decQ ProofSys.finR ProofSys.neR ProofSys.decP

/-- Hash domains and ranges, and how raw hash outputs are read. -/
structure Hashes (P : Params) where
  (Seed Kid Tag Input Dig Out RA R1 RT : Type)
  [i1 : Fintype Seed] [i2 : Fintype Kid] [i3 : Fintype Tag] [i4 : Fintype Input] [i5 : Fintype Dig]
  [i6 : Fintype Out] [i7 : Fintype RA] [i8 : Fintype R1] [i9 : Fintype RT]
  [d1 : DecidableEq Seed] [d2 : DecidableEq Kid] [d3 : DecidableEq Tag] [d4 : DecidableEq Input]
  [d5 : DecidableEq Dig] [d6 : DecidableEq Out]
  [n1 : Nonempty Seed] [n2 : Nonempty Kid] [n5 : Nonempty Dig] [n6 : Nonempty Out]
  [n7 : Nonempty RA] [n8 : Nonempty R1] [n9 : Nonempty RT]
  toA : RA → Option P.MatA
  toX : R1 → P.F
  toH : RT → Option (Fin P.e → P.F)
  toH_short : ∀ r h, toH r = some h → ∀ b, Neg.nsq (P.short (h b)) ≤ P.Fh2
attribute [instance] Hashes.i1 Hashes.i2 Hashes.i3 Hashes.i4 Hashes.i5 Hashes.i6 Hashes.i7
  Hashes.i8 Hashes.i9 Hashes.d1 Hashes.d2 Hashes.d3 Hashes.d4 Hashes.d5 Hashes.d6 Hashes.n1
  Hashes.n2 Hashes.n5 Hashes.n6 Hashes.n7 Hashes.n8 Hashes.n9

/-- The public key as sent, without its proof. -/
structure PubKey {P : Params} (H : Hashes P) where
  seed : H.Seed
  mat : P.PubMat

/-- The hashed statement of a client proof. -/
structure ClSt {P : Params} (H : Hashes P) where
  kid : H.Kid
  tag : H.Tag
  h : Fin P.e → P.F
  ct : P.Ct

/-- A complete suite. -/
structure Suite where
  P : Params
  H : Hashes P
  cl : ProofSys (ClSt H) P.FullKey P.ClWit
  pk : ProofSys (PubKey H) P.MatA P.PkWit
  /-- The distribution of the key's secret ring elements. The suites take CBD(2) coefficients. -/
  η : PMF P.Rz
  Dk : PMF P.F
  /-- KeyGen's test that `π_pk` can be proved. -/
  cert : P.PkWit → Prop
  DpkMask : PMF pk.Mask
  Dw : PMF (Fin P.G → Fin P.m → P.Rz)
  Dr : PMF (Fin P.G → Fin P.n → P.Rz)
  De : PMF (Fin P.G → Fin P.n → P.Rz)
  /-- Samples `β` whose block `b` holds the given slot values. -/
  Dβ : (P.Blk → P.Slot → P.F) → PMF (Fin P.G → P.Col → P.Rz)
  Dβ_slots : ∀ μ, ∀ β ∈ (Dβ μ).support, ∀ b, (P.slots fun γ i => β γ (b, i)) = μ b
  Dmask : PMF cl.Mask
  /-- Which main slot each check slot repeats; `none` is a dummy. -/
  Dsel : PMF (Fin P.nChk → Option (Fin P.nMain))

namespace Suite
variable (S : Suite)
open Params

/-- Queries to the protocol's own hash functions. -/
inductive HQ
  | expA (seed : S.H.Seed)
  | kid (pk : PubKey S.H) (π : S.pk.Proof)
  | h1 (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input)
  | ht (kid : S.H.Kid) (tag : S.H.Tag)
  | hc (kid : S.H.Kid) (tag : S.H.Tag) (ct : S.P.Ct) (y : Fin S.P.nMain → S.P.F)
      (c : Fin S.P.nGrp → S.P.F)
  | h2 (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input) (F : S.P.F)

noncomputable instance : DecidableEq S.HQ := Classical.decEq _

abbrev HR : S.HQ → Type
  | .expA _ => S.H.RA
  | .kid .. => S.H.Kid
  | .h1 .. => S.H.R1
  | .ht .. => S.H.RT
  | .hc .. => S.H.Dig
  | .h2 .. => S.H.Out

instance (q : S.HQ) : Fintype (S.HR q) := by cases q <;> infer_instance
instance (q : S.HQ) : Nonempty (S.HR q) := by cases q <;> infer_instance

/-- All random-oracle queries: protocol hashes, client proofs, key proofs. -/
abbrev Q := S.HQ ⊕ (S.cl.Q ⊕ S.pk.Q)
abbrev R : S.Q → Type := SumR S.HR (SumR S.cl.R S.pk.R)
instance (q : S.Q) : Fintype (S.R q) := by rcases q with q | q | q <;> infer_instance
instance (q : S.Q) : Nonempty (S.R q) := by rcases q with q | q | q <;> infer_instance

abbrev M := Comp S.Q S.R
variable {S}
def hash (q : S.HQ) : S.M (S.HR q) := Comp.ask (Q := S.Q) (R := S.R) (.inl q)
def liftCl {α} (c : Comp S.cl.Q S.cl.R α) : S.M α :=
  c.subst fun q => Comp.ask (Q := S.Q) (R := S.R) (.inr (.inl q))
def liftPk {α} (c : Comp S.pk.Q S.pk.R α) : S.M α :=
  c.subst fun q => Comp.ask (Q := S.Q) (R := S.R) (.inr (.inr q))

/-- Runs `c` until it returns a value, at most `n` times. -/
def retry {Q R α} (c : Comp Q R (Option α)) : ℕ → Comp Q R (Option α)
  | 0 => pure none
  | n + 1 => c >>= fun
    | some a => pure (some a)
    | none => retry c n

/-- One query for each element of a `Fin n`-indexed family, in order. -/
def forFin {Q R} {α : Type} : {n : ℕ} → (Fin n → Comp Q R α) → Comp Q R (Fin n → α)
  | 0, _ => pure Fin.elim0
  | _ + 1, c => do
    let a ← c 0
    let r ← forFin fun i => c i.succ
    pure (Fin.cons a r)

variable (S)

/-- An i.i.d. matrix. -/
noncomputable def ηMat (ι κ : Type) [Fintype ι] [Fintype κ] : PMF (Matrix ι κ S.P.Rz) :=
  piPMF fun _ => piPMF fun _ => S.η

noncomputable def keyCoins : PMF S.P.KeyCoins := do
  let Sm ← S.ηMat _ _
  let E ← S.ηMat _ _
  let Pr ← S.ηMat _ _
  let Pu ← S.ηMat _ _
  let Pv ← S.ηMat _ _
  let k ← piPMF fun _ => S.Dk
  pure ⟨Sm, E, Pr, Pu, Pv, k⟩

/-- The server's key. -/
structure ServerKey where
  pk : PubKey S.H
  π : S.pk.Proof
  kid : S.H.Kid
  A : S.P.MatA
  coins : S.P.KeyCoins

/-- A key as the client holds it after validation. -/
structure ClientKey where
  kid : S.H.Kid
  K : S.P.FullKey

variable {S} in
def ServerKey.full (sk : S.ServerKey) : S.P.FullKey := ⟨sk.pk.mat, sk.A⟩

open Classical in
noncomputable def keyAttempt : S.M (Option S.ServerKey) := do
  let seed ← Comp.coin (PMF.uniformOfFintype S.H.Seed)
  let some A := S.H.toA (← hash (.expA seed)) | pure none
  let c ← Comp.coin S.keyCoins
  if ¬ (S.cert c.wit ∧ c.K2) then pure none else
  let pk : PubKey S.H := ⟨seed, c.pub A⟩
  let mask ← Comp.coin S.DpkMask
  let some π ← liftPk (S.pk.prove pk A c.wit mask) | pure none
  let kid ← hash (.kid pk π)
  pure (some ⟨pk, π, kid, A, c⟩)

noncomputable def keyGen : S.M (Option S.ServerKey) := retry S.keyAttempt S.P.keyTries

/-- Key validation, once `A` has been expanded from the seed. -/
noncomputable def checkKeyWith (A : S.P.MatA) (pk : PubKey S.H) (π : S.pk.Proof) :
    S.M (Option S.ClientKey) := do
  if ← liftPk (S.pk.verify pk A π) then
    let kid ← hash (.kid pk π)
    pure (some ⟨kid, ⟨pk.mat, A⟩⟩)
  else pure none

noncomputable def checkKey (pk : PubKey S.H) (π : S.pk.Proof) : S.M (Option S.ClientKey) := do
  let some A := S.H.toA (← hash (.expA pk.seed)) | pure none
  S.checkKeyWith A pk π

structure Request where
  ct : S.P.Ct
  π : S.cl.Proof

structure Response where
  y : Fin S.P.nMain → S.P.F
  /-- Absent when there are no check slots. -/
  hc : Option S.H.Dig

/-- What the client keeps between Blind and Finalize. -/
structure ClientState where
  kid : S.H.Kid
  tag : S.H.Tag
  inputs : Fin S.P.nMain → S.H.Input
  ct : S.P.Ct
  sel : Fin S.P.nChk → Option (Fin S.P.nMain)
  blind : S.P.Slot → S.P.F

/-- The point that each slot evaluates; `none` for a dummy. -/
def slotX (x : Fin S.P.nMain → S.P.F) (sel : Fin S.P.nChk → Option (Fin S.P.nMain)) :
    S.P.Slot → Option S.P.F :=
  Fin.addCases (fun i => some (x i)) fun j => (sel j).map x

/-- `μ_j = γ_j / x_j`, or 0 in a dummy slot. -/
def muOf (xs : S.P.Slot → Option S.P.F) (γ : S.P.Slot → S.P.F) (j : S.P.Slot) : S.P.F :=
  match xs j with
  | some x => γ j / x
  | none => 0

/-- `μ_j`, or `γ_j` in a dummy slot. -/
def blindOf (xs : S.P.Slot → Option S.P.F) (γ : S.P.Slot → S.P.F) (j : S.P.Slot) : S.P.F :=
  match xs j with
  | some x => γ j / x
  | none => γ j

/-- The secrets of one attempt. -/
structure Enc where
  w : Fin S.P.G → Fin S.P.m → S.P.Rz
  β : Fin S.P.G → S.P.Col → S.P.Rz
  r : Fin S.P.G → Fin S.P.n → S.P.Rz
  e₀ : Fin S.P.G → Fin S.P.n → S.P.Rz
  mask : S.cl.Mask

variable {S} in
noncomputable def Enc.ct (c : S.Enc) (K : S.P.FullKey) : S.P.Ct := encrypt K c.r c.e₀ c.β c.w
variable {S} in
noncomputable def Enc.wit (c : S.Enc) : S.P.ClWit :=
  ⟨fun γ a => S.P.red (c.r γ a), fun γ a => S.P.red (c.β γ a)⟩

open Classical in
/-- The secrets of one attempt for the given slot points; `none` if some `γ_j` is zero. -/
noncomputable def encCoins (h : Fin S.P.e → S.P.F) (xs : S.P.Slot → Option S.P.F) :
    PMF (Option S.Enc) := do
  let w ← S.Dw
  if ∃ j, S.P.slots w j = 0 then pure none else
  let β ← S.Dβ fun b j => S.P.mult h b * S.muOf xs (S.P.slots w) j
  let r ← S.Dr
  let e₀ ← S.De
  let mask ← S.Dmask
  pure (some ⟨w, β, r, e₀, mask⟩)

open Classical in
noncomputable def blindAttempt (ck : S.ClientKey) (tag : S.H.Tag)
    (inputs : Fin S.P.nMain → S.H.Input) (h : Fin S.P.e → S.P.F) (x : Fin S.P.nMain → S.P.F) :
    Comp S.cl.Q S.cl.R (Option (S.Request × S.ClientState)) := do
  let sel ← Comp.coin S.Dsel
  let some c ← Comp.coin (S.encCoins h (S.slotX x sel)) | pure none
  let ct := c.ct ck.K
  let some π ← S.cl.prove ⟨ck.kid, tag, h, ct⟩ ck.K c.wit c.mask | pure none
  if c.wit.Short ck.K h ct then
    pure (some (⟨ct, π⟩, ⟨ck.kid, tag, inputs, ct, sel, S.blindOf (S.slotX x sel) (S.P.slots c.w)⟩))
  else pure none

/-- The reply to decrypted slot values `z`. -/
noncomputable def respond (kid : S.H.Kid) (tag : S.H.Tag) (ct : S.P.Ct) (z : S.P.Slot → S.P.F) :
    S.M S.Response :=
  let y := fun i => S.P.chi (z (S.P.main i))
  if S.P.nChk = 0 then pure ⟨y, none⟩ else do
  let hc ← hash (.hc kid tag ct y fun γ => S.P.chi (S.P.fold (fun j => z (S.P.chk j)) γ))
  pure ⟨y, some hc⟩

noncomputable def evaluate (sk : S.ServerKey) (tag : S.H.Tag) (req : S.Request) :
    S.M (Option S.Response) := do
  let some h := S.H.toH (← hash (.ht sk.kid tag)) | pure none
  if ← liftCl (S.cl.verify ⟨sk.kid, tag, h, req.ct⟩ sk.full req.π) then
    some <$> S.respond sk.kid tag req.ct (decrypt sk.coins.S req.ct)
  else pure none

/-- The unblinded values. -/
def unblind (st : S.ClientState) (y : Fin S.P.nMain → S.P.F) (i : Fin S.P.nMain) : S.P.F :=
  y i / S.P.chi (st.blind (S.P.main i))

/-- The check values that the client expects. -/
def expected (st : S.ClientState) (y : Fin S.P.nMain → S.P.F) : Fin S.P.nGrp → S.P.F :=
  S.P.fold fun j => S.P.chi (st.blind (S.P.chk j)) * ((st.sel j).map (S.unblind st y)).getD 1

/-- The client's verdict on a reply. -/
noncomputable def accept (st : S.ClientState) (resp : S.Response) : S.M Bool :=
  if ∃ i, resp.y i ^ S.P.l ≠ 1 then pure false else
  if S.P.nChk = 0 then pure (resp.hc = none) else do
  let hc ← hash (.hc st.kid st.tag st.ct resp.y (S.expected st resp.y))
  pure (resp.hc = some hc)

noncomputable def finalize (st : S.ClientState) (resp : S.Response) :
    S.M (Option (Fin S.P.nMain → S.H.Out)) := do
  if ← S.accept st resp then
    some <$> forFin fun i => hash (.h2 st.kid st.tag (st.inputs i) (S.unblind st resp.y i))
  else pure none

/-- The function that key `k` defines under `kid`. -/
noncomputable def prf (kid : S.H.Kid) (k : S.P.Blk → S.P.F) (tag : S.H.Tag) (input : S.H.Input) :
    S.M (Option S.H.Out) := do
  let some h := S.H.toH (← hash (.ht kid tag)) | pure none
  let x := S.H.toX (← hash (.h1 kid tag input))
  let z := S.P.tagKey k h + x
  if x = 0 ∨ z = 0 then pure none else some <$> hash (.h2 kid tag input (S.P.chi z))

/-- Direct evaluation by the server. -/
noncomputable def direct (sk : S.ServerKey) : S.H.Tag → S.H.Input → S.M (Option S.H.Out) :=
  S.prf sk.kid sk.coins.k

end Suite
end Sylvanite
