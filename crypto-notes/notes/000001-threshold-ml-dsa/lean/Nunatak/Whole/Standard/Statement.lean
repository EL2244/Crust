import Nunatak.Whole.Signed.Late.Statement
import Common.LowBits.Statement
/-! # Nunatak at the standard's public key, with the masks at their own distribution

The bounds of `Statement.Protocol` and of `Whole.Signed.Late` end at the stock signer with all of `t` shown. Here they end at the stock signer whose
key shows `t₁` alone, by `Common.LowBits`: the forger of the stock signer first asks for `u` signatures on random messages with the prefix `pre`
and solves for `t₀`. This adds, for each forger of the stock signer, the chance of an atypical key or matrix, which is a premise on the hash and on
ExpandA, the cone term (under `2^-256` at `u = 2^38`, and above 1 below about `2^37.5`) and the guess of a probed message. No claim counts the
solver's time. The terms of MLWE stand at the masks' distribution. Each equals a term of ML-DSA-65's own instance (`Same`). Games, premises
and limits are those of the two files named. -/
noncomputable section
namespace Nunatak.Whole.Standard
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Whole.Signed Nunatak.Whole.Signed.Late
open Nunatak.Whole.Bound (pairs)
open Nunatak.Whole.Late (atRun firsts)
open Nunatak.Engine.Keygen.Signed (Scheme Said Plain flat)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- The terms of signing for the forger `B` of the online game, ordinary or strong, with `N` requests, `P` passes and `u` probes. -/
def signing (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (pre : Bytes) (S : LowBits.Solver) (N P u : ℕ) (strong : Bool)
    (B : Nunatak.Forger (.plain H expandA)) : ℝ :=
  let W : World := .plain H expandA
  let stock := LowBits.reduce W pre S u (toStock W P B)
  (if strong then W.suf65 false P stock +
      ∑ τ ∈ range N, (W.mlwe maskKey (strongDetachTest W false B τ) - W.mlwe maskKey (strongDetachTest W true B τ) +
        W.mlwe maskKey (nearTest W N B τ) + W.mlwe maskKey (strongMaskTest W P N B τ)) + N * Nunatak.count + N * P / 2 ^ 25600
    else W.euf65 false P stock +
      ∑ τ ∈ range N, (W.mlwe maskKey (detachTest W false B τ) - W.mlwe maskKey (detachTest W true B τ) +
        W.mlwe maskKey (maskTest W P N B τ))) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery +
    (LowBits.atypical W pre Stock.key P + LowBits.cone u + u / 2 ^ 512)
/-- Each term at the masks' distribution is a term of ML-DSA-65's own MLWE instance. -/
def Same : Prop := ∀ (W : World) (D : W.Distinguisher (Vec 6 Fq)), W.mlwe maskKey D = W.mlwe65 (Ladder.widenM widening D)
/-- **Signing over ideal key generation and preprocessing**, at the standard's public key. -/
def Signing : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (strong : Bool) (c : Corruption)
    (pre : Bytes) (S : LowBits.Solver) (N P u : ℕ) (B : Protocol.Forger (.plain H expandA) M), B.Requests N → 6 ≤ P →
  (World.plain H expandA).Pr (Protocol.game _ M strong c B) ≤ signing H expandA M pre S N P u strong (toOnline _ c B)
/-- **The whole with signed broadcasts**, at the standard's public key: the game, the premises and the other terms of
`Signed.Late.Unforgeable`. -/
def Unforgeable : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) [Nonempty Γ.Sig] (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (K : PairKey → Bytes × ℕ → Fin 256) (ι : (Fin 11 → Fq) ≃ G.E) (c : Party)
    (code : Party → Said κ → Bytes) (dg : Keygen.Signed.Digest G κ Γ) (strong : Bool) (pre : Bytes) (S : LowBits.Solver)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n d q m r N P u : ℕ) (b : Budget),
  Plain Γ code → (∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) → Signed.Starts c B n₁ n → Signed.Generates c B d q → B.Counts m r →
  B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
  let A := stripped c code dg B
  let B' (j : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (atRun c D nm Mac prf expandA flat H j A)))
  later c code e e' Fw D nm Mac prf expandA dg H C strong J B ≤
    ∑ j ∈ firsts J n₁, (signing H expandA M pre S N P u strong (B' j) + engineLoss F b m r) +
      ∑ k ∈ pairs J n₁, Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0
        (Whole.Late.onPair c D nm Mac prf expandA flat k A)) (d + 2) (q + 302 * d) +
      Signed.binding c code e e' Fw D nm Mac prf expandA dg H C strong B n d q + n ^ 2 / 2 ^ 255
end Nunatak.Whole.Standard
