import Nunatak.Whole.Late.Witness
import Nunatak.Whole.Late.Witness.Keeps
import Nunatak.Whole.Bytes.Kmac.Main
/-! # More prices, the strong game, and the left side of the merge -/
noncomputable section
namespace Nunatak.Whole.Late.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Bind (byOracle byFunction)
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept pairs collides binding)
open Nunatak.Whole.Bound.Witness (across follower win_single met pairs_one)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Engine.Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat)
  (dg : Bind.Digest G κ) (H : Bytes → Out) (C : Engine.Wire.Code F M L)

/-- **More prices**, against the engine's two terms for keys. The PRF terms of key generation pass them between `n₁ = 2^28` and `2^29`, and by
`2^28` with ML-KEM's terms. They are under 1 at `2^47`, and over 1 there with ML-KEM's. At 257 bits and `2^20` runs the terms of MLWE pass 1 at
work `2^172`, or `2^137` with the factor `2^35`, and not at `2^171`. With no factor the ordinary sum stays under `2^-32` and the hard terms of the
strong game under `2^-27`. With the factor the stock terms pass 1 at `2^20` runs. -/
theorem prices (b : Budget) (h₁ : b.requests = 2 ^ 59) (h₂ : b.keys = 2 ^ 128) :
    ((2 : ℝ) ^ 28) ^ 2 * (31 * 2 ^ 157 / 2 ^ 256) < 2 ^ 28 * (2 * keyTerm b) ∧
    (2 : ℝ) ^ 29 * (2 * keyTerm b) < (2 ^ 29) ^ 2 * (31 * 2 ^ 157 / 2 ^ 256) ∧
    (2 : ℝ) ^ 29 / 2 ^ 66 < 2 ^ 29 * (2 * keyTerm b) ∧
    (2 : ℝ) ^ 28 * (2 * keyTerm b) < (2 ^ 28) ^ 2 * (31 * 2 ^ 157 / 2 ^ 256 + 2 ^ 157 / 2 ^ 252) ∧
    ((2 : ℝ) ^ 47) ^ 2 * (31 * 2 ^ 157 / 2 ^ 256) < 1 ∧ (1 : ℝ) < (2 ^ 47) ^ 2 * (31 * 2 ^ 157 / 2 ^ 256 + 2 ^ 157 / 2 ^ 252) ∧
    (1 : ℝ) < 2 ^ 20 * (3 * 2 ^ 64) * (2 ^ 172 / 2 ^ 257) ∧ (2 : ℝ) ^ 20 * (3 * 2 ^ 64) * (2 ^ 171 / 2 ^ 257) < 1 ∧
    (1 : ℝ) < 2 ^ 20 * (3 * 2 ^ 64) * (2 ^ 137 * 2 ^ 35 / 2 ^ 257) ∧
    (2 : ℝ) ^ 20 * (2 ^ 128 / 2 ^ 181) + 2 ^ 20 * (3 * 2 ^ 64) * (2 ^ 128 / 2 ^ 257) + 2 ^ 20 * (2 * keyTerm b) +
      2 ^ 40 * (31 * 2 ^ 157 / 2 ^ 256 + 2 ^ 157 / 2 ^ 252) + 1 / 2 ^ 78 < 1 / 2 ^ 32 ∧
    (2 : ℝ) ^ 20 * (2 ^ 128 / 2 ^ 176) + 2 ^ 20 * (4 * 2 ^ 64) * (2 ^ 128 / 2 ^ 257) < 1 / 2 ^ 27 ∧
    (1 : ℝ) < 2 ^ 20 * (2 ^ 128 * 2 ^ 35 / 2 ^ 181) := by
  unfold keyTerm; rw [h₁, h₂]; norm_num
variable [EarlyRule] (strong : Bool)
include e e' in
/-- The twin of `stock_term` in the strong game. -/
theorem strong_stock_term (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles) (b : Budget) (P : ℕ) (hP : 6 ≤ P) : ∃ out,
    1 - 3 * κ.fails - slipBound F b ≤ (World.plain H expandA).suf65 true P (toStock (.plain H expandA) P (toOnline (.plain H expandA) (corrupt c)
      (sim _ (corrupt c) (Engine.Wire.seeds Fw) (Engine.Wire.toLink (corrupt c) C Fw
        (atRun c D nm Mac prf expandA dg H (across c a).unpair.1 (follower (κ := κ) c D nm Mac prf expandA H a ρ out)))))) := by
  obtain ⟨out, h⟩ := game_term c e e' Fw D nm Mac prf expandA dg H C true hd a ρ b
  refine ⟨out, ?_⟩
  have rq : (sim (.plain H expandA) (corrupt c) (Engine.Wire.seeds Fw) (Engine.Wire.toLink (corrupt c) C Fw
      (atRun c D nm Mac prf expandA dg H (across c a).unpair.1 (follower (κ := κ) c D nm Mac prf expandA H a ρ out)))).Requests 0 :=
    sim_requests (Engine.Wire.toLink_requests fun y => atRun_calls c D nm Mac prf expandA dg H
      (follower (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H a ρ out) _
      (met c D nm Mac prf expandA H (κ := κ) (F := F) (M := M) a ρ out 0 0 0 b).2.2.2.2 y)
  have h2 := protocolStrongUnforgeable65' H expandA M (corrupt c) 0 P _ rq hP
  simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_div, add_zero] at h2
  linarith
/-- The step of the proof of `Realizes` for one pair, for any forger. -/
theorem pair_step (K : PairKey → Bytes × ℕ → Fin 256) (ι : (Fin 11 → Fq) ≃ G.E) (B : Whole.Forger (paired G κ L c) F M (.plain H expandA))
    (k d q : ℕ) (one : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) (hB : Bound.Generates c B d q) :
    let Fw := Labels.wireDesign e e' L K
    let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
    let A := Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (onPair c D nm Mac prf expandA dg k B)
    Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c D nm Mac prf expandA dg k B) ≤
      Keygen.idealPr prf c expandA (Keygen.Wire.toLink D nm Mac prf c A) +
        Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA A (d + 2) (q + 301 * d) := by
  intro Fw prf A
  refine (Bytes.one_le c D nm Mac prf expandA e e' Fw H C strong _ 0).trans ?_
  have hA := Bytes.oneRun_calls c D nm Mac prf expandA e e' Fw H C strong 0 _ (onPair_generates c D nm Mac prf expandA dg k B one hB)
  have h1 := Engine.Keygen.wireRealization G κ _ L' D nm Mac prf expandA c A 1 (d + 2) (q + 301 * d + 300 * (d + 2)) (Bound.card_field ι)
    (hA.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
    (hA.2.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)) hA.2.2
  have h2 := Bytes.Kmac.loss_le ι D nm Mac c expandA K (d + 2) (q + 301 * d)
    (A := A) (hA.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
  have h4 := (abs_le.1 h1).2
  rw [Finset.sum_range_one, show q + 301 * d + 300 * (d + 2) + (d + 2) = q + 301 * d + 301 * (d + 2) by omega] at h4
  simp only [Bytes.keygenLoss] at h2
  simp only [A, prf] at h2 h4 ⊢
  linarith
/-- **The left side of `Merges` is large** at the pair of the forger that follows key generation, but for that pair's terms of key generation,
at every function in place of KMAC. -/
theorem merges_left (K : PairKey → Bytes × ℕ → Fin 256) (ι : (Fin 11 → Fq) ≃ G.E) (a : Party) (ρ : Roles) :
    let Fw := Labels.wireDesign e e' L K
    let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
    ∃ out,
      let A := Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0
        (onPair c D nm Mac prf expandA byOracle (across c a) (follower (κ := κ) c D nm Mac prf expandA H a ρ out))
      1 - 3 * κ.fails - 1 / 2 ^ 252 ≤ Keygen.idealPr prf c expandA (Keygen.Wire.toLink D nm Mac prf c A) +
        Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA A (20 + 2) (2160 + 301 * 20) := by
  intro Fw prf
  obtain ⟨out, h⟩ := one_term_large c e e' Fw D nm Mac prf expandA H C (κ := κ) strong a ρ
  exact ⟨out, h.trans (pair_step c e e' D nm Mac expandA byOracle H C strong K ι _ (across c a) 20 2160
    (Bound.Witness.one_call (G := G) (κ := κ)).1
    (met c D nm Mac prf expandA H (κ := κ) (F := F) (M := M) a ρ out 0 0 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).2.1)⟩
end Nunatak.Whole.Late.Witness
