import Nunatak.Whole.Bytes.Proof.Front
import Nunatak.Whole.Bytes.Proof.Split
import Nunatak.Whole.Proof.Top
/-! # The claims of the whole over bytes from those of its layers -/
noncomputable section
namespace Nunatak.Whole.Bytes
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem started_all : Started :=
  fun H expandA _ _ _ _ e e' _ _ C D nm Mac Fw prf c strong B _ hn => started c D nm Mac prf expandA e e' Fw H C strong B hn
theorem realizes_of (kg : Keygen.Wire.Realizes) (wb : Wire.Bounded) : Realizes := by
  intro _ H expandA G κ F M e e' L L' C D nm Mac Fw prf c strong B J d q m r b hG hB hc hw W S
  refine (sum_runs c e e' Fw H expandA C strong B _ J _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (one_le c D nm Mac prf expandA e e' Fw H C strong B j).trans ?_
  have hA := oneRun_calls c D nm Mac prf expandA e e' Fw H C strong j B hB
  have h1 := kg G κ _ L' D nm Mac prf expandA c (oneRun c e e' Fw D nm Mac prf expandA H C strong j B) 1 d (q + 300 * d) hG
    (hA.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
    (hA.2.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)) hA.2.2
  have h2 := plants c D nm Mac prf expandA e e' Fw H C strong j B hw.2.2.2.2.1
  have h3 := random_le wb C Fw c prf (X := wired G κ L L') (front c D nm Mac prf expandA j) ([], []) strong j hc hw
  have h4 := (abs_le.1 h1).2
  rw [Finset.sum_range_one, show q + 300 * d + d = q + 301 * d by omega] at h4
  simp only [keygenLoss, engineLoss, S, W, bytesAt] at h2 ⊢
  linarith
theorem unforgeable_of (r : Realizes) (pu : Protocol.Unforgeable65) (ps : Protocol.StrongUnforgeable65) : Unforgeable := by
  intro _ H expandA G κ F M e e' L L' C D nm Mac Fw prf c B J d q m r' N P b hG hB hc hw hN hP W B' w rare
  have rq (j) := requests_pass C Fw c prf (X := wired G κ L L') (front c D nm Mac prf expandA j) ([], []) j hN
  refine ⟨(r H expandA G κ F M e e' L L' C D nm Mac Fw prf c false B J d q m r' b hG hB hc hw).trans
    (Finset.sum_le_sum fun j _ => ?_), (r H expandA G κ F M e e' L L' C D nm Mac Fw prf c true B J d q m r' b hG hB hc hw).trans
    (Finset.sum_le_sum fun j _ => ?_)⟩
  · have h2 := pu H expandA M (corrupt c) N P _ (rq j) hP
    simp only [rare, B', w, W, bytesAt] at h2 ⊢
    linarith
  · have h2 := ps H expandA M (corrupt c) N P _ (rq j) hP
    simp only [rare, B', w, W, bytesAt] at h2 ⊢
    linarith
end Nunatak.Whole.Bytes
