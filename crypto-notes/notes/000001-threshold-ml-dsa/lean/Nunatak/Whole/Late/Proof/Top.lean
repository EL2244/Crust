import Nunatak.Whole.Late.Proof.Merge
import Nunatak.Whole.Bytes.Kmac.Proof.Join
/-! # The bounds by instances -/
noncomputable section
namespace Nunatak.Whole.Late
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open Nunatak.Engine.Keygen (third)
open Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low sideOn Left Right Near Broken Owns Tidy More plain ahead)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ)
  (pk : Nunatak.Key) (k : ℕ)

theorem counts : Counts := by
  intro H expandA _ _ _ _ _ _ D nm Mac prf c dg B one
  refine ⟨fun k _ _ h => onPair_generates c D nm Mac prf expandA dg k B one h,
    fun j _ _ h => atRun_calls c D nm Mac prf expandA dg H B j h,
    fun k => ⟨fun d q h => ?_, fun o m h => onPair_batches c D nm Mac prf expandA dg k B h⟩⟩
  have hd : B.KeyCalls Keygen.Bind.isDeliver d := Bytes.recount h.1 (by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl)
  have z := onPair_calls c D nm Mac prf expandA dg k B (o := fun x => x matches .inr (.start _)) (l := 0) (a := 1) (b := 0) one
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hd h.2
  refine Bytes.recount (o := Sum.elim (fun x => x matches .inr (.start _)) fun _ => false) (fun pk t => (z pk t).mono (by omega)) ?_
  rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl
/-- From the byte game with random records to signing's game, for any forger. -/
theorem random_le (wb : Wire.Bounded) [EarlyRule] {H expandA} (C : Wire.Code F M L) (Fw) (c : Party) (strong : Bool)
    (A : Wire.Forger F M (.plain H expandA)) {m r : ℕ} {b : Budget} (hc : A.Counts m r) (hw : A.Within b) :
    (World.plain H expandA).Pr (aside (fun _ => unif (Wire.Record F M L)) (Wire.openProg (.plain H expandA) (corrupt c) C Fw strong A)) ≤
      (World.plain H expandA).Pr (Protocol.game _ M strong (corrupt c) (sim _ (corrupt c) (Wire.seeds Fw)
        (Wire.toLink (corrupt c) C Fw A))) + slipBound F b + Wire.linkLoss m r := by
  have h3 := wb H expandA F M L C Fw strong (corrupt c) A m r b hc hw
  have e1 : (World.plain H expandA).env.Pr (Prod.fst <$> (Wire.openProg (.plain H expandA) (corrupt c) C Fw strong A).serve
      (Common.Channels.underKeys Fw) fun _ => none) = (World.plain H expandA).Pr (Wire.game (.plain H expandA) (corrupt c) C Fw strong A) := by
    simp only [World.Pr, Wire.pr_val, Wire.first_end]
  simp only [Common.Channels.prfMany, e1] at h3
  unfold World.Pr at h3 ⊢; linarith
theorem realizes_of (hr : Bound.Rare) (kg : Keygen.Wire.Realizes) (wb : Wire.Bounded) : Realizes := by
  intro _ H expandA G κ F M e e' L L' C D nm Mac K ι c dg strong B J n₁ n d q m r b one hn hB hc hw W Fw prf S
  let A (k : ℕ) := Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (onPair c D nm Mac prf expandA dg k B)
  let I (k : ℕ) := Keygen.idealPr prf c expandA (Keygen.Wire.toLink D nm Mac prf c (A k))
  have pair (k : ℕ) : Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c D nm Mac prf expandA dg k B) ≤
      I k + Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA (A k) (d + 2) (q + 301 * d) := by
    refine (Bytes.one_le c D nm Mac prf expandA e e' Fw H C strong _ 0).trans ?_
    have hA := Bytes.oneRun_calls c D nm Mac prf expandA e e' Fw H C strong 0 _ (onPair_generates c D nm Mac prf expandA dg k B one hB)
    have s₁ : (A k).Calls (fun x => x matches .inr (.start _)) 1 := hA.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)
    have h1 := kg G κ _ L' D nm Mac prf expandA c (A k) 1 (d + 2) (q + 301 * d + 300 * (d + 2)) (Bound.card_field ι)
      (hA.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
      (hA.2.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)) hA.2.2
    have h2 := Bytes.Kmac.loss_le ι D nm Mac c expandA K (d + 2) (q + 301 * d)
      (A := A k) (hA.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
    have h4 := (abs_le.1 h1).2
    rw [Finset.sum_range_one, show q + 301 * d + 300 * (d + 2) + (d + 2) = q + 301 * d + 301 * (d + 2) by omega] at h4
    simp only [Bytes.keygenLoss] at h2
    simp only [I, A, prf] at h2 h4 ⊢
    linarith
  have t := fun j {o m} (h : B.BatchCalls o m) => atRun_calls c D nm Mac prf expandA dg H B j h
  have run (j : ℕ) : ∑ k ∈ Bound.pairs J n₁ with k.unpair.1 = j, I k ≤
      W.Pr (Protocol.game W M strong (corrupt c) (S j)) + engineLoss F b m r := by
    have h1 := merges H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg strong B j b.reads _ one
      (fun k (hk : k ∈ (Bound.pairs J n₁).filter fun k => k.unpair.1 = j) => (mem_filter.1 hk).2) hw.2.2.2.2.1
    have h2 := random_le wb C Fw c strong (atRun c D nm Mac prf expandA dg H j B) (fun y => ⟨t j hc.1 y, t j hc.2 y⟩)
      fun y => ⟨t j hw.1 y, t j hw.2.1 y, t j hw.2.2.1 y, t j hw.2.2.2.1 y, t j hw.2.2.2.2.1 y, t j hw.2.2.2.2.2.1 y,
        t j hw.2.2.2.2.2.2.1 y, t j hw.2.2.2.2.2.2.2.1 y, t j hw.2.2.2.2.2.2.2.2.1 y, t j hw.2.2.2.2.2.2.2.2.2 y⟩
    simp only [engineLoss, S, W, I, A] at h1 h2 ⊢
    linarith
  refine (reduces H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg strong B J n₁ n hn).trans ((add_assoc ..).le.trans (add_le_add
    ((sum_le_sum fun k _ => pair k).trans ?_) (Bound.binding_le c D nm Mac prf expandA dg hr e e' Fw H C strong B n hB)))
  rw [sum_add_distrib, ← sum_fiberwise_of_maps_to (t := firsts J n₁) (g := fun k => k.unpair.1) fun k hk => mem_image_of_mem _ hk]
  exact add_le_add_left (sum_le_sum fun j _ => run j) _
theorem unforgeable_of (r : Realizes) (pu : Protocol.Unforgeable65) (ps : Protocol.StrongUnforgeable65) : Unforgeable := by
  intro K _ H expandA G κ F M e e' L L' C D nm Mac ι c dg B J n₁ n d q m r' N P b one hn hB hc hw hN hP W Fw prf B' w rare keygen
  have rq (j) : (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (atRun c D nm Mac prf expandA dg H j B))).Requests N :=
    sim_requests (Wire.toLink_requests fun y => atRun_calls c D nm Mac prf expandA dg H B j hN y)
  refine ⟨(r H expandA G κ F M e e' L L' C D nm Mac K ι c dg false B J n₁ n d q m r' b one hn hB hc hw).trans
      ((add_assoc ..).le.trans (add_le_add_left (sum_le_sum fun j _ => ?_) _)),
    (r H expandA G κ F M e e' L L' C D nm Mac K ι c dg true B J n₁ n d q m r' b one hn hB hc hw).trans
      ((add_assoc ..).le.trans (add_le_add_left (sum_le_sum fun j _ => ?_) _))⟩
  · have h2 := pu H expandA M (corrupt c) N P _ (rq j) hP
    simp only [rare, B', w, W, Fw, prf] at h2 ⊢
    linarith
  · have h2 := ps H expandA M (corrupt c) N P _ (rq j) hP
    simp only [rare, B', w, W, Fw, prf] at h2 ⊢
    linarith
end Nunatak.Whole.Late
