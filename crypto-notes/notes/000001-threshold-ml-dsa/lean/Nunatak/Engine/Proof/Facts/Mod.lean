import Nunatak.Engine.Proof.Facts.Index
/-! # The adder reads an index and `r` only through their low bits -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit carries aBits dealtValue firstProducts maskAt prodAt carryAt)

section Congr
variable (S : Nunatak.Adder.Shape) (hS : S.Ok)
include hS

theorem firstDigit_congr (own own' : ℕ → Bit) (half : Nunatak.Adder.Slot S.n → Bit) (one : Bit)
    (r r' : ℕ → Bit) (ho : ∀ i < S.n, own i = own' i) (hr : ∀ i < S.n, r i = r' i) :
    (⟨own, half, one⟩ : Local S.n).firstDigit r S.w = (⟨own', half, one⟩ : Local S.n).firstDigit r' S.w := by
  obtain ⟨hw, hwb, hbn⟩ := hS
  unfold Local.firstDigit
  split_ifs with h2
  · simp only [Local.a, ho 0 (by omega), ho 1 (by omega), hr 0 (by omega), hr 1 (by omega)]
  · have h3 : S.w = 3 := by omega
    simp only [Local.a, ho 0 (by omega), ho 1 (by omega), ho 2 (by omega), hr 0 (by omega), hr 1 (by omega),
      hr 2 (by omega)]

theorem shareAt_low (own own' : ℕ → Bit) (half : Nunatak.Adder.Slot S.n → Bit) (one : Bit)
    (r r' e : ℕ → Bit) (ho : ∀ i < S.n, own i = own' i) (hr : ∀ i < S.n, r i = r' i) :
    ∀ p ≤ S.n, Engine.shareAt S ⟨own, half, one⟩ r e p = Engine.shareAt S ⟨own', half, one⟩ r' e p
  | 0, _ => by simp only [Engine.shareAt]; exact firstDigit_congr S hS own own' half one r r' ho hr
  | p + 1, hp => by
    simp only [Engine.shareAt]
    split_ifs
    · exact firstDigit_congr S hS own own' half one r r' ho hr
    · simp only [Local.step, Local.a, ho p (by omega), hr p (by omega)]
    · simp only [Local.topCarry, hr p (by omega), shareAt_low own own' half one r r' e ho hr p (by omega)]

theorem halfAt_low (own own' : ℕ → Bit) (half : Nunatak.Adder.Slot S.n → Bit) (one : Bit)
    (r r' e : ℕ → Bit) (ho : ∀ i < S.n, own i = own' i) (hr : ∀ i < S.n, r i = r' i) (p : ℕ) (hp : p < S.n) :
    halfAt S ⟨own, half, one⟩ r e p = halfAt S ⟨own', half, one⟩ r' e p := by
  unfold halfAt
  rw [shareAt_low S hS own own' half one r r' e ho hr p hp.le]
  simp only [Local.sends, Local.top, Local.a, ho p hp, hr p hp]

theorem adderShareAt_low (own own' : ℕ → Bit) (half : Nunatak.Adder.Slot S.n → Bit) (one : Bit)
    (r r' t : ℕ → Bit) (ho : ∀ i < S.n, own i = own' i) (hr : ∀ i < S.n, r i = r' i) :
    ∀ p ≤ S.n, Engine.Adder.shareAt S ⟨own, half, one⟩ r t p = Engine.Adder.shareAt S ⟨own', half, one⟩ r' t p
  | 0, _ => by simp only [Engine.Adder.shareAt, Engine.Adder.start]; exact firstDigit_congr S hS own own' half one r r' ho hr
  | p + 1, hp => by
    simp only [Engine.Adder.shareAt]
    split_ifs
    · simp only [Engine.Adder.start]; exact firstDigit_congr S hS own own' half one r r' ho hr
    · rw [adderShareAt_low own own' half one r r' t ho hr p (by omega)]
      simp only [Engine.Adder.move, Engine.Adder.send, Local.sends, Local.step, Local.top, Local.topCarry, Local.a,
        ho p (by omega), hr p (by omega)]

theorem sent_low (own own' : ℕ → Bit) (half : Nunatak.Adder.Slot S.n → Bit) (one : Bit)
    (r r' t : ℕ → Bit) (ho : ∀ i < S.n, own i = own' i) (hr : ∀ i < S.n, r i = r' i) (p : ℕ) (hp : p < S.n) :
    Engine.Adder.sent S ⟨own, half, one⟩ r t p = Engine.Adder.sent S ⟨own', half, one⟩ r' t p := by
  unfold Engine.Adder.sent
  rw [adderShareAt_low S hS own own' half one r r' t ho hr p hp.le]
  simp only [Engine.Adder.send, Local.sends, Local.top, Local.a, ho p hp, hr p hp]

theorem firstTriples_low (own own' : ℕ → Bit) (half : Nunatak.Adder.Slot S.n → Bit) (one : Bit)
    (ho : ∀ i < S.n, own i = own' i) :
    Engine.Adder.firstTriples (⟨own, half, one⟩ : Local S.n) S.w =
      Engine.Adder.firstTriples (⟨own', half, one⟩ : Local S.n) S.w := by
  obtain ⟨hw, hwb, hbn⟩ := hS
  unfold Engine.Adder.firstTriples
  split_ifs with h2
  · simp only [Local.a, ho 0 (by omega), ho 1 (by omega)]
  · simp only [Local.a, ho 0 (by omega), ho 1 (by omega), ho 2 (by omega)]

theorem firstHalves_low (own own' : ℕ → Bit) (half : Nunatak.Adder.Slot S.n → Bit) (one : Bit)
    (ho : ∀ i < S.n, own i = own' i) :
    Engine.Adder.firstHalves (⟨own, half, one⟩ : Local S.n) S.w =
      Engine.Adder.firstHalves (⟨own', half, one⟩ : Local S.n) S.w := by
  obtain ⟨hw, hwb, hbn⟩ := hS
  unfold Engine.Adder.firstHalves
  split_ifs with h2
  · simp only [Local.a, ho 0 (by omega), ho 1 (by omega)]
  · simp only [Local.a, ho 0 (by omega), ho 1 (by omega), ho 2 (by omega)]

theorem stepTriples_low (own own' : ℕ → Bit) (half : Nunatak.Adder.Slot S.n → Bit) (one : Bit)
    (ho : ∀ i < S.n, own i = own' i) :
    Engine.Adder.stepTriples S (⟨own, half, one⟩ : Local S.n) = Engine.Adder.stepTriples S ⟨own', half, one⟩ := by
  obtain ⟨hw, hwb, hbn⟩ := hS
  unfold Engine.Adder.stepTriples
  refine List.map_congr_left fun j hj => ?_
  simp only [List.mem_range] at hj
  simp only [Local.a, ho (S.w + j) (by omega)]

theorem rels_low (L L' : Local S.n) (h : LocalLowEq L L') :
    Engine.Adder.dealerRel₁ S L = Engine.Adder.dealerRel₁ S L' ∧ Engine.Adder.dealerRel₂ S L = Engine.Adder.dealerRel₂ S L' ∧
    ∀ ε, Engine.Adder.signerRel₁ S ε L = Engine.Adder.signerRel₁ S ε L' := by
  obtain ⟨own, half, one⟩ := L
  obtain ⟨own', half', one'⟩ := L'
  obtain ⟨ho, hh, h1⟩ := h
  simp only at ho hh h1
  subst hh h1
  have hw := hS.1; have hwb := hS.2.1; have hbn := hS.2.2
  refine ⟨?_, ?_, fun ε => ?_⟩
  · unfold Engine.Adder.dealerRel₁
    rw [firstTriples_low S hS own own' half one ho, stepTriples_low S hS own own' half one ho]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_range] at hi
    simp only [Engine.Adder.carryRel₁, ho i (by omega)]
  · unfold Engine.Adder.dealerRel₂
    rw [firstTriples_low S hS own own' half one ho, stepTriples_low S hS own own' half one ho]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_range] at hi
    simp only [Engine.Adder.carryRel₂, ho i (by omega)]
  · unfold Engine.Adder.signerRel₁
    rw [firstHalves_low S hS own own' half one ho]
    congr 1
    · congr 1
      refine List.map_congr_left fun j hj => ?_
      simp only [List.mem_range] at hj
      simp only [Local.a, ho (S.w + j) (by omega)]
    · refine List.map_congr_left fun j hj => ?_
      simp only [List.mem_range] at hj
      simp only [Local.a, ho (S.b - 1) (by omega), ho (S.b + j) (by omega)]

theorem alphaBeta_low (r r' e : ℕ → Bit) (hr : ∀ i < S.n, r i = r' i) :
    ∀ j ≤ S.n - S.b, Engine.Adder.alphaBeta S r e j = Engine.Adder.alphaBeta S r' e j
  | 0, _ => rfl
  | j + 1, hj => by
    have hbn := hS.2.2
    simp only [Engine.Adder.alphaBeta, alphaBeta_low r r' e hr j (by omega), hr (S.b + j) (by omega)]

theorem signerRel₂_low (ε : Fin 2) (r r' e t : ℕ → Bit) (hr : ∀ i < S.n, r i = r' i) :
    Engine.Adder.signerRel₂ S ε r e t = Engine.Adder.signerRel₂ S ε r' e t := by
  obtain ⟨hw, hwb, hbn⟩ := hS
  unfold Engine.Adder.signerRel₂
  have hfc : Engine.Adder.firstCoeffs r S.w = Engine.Adder.firstCoeffs r' S.w := by
    unfold Engine.Adder.firstCoeffs
    split_ifs with h2
    · simp only [hr 0 (by omega), hr 1 (by omega)]
    · simp only [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega)]
  rw [hfc]
  congr 1
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    simp only [List.mem_range] at hj
    simp only [hr (S.w + j) (by omega)]
  · refine List.map_congr_left fun j hj => ?_
    simp only [List.mem_range] at hj
    rw [alphaBeta_low S ⟨hw, hwb, hbn⟩ r r' e hr j (by omega), hr (S.b - 1) (by omega), hr (S.b + j) (by omega)]
end Congr

theorem mod : Mod := by
  refine ⟨fun S iA iA' iB iB' sA sB hS hA hB => dealt_low S iA iA' iB iB' sA sB hS hA hB,
    fun S L L' hS h => ?_, fun S ε r r' e t hS hr => signerRel₂_low S hS ε r r' e t hr,
    lowEq_iff, fun lo b n v hlo hbn => low_add lo b n v hlo hbn,
    fun A K g x P eta i hK => commitIndex_low A K g x P eta i hK, shift16⟩
  obtain ⟨h1, h2, h3⟩ := rels_low S hS L L' h
  refine ⟨h1, h2, h3, fun r r' e t p hp hr => ?_⟩
  obtain ⟨own, half, one⟩ := L
  obtain ⟨own', half', one'⟩ := L'
  obtain ⟨ho, hh, h1'⟩ := h
  simp only at ho hh h1'
  subst hh h1'
  exact ⟨halfAt_low S hS own own' half one r r' e ho hr p hp, sent_low S hS own own' half one r r' t ho hr p hp⟩
end Nunatak.Engine.Facts
