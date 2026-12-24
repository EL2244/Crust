import Aggregate.Inner.Proof.RingCheck.Alg
import Aggregate.Inner.Proof.RingCheckBase.Index
open Aggregate.Iop.Decode

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt
open Aggregate.Iop.Inner.FrontProof hiding coef gv tv Phi rhs mix mk
open scoped Classical

namespace Aggregate.Iop.Mod.FrontA

variable {s : Shape} (l : InnerStmt)

theorem slot_lt_slot {i i' : ℕ} (hi : i ∈ l.bm) (h : i < i') : l.slot s i < l.slot s i' := by
  unfold InnerStmt.slot
  refine Nat.add_lt_add_left (card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩) _
  · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩
  · have := hs (mem_filter.2 ⟨hi, h⟩); simp at this

theorem slot_inj : Set.InjOn (l.slot s) l.bm := fun i hi i' hi' h => by
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd h (slot_lt_slot l hi h1).ne
  · exact h1
  · exact absurd h (slot_lt_slot l hi' h1).ne'

theorem slot_mem {i : ℕ} (hi : i ∈ l.bm) : l.slot s i ∈ Ico s.s0 (s.s0 + l.bm.card) := by
  unfold InnerStmt.slot
  refine mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (card_lt_card
    ⟨filter_subset _ _, fun hs => ?_⟩) _⟩
  have := hs hi; simp at this

theorem image_slot : l.bm.image (l.slot s) = Ico s.s0 (s.s0 + l.bm.card) :=
  eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj; exact slot_mem l hi)
    (by rw [card_image_of_injOn (slot_inj l)]; simp)

theorem slotRow_slot (π : Fin 2) {i : ℕ} (hi : i ∈ l.bm) :
    slotRow s l π (l.slot s i) = indexRow l π i := by
  funext c u
  unfold slotRow
  rw [sum_eq_single i, if_pos rfl]
  · intro b hb hne; exact if_neg fun h => hne (slot_inj l hb hi h)
  · intro h; exact absurd hi h

theorem slotRow_none (π : Fin 2) {j : ℕ} (h : j ∉ l.bm.image (l.slot s)) : slotRow s l π j = 0 := by
  funext c u
  exact sum_eq_zero fun i hi => if_neg fun e => h (mem_image.2 ⟨i, hi, e⟩)

theorem sum_slots {M : Type} [AddCommMonoid M] {n m : ℕ} (hc : Count s l n m) (π : Fin 2)
    (f : (ℕ → ℕ → ℤ) → ℕ → M) (h0 : ∀ j, f 0 j = 0) :
    ∑ j ∈ range (2 ^ n), f (slotRow s l π j) j = ∑ i ∈ l.bm, f (indexRow l π i) (l.slot s i) := by
  rw [← sum_subset (s₁ := l.bm.image (l.slot s)) (fun j hj => ?_)
    (fun j _ hj => by rw [slotRow_none l π hj, h0]), sum_image (slot_inj l)]
  · exact sum_congr rfl fun i hi => by rw [slotRow_slot l π hi]
  · rw [image_slot, mem_Ico] at hj
    have := hc.1; have := hc.2
    exact mem_range.2 (by omega)

theorem batch_tv {F : Type} [CommRing F] {n m : ℕ} (hw : 0 < s.w) (hb : l.bm ⊆ range (2 ^ n))
    (hc : Count s l n m) (π : Fin 2) (V : ValsA F) :
    ∑ key ∈ range (2 ^ n), ehat s V n l key *
        ∑ x ∈ range (37 + (s.k + s.w) * s.w), wc s V x * valueAt V.r (indexRow l π key x) =
      ∑ v ∈ range 18, V.phi ^ v * tv s n (slotRow s l π) V.wR V.r V.xs v := by
  have e := sum_slots l hc π (fun R j => eqZ n V.xs j *
    ∑ x ∈ range (37 + (s.k + s.w) * s.w), wc s V x * ev (R x) V.r) (fun j => by simp [ev])
  rw [← sum_subset hb fun k _ hk => by simp [ehat, hk],
    sum_congr rfl fun k hk => by rw [ehat, if_pos hk]]
  refine e.symm.trans ?_
  simp only [wc_sum hw, tv, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem digest_sum {n m : ℕ} (hc : Count s l n m) (π : Fin 2) (T : ℕ → ℕ → BitVec 64) (γ t u : ℕ) :
    ∑ j ∈ range (2 ^ n), s.dot (fun t c => slotRow s l π j (37 + s.w * t + c))
      (digit (blk (T j))) γ t u =
    ∑ j ∈ l.bm, s.dot (fun t c => l.R π j (37 + s.w * t + c))
      (digit (blk (T (l.slot s j)))) γ t u := by
  rw [sum_slots l hc π (fun R j => s.dot (fun t c => R (37 + s.w * t + c))
    (digit (blk (T j))) γ t u) fun j =>
      sum_eq_zero fun v _ => sum_eq_zero fun x _ => zero_mul _]
  refine sum_congr rfl fun i _ => congrArg (fun M => s.dot M _ γ t u) ?_
  funext t c x
  rw [indexRow, if_neg (by omega)]

theorem digest_iff {n m : ℕ} (hc : Count s l n m) (T : ℕ → ℕ → BitVec 64) :
    DigestRows s l T ↔ ∀ π : Fin 2, ∀ ρ < s.E, ∀ u < 256, (digestD s n T (slotRow s l π) ρ u : F π) = 0 := by
  constructor
  · intro h π ρ hρ u hu
    have := h π π.2 ρ hρ u hu
    rw [qHalf_eq] at this
    rwa [digestD, digest_sum l hc π T, Int.cast_sub, sub_eq_zero, ← modEq_iff]
  · intro h π hπ ρ hρ u hu
    have hq := qHalf_eq ⟨π, hπ⟩
    simp only at hq
    have := h ⟨π, hπ⟩ ρ hρ u hu
    rw [digestD, digest_sum l hc _ T, Int.cast_sub, sub_eq_zero, ← modEq_iff] at this
    rwa [hq]

theorem indexRow_zero (i : ℕ) : indexRow l 0 i = l.R 0 i := by
  funext c u; simp [indexRow]

theorem parts : PartsStmt := fun s l T hs =>
  ⟨fun h => ⟨h.ring, h.rows⟩, fun h1 h2 h3 h4 => ⟨h1, h2, h3, fun ρ hρ => by
    have := h4 ρ (hρ.trans_le hs.2)
    rwa [if_pos hρ] at this⟩⟩

end Aggregate.Iop.Mod.FrontA
