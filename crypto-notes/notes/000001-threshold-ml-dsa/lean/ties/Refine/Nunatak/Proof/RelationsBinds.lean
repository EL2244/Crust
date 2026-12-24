import Refine.Nunatak.Proof.RelationsPeer
import Refine.Nunatak.Proof.RelationsSigner
import Nunatak.Engine.Proof.Adder.Relations
/-! # The relations on the code bind the dealer's halves and the signers' bits -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes Shares)
open _root_.Nunatak.Engine.Adder (dealerRel₁ dealerRel₂ local₁ local₂ dealt dealerFixed honestHolds signerFixed)

theorem bitAt_blank {P : Planes} {n words k p c : ℕ} (h : Shaped P n words) (b : Blank P k) (hp : p < k) (hc : c < 64 * words) :
    bitAt P p c = 0 := by
  rw [bitAt_wd, b.wd hp (by rw [h.1]; omega), bit_zero]
/-- The index and the carries are the values of an evaluator whose carry halves are the planes carry. -/
theorem index_carry {side : Side} {words : ℕ} {v : ℕ → ℕ} {ix carry product mask masked : Planes} (one : Bit)
    (h : Sliced ix (shape side).n words v) (s : Shaped carry (shape side).n words) (b : Blank carry 1) :
    ∀ c < 64 * words, ∀ i < (shape side).n,
      bitAt ix i c = (⟨bit (v c), slots carry product mask masked c, one⟩ : Local (shape side).n).own i ∧
      bitAt carry i c = carryAt (⟨bit (v c), slots carry product mask masked c, one⟩ : Local (shape side).n).half i := by
  refine fun c hc i hi => ⟨h.2 i hi c hc, ?_⟩
  unfold carryAt
  split
  · rfl
  · exact bitAt_blank s b (by omega) hc
theorem binds : Binds := by
  intro side words iA iB ia ib d x m hw ha hb hd hx hm r₁ r₂
  have bd := shape_bounds side
  have ok : (shape side).Ok := ⟨.inr bd.2.2.2, by omega, by omega⟩
  have two (c : ℕ) : (⟨bit (iB c), slots x.carry x.product m x.masked c, 0⟩ : Local (shape side).n) =
      local₂ (iB c) (seedB m c) (dealtAt x c) := by
    unfold local₂; congr 1; funext l; cases l <;> rfl
  unfold dealerParts
  step with adds.first side words iA ia d hw ha hd as ⟨s₁, h₁, _, _⟩
  step with adds.second side words iB ib x m hw hb hx hm as ⟨s₂, h₂, _, _⟩
  step with dealer_part_spec side words ia d.carry s₁ _ false hw ha.1 hd.1 h₁ (index_carry 1 ha hd.1 hd.2.2.2.2) as ⟨P₁, p₁⟩
  step with dealer_part_spec side words ib x.carry s₂ _ true hw hb.1 hx.1 h₂ (index_carry 0 hb hx.1 hx.2.2.2.1) as ⟨P₂, p₂⟩
  refine ⟨p₁, by simpa only [two, if_true] using p₂, fun c hc => ⟨fun h => funext fun l => ?_, fun e => ?_⟩⟩
  · by_cases y : Dealt (shape side) l
    · exact dealerFixed _ _ _ _ _ _ ok h l y
    · rw [dealt, if_neg y]
      cases l with
      | carry i => exact bitAt_blank hx.1 hx.2.2.2.1 (by simp only [Dealt] at y; omega) hc
      | first j => exact absurd (by show j.val < firstCount _; rw [bd.2.2.2]; exact j.2) y
      | mask i => rfl
      | prod i =>
        simp only [Dealt, bd.2.2.2] at y
        by_cases z : i.val < 3
        · exact bitAt_blank hx.2.2.1 hx.2.2.2.2 z hc
        · show bitAt x.masked i c = 0
          rw [bitAt_wd, wd_beyond hx.2.2.1 (by omega), bit_zero]
  · have := (honestHolds (shape side) (iA c) (iB c) 0 (seedA d c) (seedB m c) ok (by omega)).1
    simpa only [r₁, r₂, e] using this
theorem bindsSigner : BindsSigner := by
  intro side words first s L r opened received R hw hs one hr ho hx r₁ r₂
  have bd := shape_bounds side
  unfold signerParts
  step with signer_dealer_spec side words s L (signerOf first) hw hs as ⟨P₁, p₁⟩
  step with signer_peer_spec side words first r opened received R hw hr ho hx as ⟨P₂, p₂⟩
  refine ⟨p₁, p₂, fun c => ?_⟩
  have := signerFixed (shape side) (signerOf first) (L c) (bit (R c)) (byPlace opened c) (byPlace received c)
    ⟨.inr bd.2.2.2, by omega, by omega⟩ (by omega) (by rw [one]; cases first <;> rfl)
  rwa [bd.2.2.2] at this

end Refine.Nunatak
