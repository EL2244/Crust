import Nunatak.Engine.Proof.Facts.Sizes
import Nunatak.Engine.Proof.Facts.Bridge
/-! # The relations of honest parties hold -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

theorem w_lt_b (s : Side) : s.shape.w < s.shape.b := by cases s <;> simp [Side.shape, Side.b]

theorem localAtDealer_zero {F : Field₂} {M : EtaMac} (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M)
    (side : Side) (k : Fin cap) (c : Fin side.coords) :
    localAtDealer A rq s sA sB 0 side k c = Engine.Adder.local₁ (dealerCoord A rq s sA sB side k c).1
      (dealerCoord A rq s sA sB side k c).2.2.1 := by
  simp [localAtDealer, localOf]

theorem localAtDealer_one {F : Field₂} {M : EtaMac} (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M)
    (side : Side) (k : Fin cap) (c : Fin side.coords) :
    localAtDealer A rq s sA sB 1 side k c = Engine.Adder.local₂ (dealerCoord A rq s sA sB side k c).2.1
      (dealerCoord A rq s sA sB side k c).2.2.2 (Engine.Adder.dealt side.shape (dealerCoord A rq s sA sB side k c).1
        (dealerCoord A rq s sA sB side k c).2.1 (dealerCoord A rq s sA sB side k c).2.2.1
        (dealerCoord A rq s sA sB side k c).2.2.2) := by
  simp [localAtDealer, localOf, dealtOf]

theorem dealerHolds : DealerHolds := by
  intro F M A rq s sA sB
  rw [lanes.2.1 rq _ _ dealerShape (families_shaped (localAtDealer A rq s sA sB 0) 0 (fun _ _ _ _ => 0)
      (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)).1
    (families_shaped (localAtDealer A rq s sA sB 1) 0 (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)).2.1]
  intro side k _ c
  rw [localAtDealer_zero, localAtDealer_one]
  exact (Engine.Adder.honestHolds side.shape _ _ 0 _ _ (shape_ok side) (w_lt_b side)).1

/-! ## An honest signer -/

section Signer
variable {F : Field₂} {M : EtaMac} (I : Inputs F M) (P : Part F M) (st : RunState F M)

theorem nonceOpenings_of (h : 0 < I.rq.plan.fresh) : I.nonceOpenings = 16 := by
  simp [Inputs.nonceOpenings, h]

/-- A signer's half at place `p` of a coordinate of an item of the plan is its honest half there. -/
theorem myHalf_at (side : Side) (k : Fin cap) (hk : k.val < I.rq.plan.items side) (c : Fin side.coords) (p : ℕ)
    (hw : side.shape.w ≤ p) (hn : p < side.shape.n) :
    I.myHalf P st (I.openingOf side p) k (wide side c) =
      halfAt side.shape (I.loc P st side k c) (I.indices st side k c).2 (I.openedOn st side k c) p := by
  cases side with
  | nonce =>
    simp only [Plan.items] at hk
    have hN := nonceOpenings_of I (by omega)
    simp only [Side.shape, Side.n, Side.b] at hw hn
    have ho : I.openingOf .nonce p < I.nonceOpenings := by simp only [Inputs.openingOf, hN]; omega
    unfold Inputs.myHalf
    rw [if_pos ho, if_neg (by simp only [Plan.items]; omega), if_pos ho]
    have hc : (wide .nonce c).val < Side.coords .nonce := by simp [wide]
    rw [dif_pos hc]
    have e1 : (⟨(wide .nonce c).val, hc⟩ : Fin (Side.coords .nonce)) = c := Fin.ext rfl
    have e2 : 3 + I.openingOf .nonce p = p := by simp only [Inputs.openingOf]; omega
    rw [e1, e2]
  | commit =>
    simp only [Plan.items] at hk
    simp only [Side.shape, Side.n, Side.b] at hw hn
    have ho : ¬ I.openingOf .commit p < I.nonceOpenings := by simp only [Inputs.openingOf]; omega
    unfold Inputs.myHalf
    rw [if_neg ho, if_neg (by simp only [Plan.items]; omega), if_neg ho]
    have e1 : wide .commit c = c := Fin.ext rfl
    have e2 : 3 + (I.openingOf .commit p - I.nonceOpenings) = p := by simp only [Inputs.openingOf]; omega
    rw [e1, e2]

theorem opening_lt_total (side : Side) (k : Fin cap) (hk : k.val < I.rq.plan.items side) (p : ℕ)
    (hn : p < side.shape.n) : I.openingOf side p < I.total := by
  cases side with
  | nonce =>
    simp only [Plan.items] at hk
    have hN := nonceOpenings_of I (by omega)
    simp only [Side.shape, Side.n] at hn
    simp only [Inputs.openingOf, Inputs.total, hN]; omega
  | commit =>
    simp only [Side.shape, Side.n] at hn
    simp only [Inputs.openingOf, Inputs.total]; omega

theorem loc_one (side : Side) (k : Fin cap) (c : Fin side.coords) :
    (I.loc P st side k c).one = Engine.Adder.oneOf I.me := by
  unfold Inputs.loc localOf Engine.Adder.oneOf
  rcases Fin.exists_fin_two.1 ⟨I.me, rfl⟩ with h | h <;> rw [h] <;> simp [Engine.Adder.local₁, Engine.Adder.local₂]

theorem signerHolds : SignerHolds := by
  intro F M I P st hmine
  unfold Inputs.firstTables Inputs.secondTables
  rw [lanes.2.1 I.rq _ _ signerShape (families_shaped (I.loc P st) I.me (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => 0)).2.2.1
    (families_shaped (I.loc P st) I.me (fun s k c => (I.indices st s k c).2) (I.openedOn st)
      (I.sentOn st (decide (I.me = I.me)))).2.2.2]
  intro side k hk c
  simp only [decide_true]
  have hsent : ∀ p, side.shape.w ≤ p → p < side.shape.n →
      I.sentOn st true side k c p =
        halfAt side.shape (I.loc P st side k c) (I.indices st side k c).2 (I.openedOn st side k c) p := by
    intro p hw hn
    unfold Inputs.sentOn
    rw [hmine _ (opening_lt_total I side k hk p hn), myHalf_at I P st side k hk c p hw hn]
  refine (Engine.Adder.signerFixed side.shape I.me _ _ _ _ (shape_ok side) (w_lt_b side) (loc_one I P st side k c)).2 ?_
  intro p hw hn
  rw [hsent p hw hn]
  refine (bridge.1 side.shape _ _ _ (I.sentOn st true side k c) _ p fun q hq hwq => ⟨?_, hsent q hwq (by omega)⟩).2
  have : I.openedOn st side k c q = I.sentOn st true side k c q + I.sentOn st false side k c q := by
    simp [Inputs.openedOn, Inputs.opened, Inputs.sentOn]
  rw [this]
  generalize I.sentOn st true side k c q = x
  generalize I.sentOn st false side k c q = y
  revert x y; decide
end Signer
end Nunatak.Engine.Facts
