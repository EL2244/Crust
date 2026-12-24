import Nunatak.Engine.Proof.Facts.Dealer
import Common.Tools.Mean
/-! # The restriction of the dealer's parts to the plan -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

section Restrict
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
variable {F : Field₂} {M : EtaMac} (rq : Request)

theorem restrictOne_add (x y : PartOne F M) :
    PartOne.restrict rq (x + y) = PartOne.restrict rq x + PartOne.restrict rq y := by
  unfold PartOne.restrict
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  funext a
  show (if a.val < rq.plan.attempts.length then x.2.2.2.2 a + y.2.2.2.2 a else 0) =
    (if a.val < rq.plan.attempts.length then x.2.2.2.2 a else 0) + (if a.val < rq.plan.attempts.length then y.2.2.2.2 a else 0)
  split_ifs <;> simp

theorem restrictOne_sub (x y : PartOne F M) :
    PartOne.restrict rq (x - y) = PartOne.restrict rq x - PartOne.restrict rq y := by
  unfold PartOne.restrict
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  funext a
  show (if a.val < rq.plan.attempts.length then x.2.2.2.2 a - y.2.2.2.2 a else 0) =
    (if a.val < rq.plan.attempts.length then x.2.2.2.2 a else 0) - (if a.val < rq.plan.attempts.length then y.2.2.2.2 a else 0)
  split_ifs <;> simp

theorem restrictOne_idem (x : PartOne F M) : PartOne.restrict rq (PartOne.restrict rq x) = PartOne.restrict rq x := by
  unfold PartOne.restrict
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  funext a
  show (if a.val < rq.plan.attempts.length then (if a.val < rq.plan.attempts.length then x.2.2.2.2 a else 0) else 0) =
    (if a.val < rq.plan.attempts.length then x.2.2.2.2 a else 0)
  split_ifs <;> rfl

theorem restrictTwo_add (x y : PartTwo F M) :
    PartTwo.restrict rq (x + y) = PartTwo.restrict rq x + PartTwo.restrict rq y := by
  unfold PartTwo.restrict
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
  · funext k c l
    show (if k.val < rq.plan.items .nonce ∧ Adder.Dealt (Side.shape .nonce) l then x.1.1 k c l + y.1.1 k c l else 0) =
      (if k.val < rq.plan.items .nonce ∧ Adder.Dealt (Side.shape .nonce) l then x.1.1 k c l else 0) +
        (if k.val < rq.plan.items .nonce ∧ Adder.Dealt (Side.shape .nonce) l then y.1.1 k c l else 0)
    split_ifs <;> simp
  · funext k c l
    show (if k.val < rq.plan.items .commit ∧ Adder.Dealt (Side.shape .commit) l then x.1.2 k c l + y.1.2 k c l else 0) =
      (if k.val < rq.plan.items .commit ∧ Adder.Dealt (Side.shape .commit) l then x.1.2 k c l else 0) +
        (if k.val < rq.plan.items .commit ∧ Adder.Dealt (Side.shape .commit) l then y.1.2 k c l else 0)
    split_ifs <;> simp
  · funext i v
    show (if v.val < Check.count (planShape rq).sum i.val then x.2.1 i v + y.2.1 i v else 0) =
      (if v.val < Check.count (planShape rq).sum i.val then x.2.1 i v else 0) +
        (if v.val < Check.count (planShape rq).sum i.val then y.2.1 i v else 0)
    split_ifs <;> simp
  · funext a
    show (if a.val < rq.plan.attempts.length then x.2.2.2.2.2 a + y.2.2.2.2.2 a else 0) =
      (if a.val < rq.plan.attempts.length then x.2.2.2.2.2 a else 0) + (if a.val < rq.plan.attempts.length then y.2.2.2.2.2 a else 0)
    split_ifs <;> simp

theorem restrictTwo_sub (x y : PartTwo F M) :
    PartTwo.restrict rq (x - y) = PartTwo.restrict rq x - PartTwo.restrict rq y := by
  unfold PartTwo.restrict
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
  · funext k c l
    show (if k.val < rq.plan.items .nonce ∧ Adder.Dealt (Side.shape .nonce) l then x.1.1 k c l - y.1.1 k c l else 0) =
      (if k.val < rq.plan.items .nonce ∧ Adder.Dealt (Side.shape .nonce) l then x.1.1 k c l else 0) -
        (if k.val < rq.plan.items .nonce ∧ Adder.Dealt (Side.shape .nonce) l then y.1.1 k c l else 0)
    split_ifs <;> simp
  · funext k c l
    show (if k.val < rq.plan.items .commit ∧ Adder.Dealt (Side.shape .commit) l then x.1.2 k c l - y.1.2 k c l else 0) =
      (if k.val < rq.plan.items .commit ∧ Adder.Dealt (Side.shape .commit) l then x.1.2 k c l else 0) -
        (if k.val < rq.plan.items .commit ∧ Adder.Dealt (Side.shape .commit) l then y.1.2 k c l else 0)
    split_ifs <;> simp
  · funext i v
    show (if v.val < Check.count (planShape rq).sum i.val then x.2.1 i v - y.2.1 i v else 0) =
      (if v.val < Check.count (planShape rq).sum i.val then x.2.1 i v else 0) -
        (if v.val < Check.count (planShape rq).sum i.val then y.2.1 i v else 0)
    split_ifs <;> simp
  · funext a
    show (if a.val < rq.plan.attempts.length then x.2.2.2.2.2 a - y.2.2.2.2.2 a else 0) =
      (if a.val < rq.plan.attempts.length then x.2.2.2.2.2 a else 0) - (if a.val < rq.plan.attempts.length then y.2.2.2.2.2 a else 0)
    split_ifs <;> simp

theorem restrictTwo_idem (x : PartTwo F M) : PartTwo.restrict rq (PartTwo.restrict rq x) = PartTwo.restrict rq x := by
  unfold PartTwo.restrict
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
  · funext k c l
    show (if k.val < rq.plan.items .nonce ∧ Adder.Dealt (Side.shape .nonce) l then
        (if k.val < rq.plan.items .nonce ∧ Adder.Dealt (Side.shape .nonce) l then x.1.1 k c l else 0) else 0) =
      (if k.val < rq.plan.items .nonce ∧ Adder.Dealt (Side.shape .nonce) l then x.1.1 k c l else 0)
    split_ifs <;> rfl
  · funext k c l
    show (if k.val < rq.plan.items .commit ∧ Adder.Dealt (Side.shape .commit) l then
        (if k.val < rq.plan.items .commit ∧ Adder.Dealt (Side.shape .commit) l then x.1.2 k c l else 0) else 0) =
      (if k.val < rq.plan.items .commit ∧ Adder.Dealt (Side.shape .commit) l then x.1.2 k c l else 0)
    split_ifs <;> rfl
  · funext i v
    show (if v.val < Check.count (planShape rq).sum i.val then
        (if v.val < Check.count (planShape rq).sum i.val then x.2.1 i v else 0) else 0) =
      (if v.val < Check.count (planShape rq).sum i.val then x.2.1 i v else 0)
    split_ifs <;> rfl
  · funext a
    show (if a.val < rq.plan.attempts.length then (if a.val < rq.plan.attempts.length then x.2.2.2.2.2 a else 0) else 0) =
      (if a.val < rq.plan.attempts.length then x.2.2.2.2.2 a else 0)
    split_ifs <;> rfl

theorem restrictOne_read (x pad : PartOne F M) :
    PartOne.restrict rq (PartOne.restrict rq (PartOne.restrict rq (x + pad)) - pad) = PartOne.restrict rq x := by
  rw [restrictOne_sub, restrictOne_idem, restrictOne_idem, restrictOne_add, add_sub_cancel_right]

theorem restrictTwo_read (x pad : PartTwo F M) :
    PartTwo.restrict rq (PartTwo.restrict rq (PartTwo.restrict rq (x + pad)) - pad) = PartTwo.restrict rq x := by
  rw [restrictTwo_sub, restrictTwo_idem, restrictTwo_idem, restrictTwo_add, add_sub_cancel_right]

theorem restrictOne_unif (x : PartOne F M) :
    (unif (PartOne F M)).map (fun pad => PartOne.restrict rq (x + pad)) = (unif (PartOne F M)).map (PartOne.restrict rq) := by
  rw [show (fun pad => PartOne.restrict rq (x + pad)) = PartOne.restrict rq ∘ (x + ·) from rfl, ← PMF.map_comp,
    unif_map_add]

theorem restrictTwo_unif (x : PartTwo F M) :
    (unif (PartTwo F M)).map (fun pad => PartTwo.restrict rq (x + pad)) = (unif (PartTwo F M)).map (PartTwo.restrict rq) := by
  rw [show (fun pad => PartTwo.restrict rq (x + pad)) = PartTwo.restrict rq ∘ (x + ·) from rfl, ← PMF.map_comp,
    unif_map_add]

theorem dealt_zero (S : Nunatak.Adder.Shape) (iA iB : ℕ) (sA sB : Nunatak.Adder.Seed S.n)
    (l : Nunatak.Adder.Slot S.n) (hl : ¬ Adder.Dealt S l) : Engine.Adder.dealt S iA iB sA sB l = 0 := by
  unfold Engine.Adder.dealt; rw [if_neg hl]

theorem dealtHalves_of (A : Mat) (s : Sid) (sA sB : Sid → Seed F M) (side : Side) (k : Fin cap) (c : Fin side.coords)
    (hk : k.val < rq.plan.items side) :
    dealtHalves A rq s sA sB side k c = dealtOf side.shape (dealerCoord A rq s sA sB side k c).1
      (dealerCoord A rq s sA sB side k c).2.1 (dealerCoord A rq s sA sB side k c).2.2.1
      (dealerCoord A rq s sA sB side k c).2.2.2 := by
  unfold dealtHalves; exact if_pos hk

theorem dealtHalves_not (A : Mat) (s : Sid) (sA sB : Sid → Seed F M) (side : Side) (k : Fin cap) (c : Fin side.coords)
    (hk : ¬ k.val < rq.plan.items side) : dealtHalves A rq s sA sB side k c = 0 := by
  unfold dealtHalves; exact if_neg hk

theorem dealtIn_restrict (A : Mat) (s : Sid) (sA sB : Sid → Seed F M) (two : PartTwo F M)
    (h : two.1 = (dealtHalves A rq s sA sB .nonce, dealtHalves A rq s sA sB .commit)) :
    Inputs.dealtIn (Sum.inr (PartTwo.restrict rq two) : Part F M) = dealtHalves A rq s sA sB := by
  funext side k c l
  cases side with
  | nonce =>
    show (if k.val < rq.plan.items .nonce ∧ Adder.Dealt (Side.shape .nonce) l then two.1.1 k c l else 0) = _
    rw [h]
    by_cases hk : k.val < rq.plan.items .nonce
    · by_cases hl : Adder.Dealt (Side.shape .nonce) l
      · rw [if_pos ⟨hk, hl⟩]
      · rw [if_neg (fun hh => hl hh.2)]
        rw [dealtHalves_of _ _ _ _ _ _ _ _ hk]
        exact (dealt_zero _ _ _ _ _ _ hl).symm
    · rw [if_neg (fun hh => hk hh.1)]
      rw [dealtHalves_not _ _ _ _ _ _ _ _ hk]
      rfl
  | commit =>
    show (if k.val < rq.plan.items .commit ∧ Adder.Dealt (Side.shape .commit) l then two.1.2 k c l else 0) = _
    rw [h]
    by_cases hk : k.val < rq.plan.items .commit
    · by_cases hl : Adder.Dealt (Side.shape .commit) l
      · rw [if_pos ⟨hk, hl⟩]
      · rw [if_neg (fun hh => hl hh.2)]
        rw [dealtHalves_of _ _ _ _ _ _ _ _ hk]
        exact (dealt_zero _ _ _ _ _ _ hl).symm
    · rw [if_neg (fun hh => hk hh.1)]
      rw [dealtHalves_not _ _ _ _ _ _ _ _ hk]
      rfl

theorem levels_restrict (two : PartTwo F M)
    (h : ∀ (i : Fin 5) (p : Fin 128), Check.count (planShape rq).sum i ≤ p.val → two.2.1 i p = 0) :
    (PartTwo.restrict rq two).2.1 = two.2.1 := by
  funext i v
  show (if v.val < Check.count (planShape rq).sum i.val then two.2.1 i v else 0) = two.2.1 i v
  split_ifs with hv
  · rfl
  · exact (h i v (by omega)).symm
end Restrict

theorem field_level_zero (F : Field₂) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (w : ℕ → F.E) (st₁ : Stream F) (pv : F.E)
    (pts : Fin 5 → F.E) (i : Fin 5) (p : Fin 128) (hp : Check.count pr.sum i ≤ p.val) :
    Check.Field.level F pr u v l₁ l₂ w st₁ pv pts i p = 0 := by
  simp only [Check.Field.level, Check.level]
  rw [if_neg (by omega)]

theorem planShape_eq (rq : Request) (L : (s : Side) → Fin cap → Fin s.coords → Local s.n) :
    (batchTables rq fun side k c => Engine.Adder.dealerRel₁ side.shape (L side k c)).1 = planShape rq ∧
    (batchTables rq fun side k c => Engine.Adder.dealerRel₂ side.shape (L side k c)).1 = planShape rq := by
  have z : (s : Side) → Fin cap → Fin s.coords → ℕ → Bit := fun _ _ _ _ => 0
  have h0 := lanes.1 rq _ dealerShape (families_shaped (fun s _ _ => ⟨fun _ => 0, fun _ => 0, 0⟩) 0 z z z).1
  refine ⟨?_, ?_⟩
  · rw [lanes.1 rq _ dealerShape (families_shaped L 0 z z z).1]; exact h0.symm
  · rw [lanes.1 rq _ dealerShape (families_shaped L 0 z z z).2.1]; exact h0.symm

theorem restrict : Restrict :=
  ⟨fun F M rq x y => ⟨restrictOne_add rq x y, restrictOne_sub rq x y, restrictOne_idem rq x⟩,
    fun F M rq x y => ⟨restrictTwo_add rq x y, restrictTwo_sub rq x y, restrictTwo_idem rq x⟩,
    fun F M rq x pad => restrictOne_read rq x pad, fun F M rq x pad => restrictTwo_read rq x pad,
    fun F M rq x => restrictOne_unif rq x, fun F M rq x => restrictTwo_unif rq x,
    fun F M A rq s sA sB two h => dealtIn_restrict rq A s sA sB two h, fun F M rq two h => levels_restrict rq two h,
    fun F pr u v l₁ l₂ w st₁ pv pts i p hp => field_level_zero F pr u v l₁ l₂ w st₁ pv pts i p hp,
    fun rq L => planShape_eq rq L⟩
end Nunatak.Engine.Facts
