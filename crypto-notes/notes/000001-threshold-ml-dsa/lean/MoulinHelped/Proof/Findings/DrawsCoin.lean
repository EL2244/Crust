import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Proof.Soundness.FamPlan
import MoulinHelped.Proof.Soundness.FamShift
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem shift_count {α : Type} [AddGroup α] [Fintype α] [DecidableEq α] (a : α) (T : Finset α) :
    #(univ.filter fun x => a + x ∈ T) ≤ #T := by
  have sub : (univ.filter fun x => a + x ∈ T) ⊆ T.image fun y => -a + y := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact mem_image.2 ⟨a + x, hx, by rw [← add_assoc, neg_add_cancel, zero_add]⟩
  exact (card_le_card sub).trans card_image_le

theorem count_of_imp {α : Type} [AddGroup α] [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P] (a : α)
    (T : Finset α) (h : ∀ y, P y → a + y ∈ T) : #(univ.filter P) ≤ #T := by
  refine (card_le_card (t := univ.filter fun y => a + y ∈ T) fun y hy => ?_).trans (shift_count a T)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  exact h y hy

def coinSpike (P : Plan) : Kp →+ Vals where
  toFun x := Stop.spike P 2 (x, 0)
  map_zero' := Stop.spike_zero P 2
  map_add' x y := by
    funext n
    simp only [Stop.spike, show (2 : ℕ) < 3 by norm_num, if_true, Pi.add_apply]
    split_ifs
    · ext
      · simp only [narrow, Engine.nth, map_add, Prod.fst_add]
        split_ifs <;> simp
      · simp
    · simp

theorem coin_shift {t : Task G} (P : Plan) (hc : P.signs + P.masks + 24 ≤ (P.count t false).1) (d : Dealt) (x : Kp) :
    ofCoords (fun c : Fin 8 => d false (P.signs + P.masks + 16 + c) + (cut (P.count t false) (coinSpike P x)
      (P.signs + P.masks + 16 + c)).1) = ofCoords (fun c : Fin 8 => d false (P.signs + P.masks + 16 + c)) + x := by
  have e : (fun c : Fin 8 => d false (P.signs + P.masks + 16 + c) + (cut (P.count t false) (coinSpike P x)
      (P.signs + P.masks + 16 + c)).1) = (fun c : Fin 8 => d false (P.signs + P.masks + 16 + c)) + Check.coords x := by
    funext c
    have hlt : P.signs + P.masks + 16 + (c : ℕ) < (P.count t false).1 := by omega
    simp only [cut, if_pos hlt, Pi.add_apply]
    congr 1
    show (Stop.spike P 2 (x, 0) (P.signs + P.masks + 16 + c)).1 = Check.coords x c
    simpa using Stop.spike_at P (v := 2) (by norm_num) x c
  rw [e, map_add]
  congr 1
  exact Check.coords.symm_apply_apply x

def coinSpikeV (P : Plan) : (Fin 8 → Fp) →+ Vals := (coinSpike P).comp ofCoords.toLinearMap.toAddMonoidHom

theorem card_vals4 : Fintype.card (Fin 8 → Fp) = Moulin.P ^ 8 := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem coin_bad_count (P : Plan) (t : Task G) (hc : P.signs + P.masks + 24 ≤ (P.count t false).1) (e : ℕ → Fp) :
    #(univ.filter fun y : Fin 8 → Fp => ∃ e' ∈ Icc 1 P.k2, ofCoords (fun c : Fin 8 =>
      e (P.signs + P.masks + 16 + c) + (cut (P.count t false) (coinSpikeV P y) (P.signs + P.masks + 16 + c)).1) =
        (e' : Kp)) ≤ P.k2 := by
  have hs := coin_shift (t := t) P hc (fun _ n => e n)
  have hinv' : ∀ w : Fin 8 → Fp, Check.coords (ofCoords w) = w := Check.coords.apply_symm_apply
  have hiff : ∀ y : Fin 8 → Fp, (∃ e' ∈ Icc 1 P.k2, ofCoords (fun c : Fin 8 =>
      e (P.signs + P.masks + 16 + c) + (cut (P.count t false) (coinSpikeV P y) (P.signs + P.masks + 16 + c)).1) =
        (e' : Kp)) → (fun c : Fin 8 => e (P.signs + P.masks + 16 + c)) + y ∈ (Icc 1 P.k2).image fun e' : ℕ => Check.coords (e' : Kp) := by
    intro y ⟨e', he', h⟩
    have e1 := hs (ofCoords y)
    refine mem_image.2 ⟨e', he', ?_⟩
    rw [← h]
    change Check.coords (ofCoords fun c : Fin 8 => e (P.signs + P.masks + 16 + c) + (cut (P.count t false) (coinSpike P (ofCoords y))
      (P.signs + P.masks + 16 + c)).1) = _
    rw [e1, map_add, hinv', hinv']
  have key := @count_of_imp (Fin 8 → Fp) _ _ _ _ (fun _ => Classical.propDecidable _) _
    ((Icc 1 P.k2).image fun e' : ℕ => Check.coords (e' : Kp)) hiff
  exact key.trans (card_image_le.trans (by rw [Nat.card_Icc]; omega))

end MoulinHelped.Find
