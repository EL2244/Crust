import MoulinMajority.Proof.Packed.FindRunRead
import MoulinMajority.Proof.Packed.ProgPlan
import MoulinMajority.Witness.PackedCoordinator.ShowEleven
open Moulin
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset MoulinMajority Moulin.Proof Shared.Games
variable {G : Setup}

theorem held_apply (c : Affine) (y : Fp) (v : Dealt) : (c + y • (1 : Affine)) v = c v + y := by
  show c v + y • (1 : Fp) = c v + y
  rw [smul_eq_mul, mul_one]

theorem falseM (run : TrueRun) (causal : Causal) (sizes : Sizes) (shapes : Shapes) (splits : Splits) : FalseM := by
  intro G t ht r T δ i u hF hi hu hun hmet
  have hk := ht.packed
  have hs := sizes G t ht
  have hT : 0 < attemptGroups t := by have := hs.units.2.2.1; omega
  have hkp : 0 < t.slots := Nat.pos_of_ne_zero hk
  have htrue := Wit.true_all ht causal run hs hF.2.1 hun
  have hmet0 := (run G t ht _ _ 17 (by omega) htrue hun).2.2 (by omega)
  have h3 : Test t (Wit.γOf t r T δ) 3 := htrue.audited (by omega)
  have h3' : Test t (γM t r T δ i (Pi.single (2 * attemptGroups t) (u, 0))) 3 := by
    rw [test_three, γM_low (by omega)]; exact h3
  obtain ⟨-, M0, -⟩ := (splits G t ht _ _ (shapes G t ht _ h3)).1 hmet0
  obtain ⟨-, M1, -⟩ := (splits G t ht _ _ (shapes G t ht _ h3')).1 hmet
  have e0 := M0.ties 0 (by omega) 0 hkp
  have e1 := M1.ties 0 (by omega) 0 hkp
  rw [e0] at e1
  simp only [got, add_zero, if_neg (show ¬ (2 * attemptGroups t < 2 * attemptGroups t) from lt_irrefl _), γM_low (show 3 ≤ 10 by omega)] at e1
  rw [held_apply, held_apply] at e1
  have e2 := add_left_cancel e1
  rw [word_moved hi, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hkp] at e2
  simp only [Pi.single_eq_same] at e2
  have := Tru.weight_ne ht hi
  rw [slotAt, if_pos rfl] at e2
  exact mul_ne_zero this hu (by linear_combination -e2)
end MoulinMajority.Packed.CoordinatorWitness.Show
