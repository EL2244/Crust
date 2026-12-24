import Refine.GlazeNamed.Proof.Game.EarlyReveal
/-! # Lemmas for Commit: pairs and padded cells -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

open Function
variable {G : Game} {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {i : Party G.ρ}

theorem flat_pairOf (y : List R) : Flat y (pairOf y) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem padList_add (ten) (w : Common.Vec 6 Fq) (y : Pad 11) :
    List.zipWith (fun c r => (c + r) % 2 ^ width ten) (padList ten (JointTest.cellsAt ten w)) (padList ten y) =
      padList ten (JointTest.cellsAt ten w + y) := by
  refine eq_padList (by rw [List.length_zipWith, padList_length, padList_length, min_self]) fun t => ?_
  have a := padList_get ten (JointTest.cellsAt ten w) t
  have b := padList_get ten y t
  have la := padList_length ten (JointTest.cellsAt ten w)
  have lb := padList_length ten y
  generalize padList ten (JointTest.cellsAt ten w) = u at a la
  generalize padList ten y = v at b lb
  have ht := t.isLt
  rw [getElem!_pos _ _ (by omega)] at a b
  rw [getElem!_pos _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith, a, b, Pi.add_apply]
  cases ten <;> simp only [cellVal, width, JointTest.cellsAt, if_true, Bool.false_eq_true, if_false, ZMod.val_add, ZMod.val_natCast] <;> omega

end Refine.Glaze.Play
