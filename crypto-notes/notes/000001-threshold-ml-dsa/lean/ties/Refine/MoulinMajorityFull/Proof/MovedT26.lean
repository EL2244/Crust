import Refine.MoulinMajorityFull.Proof.KeyRows
import Refine.MoulinMajorityFull.Proof.MovedSpec
open Common
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Finset Shared.Games Moulin.Proof MoulinMajority

theorem t26_row (d : moved.Moved) (w : alloc.vec.Vec (Array I16 1280#usize)) (y : Slice field.Fp)
    (yq : Slice field.Fq) (g : Weights) (sum Y : Vals) (l : Fin 21)
    (hg : ∀ i : Fin 1280, weightAt w l i = ((g l i).val : ℤ) - 128)
    (hdq : ∀ i < 1280, valAt fqOf d.dq.val i = narrowQ (sum i).1) (hdb : valAt fpOf d.db.val l = (sum (1280 + l)).1)
    (hdw : ∀ k < 1301, valAt fqOf d.dw.val k = (sum k).2)
    (hy : valAt fpOf y.val l = (Y (2 + l)).1) (hyq : valAt fqOf yq.val l = (Y l).2) :
    T26Holds d w y yq l ↔
      ((((Y (2 + l)).1 - (sum (1280 + l)).1).valMinAbs - weigh g (fun i => (sum i).1.valMinAbs) l : ℤ) : Fq) =
        (Y l).2 + (rowsOn g sum l).2 := by
  have e1 : ∑ i ∈ range 1280, (weightAt w l i : Fq) * valAt fqOf d.dq.val i =
      ∑ i : Fin (5 * 256), ((((g l i).val : ℤ) - 128 : ℤ) : Fq) * narrowQ (sum i).1 := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg i, hdq i i.isLt]
  have e2 : ∑ i ∈ range 1280, (weightAt w l i : Fq) * valAt fqOf d.dw.val i + valAt fqOf d.dw.val (1280 + l) =
      (rowsOn g sum l).2 := by
    rw [rowsOn_snd g sum l l.isLt, Finset.sum_range, hdw (1280 + l) (by omega)]
    refine congrArg (· + (sum (1280 + l)).2) (Finset.sum_congr rfl fun i _ => ?_)
    rw [hg i, hdw i (by omega), Fin.ofNat_val_eq_self]
  unfold T26Holds
  rw [hy, hdb, hyq, e1, ← e2]
  exact t26_row_iff g l _ (fun i => (sum i).1) _

theorem t26_iff (d : moved.Moved) (w : alloc.vec.Vec (Array I16 1280#usize)) (y : Slice field.Fp)
    (yq : Slice field.Fq) (g : Weights) (sum Y : Vals)
    (hg : ∀ l (hl : l < 21) i (hi : i < 1280), weightAt w l i = ((g ⟨l, hl⟩ ⟨i, by omega⟩).val : ℤ) - 128)
    (hdq : ∀ i < 1280, valAt fqOf d.dq.val i = narrowQ (sum i).1) (hdb : ∀ l < 21, valAt fpOf d.db.val l = (sum (1280 + l)).1)
    (hdw : ∀ k < 1301, valAt fqOf d.dw.val k = (sum k).2)
    (hy : ∀ l < 21, valAt fpOf y.val l = (Y (2 + l)).1) (hyq : ∀ l < 21, valAt fqOf yq.val l = (Y l).2) :
    (∀ l < 21, T26Holds d w y yq l) ↔ ∀ l : Fin 21,
      ((((Y (2 + l)).1 - (sum (1280 + l)).1).valMinAbs - weigh g (fun i => (sum i).1.valMinAbs) l : ℤ) : Fq) =
        (Y l).2 + (rowsOn g sum l).2 := by
  have row (l : Fin 21) := t26_row d w y yq g sum Y l (fun i => hg l l.isLt i i.isLt) hdq (hdb l l.isLt) hdw
    (hy l l.isLt) (hyq l l.isLt)
  constructor
  · intro h l
    exact (row l).1 (h l.val l.isLt)
  · intro h l hl
    exact (row ⟨l, hl⟩).2 (h ⟨l, hl⟩)

end Refine.MoulinMajorityFull
