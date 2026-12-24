import Refine.MoulinMajorityFull.Proof.BatchEarlyThree
import Refine.MoulinMajorityFull.Proof.KeyRunOnSquares
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup}

theorem afterTakes_boarding (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Moulin.Fp) (k : ℕ) (ys : Ys) :
    (afterTakes (startOf sz pts0 pt) k).boarding ys =
      (List.range sz.signs.val).map fun j => (startOf sz pts0 pt).val ys j * (startOf sz pts0 pt).val ys j := by
  unfold afterTakes startOf; split <;> simp [Prog.take, Prog.boarding, Prog.start, Prog.added]

theorem start_val_batch {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {t : MoulinMajority.Task G} (htb : t = .batch S key K) {i : Party G}
    {o : PartyState G} {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) {pts0 : dealt.Points}
    (hpts : Key.DealtAt t i o pts0 ∨ (pts0.plain : alloc.vec.Vec field.Fp).val = []) (ys : Ys) {j : ℕ}
    (hj : j < sizesDealt sz false) :
    (startOf sz pts0 (Key.ptsG t i o)).val ys j = (t.plan.points t i o false j).1 := by
  obtain ⟨hsg, hma, -⟩ := hsz
  have hd : sizesDealt sz false = t.plan.signs + t.plan.masks := by simp [sizesDealt, hsg, hma]
  have hcount : sizesDealt sz false ≤ (t.plan.count t false).1 := by
    rw [hd]; subst htb; simp only [Plan.count, Bool.false_eq_true, if_false]; omega
  unfold startOf
  split
  · simp [Prog.start, Prog.dealtVal, hj, Key.ptsG, Key.plainTw, Key.rd_tab, show j < _ from lt_of_lt_of_le hj hcount]
  · next e =>
    rcases hpts with hpts | hpts
    · obtain ⟨-, -, hp⟩ := hpts
      split_ifs at hp with hdl
      · obtain ⟨⟨hl, hv⟩, -⟩ := hp
        have hjl : j < (pts0.plain : alloc.vec.Vec field.Fp).val.length := by rw [hl]; exact lt_of_lt_of_le hj hcount
        simp only [Prog.start, Prog.dealtVal, Bool.false_eq_true, ↓reduceIte, hj, Prog.ptsOf, Nat.zero_add]
        rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
        exact (hv j hjl).2
      · exact absurd hp e
    · exact absurd hpts e
theorem three_body {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {t : MoulinMajority.Task G} (htb : t = .batch S key K) {i : Party G}
    {o : PartyState G} {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) {pts0 : dealt.Points}
    (hpts : Key.DealtAt t i o pts0 ∨ (pts0.plain : alloc.vec.Vec field.Fp).val = []) :
    (showBody t i o 3 (afterTakes (startOf sz pts0 (Key.ptsG t i o)) (5632 * K))).sum =
      o.padded t i 3 t.plan.signs (fun n => t.plan.eval t i o (cell false n) ^ 2) := by
  have hsz' := hsz
  rw [htb] at hsz'
  obtain ⟨-, -, -, hw⟩ := three_ready hsz' pts0 (Key.ptsG t i o)
  rw [← htb] at hw
  simp only [showBody]
  rw [hw]
  refine Key.padded_congr t i o 3 _ fun j hj => ?_
  have hsg : sz.signs.val = t.plan.signs := hsz.1
  rw [afterTakes_boarding, List.getD_eq_getElem _ _ (by simp [hsg]; exact hj), List.getElem_map, List.getElem_range,
    start_val_batch htb hsz hpts _ (by simp only [sizesDealt, Bool.false_eq_true, if_false]; omega), sq]
  rfl
end Refine.MoulinMajorityFull.Batch
