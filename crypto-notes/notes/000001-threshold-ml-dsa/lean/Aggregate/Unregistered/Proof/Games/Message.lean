import Aggregate.Outer.Proof.MessageClaim.Top
import Aggregate.Unregistered.Proof.Key.LinkPt
import Aggregate.Unregistered.Statement.Games.Message
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.ClaimFold

open Finset Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim

namespace Aggregate.Circuit.Unregistered.Gm

section Parts
variable {E : Type} [Field E]

theorem ptList_ty (X : E) (n k : ℕ) (L : ℕ → List Row) : ∀ a ∈ ptList X n k L, a.ty = 14 := by
  intro a ha
  simp only [ptList, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨_, _, _, _, _, _, rfl⟩ := ha
  rfl

theorem seventh_col (n c : ℕ) (cs cw : ℕ → E) :
    (claimAt n c cs cw).col = pad (n + 2) fun b => if b < 2 then bits c b else cs (b - 2) := by
  funext i
  by_cases h1 : i < 2 <;> by_cases h2 : i < n + 2 <;>
    simp only [claimAt, pad, bits, bit, Each.el, h1, h2, if_true, if_false] <;> omega

theorem seventh_row (n c : ℕ) (cs cw : ℕ → E) : (claimAt n c cs cw).row = pad 18 (pad 13 cw) := by
  funext i
  by_cases h1 : i < 13 <;> by_cases h2 : i < 18 <;>
    simp only [claimAt, pad, h1, h2, if_true, if_false] <;> omega

theorem seventh_ty (n c : ℕ) (cs cw : ℕ → E) : (claimAt n c cs cw).ty = bits 14 := by
  funext i
  simp only [claimAt, bits, bit, Each.el]

variable [CharP E 2]

theorem pt_list_point (X : E) (MU M n k : ℕ) (L : ℕ → List Row) (col row sel ty : ℕ → E) :
    entrySum MU M (ptList X n k L) (point MU M col row sel ty) = ptAt X MU M n k L ⟨col, row, sel, ty⟩ := by
  rw [entrySum_point]
  simp only [ptList, ptAt, sum_map_flatMap, List.map_map, sum_map_range, Function.comp_def]
  rfl

theorem pt_off (X : E) (MU M n k : ℕ) (L : ℕ → List Row) (col row sel ty : ℕ → E) (h : ty 1 = 0 ∨ ty 2 = 0) :
    entrySum MU M (ptList X n k L) (point MU M col row sel ty) = 0 := by
  have z : eqN 4 ty 14 = 0 := by
    rcases h with h | h
    · exact eqN_zero 4 _ 14 1 (by norm_num) (by decide) h
    · exact eqN_zero 4 _ 14 2 (by norm_num) (by decide) h
  rw [entrySum_point]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  rw [weigh, ptList_ty X n k L a ha, z, zero_mul, zero_mul, zero_mul, zero_mul]

theorem seventh_pt (X : E) (MU M n k c : ℕ) (L : ℕ → List Row) (cs cw : ℕ → E) (hk : k ≤ 4) (hc : c < k)
    (hMU : n + 2 ≤ MU) (hM : 13 ≤ M) :
    entrySum MU M (ptList X n k L) (point MU M (claimAt n c cs cw).col (claimAt n c cs cw).row
      (claimAt n c cs cw).sel (claimAt n c cs cw).ty) = pt X n (L c) cs cw := by
  rw [pt_list_point]
  exact Link.selects X MU M n k L hk hMU hM c hc cs cw

theorem seventh_key (MU M n mu sl cut c : ℕ) (key : List (Entry E)) (h : KeyOk MU n mu sl cut key)
    (cs cw : ℕ → E) :
    entrySum MU M key (point MU M (claimAt n c cs cw).col (claimAt n c cs cw).row
      (claimAt n c cs cw).sel (claimAt n c cs cw).ty) = 0 := by
  rw [seventh_col, seventh_ty]
  exact key_off MU M n mu sl cut key h _ _ _

end Parts

theorem message_k : SixthKStmt := by
  intro E _ _ X MU M Cz n k mu sl cut key L c lf hk hc hn h20 hCz hM hkey
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
  · have e6 : claimK MU M Cz n c lf 6 = (point MU M (claimAt n c lf.cs lf.cw).col (claimAt n c lf.cs lf.cw).row
        (claimAt n c lf.cs lf.cw).sel (claimAt n c lf.cs lf.cw).ty, lf.Pv) := by
      simp only [claimK, show ¬ (6 < 2) by omega, show ¬ (6 < 6) by omega, if_false]
    rw [e6]
    simp only [Iop.ClaimFold.Holds, tableK]
    rw [seventh_pt X MU M n k c L lf.cs lf.cw hk hc (by omega) (by omega),
      seventh_key MU M n mu sl cut c key hkey, zero_add]
    exact eq_comm
  · have : entrySum MU M (ptList X n k L) (claimK MU M Cz n c lf i).1 = 0 := by
      interval_cases i <;> simp only [claimK] <;> norm_num <;> apply pt_off <;> simp [bits, bit] <;> decide
    simp only [Iop.ClaimFold.Holds, tableK, this, add_zero]
  · interval_cases i
    · simp only [claimK]; norm_num
      exact held_point MU M Cz 20 _ _ _ _ h20 (by simp [bits, bit]; decide)
    · simp only [claimK]; norm_num
      exact held_point MU M Cz 20 _ _ _ _ h20 (by simp [bits, bit]; decide)
    all_goals first
      | (simp only [claimK]; norm_num; exact held_point MU M Cz Cz _ _ _ _ le_rfl (by simp [bits, bit]; decide))
      | (simp only [claimK, show ¬ (6 < 2) by omega, show ¬ (6 < 6) by omega, if_false]
         rw [seventh_col, seventh_row, seventh_ty]
         exact held_point MU M Cz (n + 2) _ _ _ _ hn (by simp [bits, bit]; decide))

end Aggregate.Circuit.Unregistered.Gm
