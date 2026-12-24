import WordProgramProof.VerifierText
import TowerProofs.NlTensors
/-! Values of the tables. -/
open Finset
namespace TowerProofs.SlotPrograms
open ReferenceVerifier
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell}
theorem D_sT (n f) : C.D (sT n f) = ∑ i ∈ range n, C.D (f i) := by rw [sT, Cx.D_sm, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]; rfl
theorem ga_tb' (n f i) : ga (tb n f) i = if i < n then f i else 0 := by unfold ga tb; split <;> simp [*]
theorem ga_tb {n f i} (h : i < n) : ga (tb n f) i = f i := (ga_tb' ..).trans (if_pos h)
theorem ga_arr (l : LV) (i) : ga l.toArray i = g l i := by simp [ga, g]
theorem ten_eqT : ∀ (l : List Q), ∀ i < 2 ^ l.length, TowerProofs.ten (l.map fun x => (x + 1, x)) i = eqT l i
  | [], i, h => by simp at h; simp [TowerProofs.ten, eqT, h]
  | x :: l, i, h => by rw [List.map_cons, TowerProofs.ten, eqT, ten_eqT l _ (Nat.div_lt_of_lt_mul (by rwa [List.length_cons, pow_succ'] at h)), CharTwo.sub_eq_add, add_comm x]
theorem D_eqs {r : LV} {a n} (h : a + n ≤ r.length) (k : n ≤ 128) : (eqs r a n).length = 2 ^ n ∧ ∀ i < 2 ^ n, C.D (g (eqs r a n) i) = eqT (sl (C.dl r) a n) i := by
  have l : (sl (C.dl r) a n).length = n := by simp [sl, Cx.dl]; omega
  have := Cx.bt_eq (C := C) (f := (sl r a n).map fun x => [x + 1, x]) (F := (sl (C.dl r) a n).map fun x => (x + 1, x))
    (by rw [show sl (C.dl r) a n = (sl r a n).map C.D by simp [sl, Cx.dl], List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact List.forall₂_same.2 fun _ _ => rfl) 7 0 n k (by simp [sl]; omega)
  exact ⟨this.1, fun i m => (this.2 i m).trans (by rw [List.drop_zero, List.take_of_length_le (by simp [l]), ten_eqT _ _ (l.symm ▸ m)])⟩
end TowerProofs.SlotPrograms
