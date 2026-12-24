import Ml87.Glaze.Joined.Proof.Argument.Mixes
-- A copy of `Glaze.Joined.Proof.Argument.Points` at the constants of ML-DSA-87.
/-! # The five points -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {κ : Kind}

/-- The lists of five distinct values in `S`. -/
def apart {α : Type} (S : Finset α) : Finset (Fin 5 → α) := univ.map ⟨fun (f : Fin 5 ↪ S) i => (f i : α), fun _ _ h => DFunLike.ext _ _ fun i => Subtype.ext (congrFun h i)⟩
theorem mem_apart {α : Type} {S : Finset α} {e : Fin 5 → α} : e ∈ apart S ↔ Injective e ∧ ∀ i, e i ∈ S := by
  refine mem_map.trans ⟨?_, fun h => ⟨⟨fun i => ⟨e i, h.2 i⟩, fun _ _ x => h.1 (congrArg Subtype.val x)⟩, mem_univ _, rfl⟩⟩
  rintro ⟨f, -, rfl⟩
  exact ⟨Subtype.val_injective.comp f.injective, fun i => (f i).2⟩
theorem card_apart {α : Type} (S : Finset α) : #(apart S) = (#S).descFactorial 5 := by
  rw [apart, card_map, card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]

theorem card_from {n : ℕ} [NeZero n] (a : ℕ) : n - a ≤ #{x : ZMod n | a ≤ x.val} := by
  rw [← Nat.card_Ico]
  refine card_le_card_of_injOn Nat.cast (fun x hx => ?_) fun x hx y hy e => ?_
  · have := mem_Ico.1 (mem_coe.1 hx)
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [ZMod.val_cast_of_lt this.2]; exact this.1⟩)
  · rw [← ZMod.val_cast_of_lt (mem_Ico.1 (mem_coe.1 hx)).2, e, ZMod.val_cast_of_lt (mem_Ico.1 (mem_coe.1 hy)).2]

theorem given_holds {α : Type} [Fintype α] [Nonempty α] {T : α → Prop} (G : Finset α) (hG : ∀ w, w ∈ G ↔ T w) (some : G.Nonempty) {w}
    (hw : w ∈ (given (Common.unif α) T).support) : T w := by
  rw [JointTest.Proof.given_unif _ G hG some, PMF.support_uniformOfFinset] at hw; exact (hG w).1 hw
theorem count_roots : Nat.descFactorial 58 5 ^ 10 * 2 ^ 1984 ≤ (256 * (prime - 2 ^ 20).descFactorial 5) ^ 10 := by decide +kernel

/-- The work rarely ends with five roots of a polynomial of degree 58 that is not zero. -/
theorem five_roots {f : Score[X]} (ne : f ≠ 0) (d : f.natDegree ≤ 58) :
    mean (given (Common.unif (Fin 256 × (Fin 5 → Score))) fun e => Injective e.2 ∧ ∀ i, 2 ^ 20 ≤ (e.2 i).val) (fun e => ind (e.1 = 0 ∧ ∀ i, f.eval (e.2 i) = 0)) ≤
      .ofReal (2 ^ (-198.4 : ℝ)) := by
  have pos : 0 < 256 * (prime - 2 ^ 20).descFactorial 5 := by decide +kernel
  have le : 256 * (prime - 2 ^ 20).descFactorial 5 ≤ #((univ : Finset (Fin 256)) ×ˢ apart {x : Score | 2 ^ 20 ≤ x.val}) := by
    rw [card_product, card_univ, Fintype.card_fin, card_apart]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le _ (card_from _))
  have iff (w : Fin 256 × (Fin 5 → Score)) : w ∈ (univ : Finset (Fin 256)) ×ˢ apart {x : Score | 2 ^ 20 ≤ x.val} ↔ Injective w.2 ∧ ∀ i, 2 ^ 20 ≤ (w.2 i).val := by
    simp only [mem_product, mem_univ, true_and, mem_apart, mem_filter]
  refine (mean_ind_mono _ fun w hw h => mem_product.2 ⟨mem_singleton.2 h.1, mem_apart.2 ⟨?_, fun i => Multiset.mem_toFinset.2 ((mem_roots ne).2 (h.2 i))⟩⟩).trans
    ((given_mem _ iff pos le ({0} ×ˢ apart f.roots.toFinset)).trans (le_trans (ENNReal.div_le_div_right ?_ _) (ratio_le pos count_roots (by norm_num))))
  · exact (given_holds _ iff (card_pos.1 (pos.trans_le le)) hw).1
  · rw [card_product, card_singleton, one_mul, card_apart]
    exact_mod_cast Nat.descFactorial_le 5 ((Multiset.toFinset_card_le _).trans ((card_roots' f).trans d))

theorem points : Points := by
  refine fun Γ κ t col γ q => ⟨fun e ⟨u, h⟩ j => ?_, fun ⟨j, ne⟩ n => ?_⟩
  · have row (r) := (congrFun h (rowCol r)).trans (solved_row ..)
    simp only [gap, eval_sub, eval_add, eval_maskOf, eval_spread]
    rw [h, maskOf_solved, sub_sub_cancel, sub_eq_zero]
    simp only [row]
  · exact (mean_ind_mono _ fun e _ h => ⟨h.1, fun i => h.2 i j⟩).trans (five_roots ne (natDegree_gap ..))

end Glaze.Game.Joined.Argument
