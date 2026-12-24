import Refine.Registry.Proof.RowsParts

/-! # The 36 rows of a matrix in each half -/

noncomputable section
namespace Refine.Registry
open Aeneas Aeneas.Std Aeneas.Std.WP Result aggregate_registry ControlFlow Rust

theorem entry_spec (m : aggregate_digest.matrix.KeyMatrix) (i : Usize) (hi : i.val < 36) :
    Array.index_usize m.entries i ⦃ a => a = m.entries.val[i.val]! ⦄ := by
  step*
  rw [getElem!_pos m.entries.val i.val (by scalar_tac)]; simp_all

/-- The residues of the matrix's values, in the order of its entries. -/
def Residues (m : aggregate_digest.matrix.KeyMatrix) (Q : ℕ) (L : List Row32) : Prop :=
  L.length = 36 ∧ ∀ j < 36, ∀ u < 256, (L[j]!).val[u]!.val = ((m.entries.val[j]!).val[u]!).val % Q

theorem push_matrix_spec (r : rows.Rows) (m : aggregate_digest.matrix.KeyMatrix)
    (h1 : r.first.val.length + 36 ≤ Usize.max) (h2 : r.second.val.length + 36 ≤ Usize.max) :
    rows.push_matrix r m ⦃ r' => r'.keys = r.keys ∧ ∃ F S, r'.first.val = r.first.val ++ F ∧
      r'.second.val = r.second.val ++ S ∧ Residues m q0 F ∧ Residues m q1 S ⦄ := by
  unfold rows.push_matrix rows.push_matrix_loop
  have h36 : rows.MATRIX_ROWS = 36#usize := by simp [rows.MATRIX_ROWS]
  rw [h36]
  refine Base.range_loop _ 36#usize (fun k (r' : rows.Rows) => r'.keys = r.keys ∧ ∃ F S,
      r'.first.val = r.first.val ++ F ∧ r'.second.val = r.second.val ++ S ∧ F.length = k ∧ S.length = k ∧
      ∀ j < k, ∀ u < 256, (F[j]!).val[u]!.val = ((m.entries.val[j]!).val[u]!).val % q0 ∧
        (S[j]!).val[u]!.val = ((m.entries.val[j]!).val[u]!).val % q1) _ ?_ ?_ 0#usize _ (by scalar_tac)
    ⟨rfl, [], [], by simp, by simp, rfl, rfl, fun j h => by simp at h⟩
  · intro k it it' s hk ⟨hkeys, F, S, e1, e2, l1, l2, p⟩ hx
    simp only [rows.push_matrix_loop.body, aggregate_digest.matrix.KeyMatrix.impl.entries, hx, bind_tc_ok]
    step with entry_spec m k (by scalar_tac) as ⟨a, ha⟩
    step with residues_spec 8380417#u64 a (by simp) (by simp) as ⟨b, hb⟩
    step as ⟨v, hv⟩
    step with entry_spec m k (by scalar_tac) as ⟨a', ha'⟩
    step with residues_spec 8257537#u64 a' (by simp) (by simp) as ⟨c, hc⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, hkeys, F ++ [b], S ++ [c], by simp [hv, e1], by simp [hw, e2], by simp [l1], by simp [l2],
      fun j hj u hu => ?_⟩
    by_cases e : j = k.val
    · subst e
      rw [getElem!_pos (F ++ [b]) k.val (by simp [l1]), List.getElem_append_right (by simp [l1]),
        getElem!_pos (S ++ [c]) k.val (by simp [l2]), List.getElem_append_right (by simp [l2])]
      simp only [l1, l2, Nat.sub_self, List.getElem_cons_zero]
      refine ⟨by rw [hb u hu, ha], by rw [hc u hu, ha']⟩
    · rw [getElem!_pos (F ++ [b]) j (by simp [l1]; omega), List.getElem_append_left (by omega),
        ← getElem!_pos F j (by omega), getElem!_pos (S ++ [c]) j (by simp [l2]; omega), List.getElem_append_left (by omega),
        ← getElem!_pos S j (by omega)]
      exact p j (by omega) u hu
  · intro it it' s ⟨hkeys, F, S, e1, e2, l1, l2, p⟩ hx
    simp only [rows.push_matrix_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hkeys, F, S, e1, e2, ⟨l1, fun j hj u hu => (p j hj u hu).1⟩,
      ⟨l2, fun j hj u hu => (p j hj u hu).2⟩⟩

end Refine.Registry
