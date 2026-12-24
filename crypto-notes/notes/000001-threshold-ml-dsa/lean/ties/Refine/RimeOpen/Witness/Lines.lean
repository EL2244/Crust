import Refine.RimeOpen.Witness.Nonces
import Refine.RimeOpen.Witness.Pieces
/-! # Each line of the open form has a toy run -/
namespace Rime.Tie.OpenTie.Witness
open Common Finset Rime.Open Rime.Lemmas.Sampler Rime.Tie.Witness Rime.Tie.Witness.Whole
attribute [local irreducible] gives floorOn gaussianSample
theorem counts : ∀ ℓ ∈ lines, 1022 < 2 ^ bits ℓ.t ∧ (∀ m : Fin ℓ.K, (live ℓ.K 0 m).val = 4 ↔ m.val = 0) ∧ (0 < ℓ.K ∧ ℓ.K ≤ 125) ∧
    (audited ℓ.K 0).length = 4 ∧ (((ℓ.t • (1022 : ℕ) : ZMod (2 ^ bits ℓ.t)).val * 2 ^ 13 + ℓ.t * 2 ^ 12 : ℕ) : Fq) = (q - 4097 * ℓ.t : ℕ) ∧
    (((((q - 4097 * ℓ.t : ℕ) : Fq).val * 2 ^ 16 + q / 2) / q : ℕ) : ZMod (2 ^ 16)) + 2048 = (2048 - 32 * ℓ.t : ℕ) ∧ 0 < ℓ.t ∧ ℓ.t ≤ 5 := by
  decide +kernel
theorem toy {ℓ : Line} (hℓ : ℓ ∈ lines) : Toy ℓ (nonceAt · |>.1) (nonceAt · |>.2) 4097 blur 1022 (q - 4097 * ℓ.t) (2048 - 32 * ℓ.t) := by
  obtain ⟨s1, s2, s3⟩ := sizes ℓ hℓ
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := counts ℓ hℓ
  obtain ⟨a, b, e, d⟩ := pieces ℓ hℓ
  refine ⟨hℓ, fun j => ?_, e ▸ draw_zero a b d, ⟨165686, 41420, sample_of (lanes _) (by decide +kernel), rfl⟩, ⟨by decide, c1⟩,
    by decide +kernel, c2, c3, c4, c5, by rw [c6]; exact ZMod.val_cast_of_lt (by omega), by omega⟩
  have m : ℓ.place j ∈ ℓ.places := by
    rw [Line.place]; generalize ℓ.places = l at s2
    by_cases h : j < l.length
    · rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    · rw [List.getD_eq_default _ _ (not_lt.1 h)]; cases l; exacts [absurd rfl s2, .head _]
  generalize ℓ.place j = P at m
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := s3 P m
  obtain ⟨f0, f1, f2, f3, f4⟩ := verdicts ℓ hℓ P m
  have s {n : ℕ} (a : ℤ) : size (fun _ : Fin n => a) ≤ a.natAbs := Finset.sup_le fun _ _ => le_rfl
  refine ⟨check_zero _ _ _ _ s1, sample_of (lanes _) (nonces ℓ hℓ P m), p1,
    fun U => by rw [floor_cases P f0, f1, f2, ite_self], fun U => by rw [floor_cases P f0, f3, f4],
    Bool.and_eq_true_iff.2 ⟨decide_eq_true ((s _).trans p2), decide_eq_true ((s _).trans p3)⟩, ?_, p4⟩
  simp only [sumTest, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, squares, walk]
  exact Bool.and_eq_true_iff.2 ⟨decide_eq_true p5, decide_eq_true p6⟩
end Rime.Tie.OpenTie.Witness
