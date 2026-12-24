import Refine.GlazeLasting.Proof.Code.Sums
/-! # extend_row -/
noncomputable section
namespace Refine.GlazeLasting.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset
open Refine.Moulin (secret_deref secret_deref_mut secret_new)

theorem short_weights : ∀ c < 19, ∀ j < 12, num 12 j (((13 + (12 + c) : ℕ) : ℤ) - (13 : ℕ)) = sg 12 j * wt 12 (j + 1) (13 + c) * num 12 j j := by
  decide +kernel
theorem short_high (v : List ZQ) (c : Fin 31) (h : 12 ≤ c.val) :
    atCols (through 13 12 v) c = ∑ j ∈ range 12, (wt 12 (j + 1) (13 + (c.val - 12)) : ℕ) * turned 12 v j := by
  have := short_weights (c.val - 12) (by omega)
  rw [show 12 + (c.val - 12) = c.val by omega] at this
  rw [atCols, through, eval_through far 13 12 (by omega) _ _ _ this]
  exact sum_congr rfl fun j _ => by rw [turned]; push_cast; ring
theorem short_low (v : List ZQ) (c : Fin 31) (h : c.val < 12) : atCols (through 13 12 v) c = v.getD c 0 := by
  rw [atCols, through]
  exact Lagrange.eval_interpolate_at_node (v := fun j => ((13 + j : ℕ) : ZQ)) (fun j => v.getD j 0) (fun a ha b hb e => by
    have := far _ _ (by have := mem_range.1 (mem_coe.1 ha); omega) (by have := mem_range.1 (mem_coe.1 hb); omega) e
    omega) (mem_range.2 h)

theorem extend_row_spec [L : Arith.Laws] (x : Slice zq.Zq) (v : List ZQ) (h : AreZ x.val v) (hl : 12 ≤ v.length) :
    code.extend_row x ⦃ a => IsCols a (atCols (through 13 12 v)) ⦄ := by
  have := h.length
  have w := width_val
  obtain ⟨t, et, ht⟩ := from_row
  unfold code.extend_row code.extend_row_loop
  step as ⟨s, es⟩
  have hs : AreZ s.val (v.take 12) := by rw [es]; simpa [List.slice] using h.take 12
  step with signed_spec 12#usize s (v := v) hs (by simp) (fun j hj => getD_take v hj) as ⟨a, ha⟩
  step as ⟨s1, back, e1, l1, eb⟩
  step as ⟨s2, e2, l2⟩
  step as ⟨s3, e3⟩
  refine spec_mono (fill_loop _ (fun c z => ∀ hc : c < 31, IsZ z (atCols (through 13 12 v) ⟨c, hc⟩)) params.WIDTH params.COLUMNS (back s3) (by simp) (by simp) ?_ ?_) ?_
  · intro c it it' o lo hc en _ _
    have hc : c.val < 31 := by simpa using hc
    have lo : 12 ≤ c.val := w ▸ lo
    unfold code.extend_row_loop.body
    simp only [en, bind_tc_ok, secret_deref, et]
    step as ⟨i1, ei⟩
    rw [w] at ei
    step as ⟨a2, ea⟩
    have lt : t.val.length = 31 := t.property
    step with weighed_spec a a2 (w := fun j => wt 12 (j + 1) (13 + (c.val - 12))) (by simp) ha (fun j hj => by
      rw [ea, ← getElem!_pos t.val i1.val (by omega), ht _ (by simp; omega) j hj, ei]; rfl) (fun j hj => row_small _ (by omega) j hj) as ⟨z, ez⟩
    step as ⟨a3, e3⟩
    exact ⟨z, fun _ => by rw [short_high v ⟨_, hc⟩ lo]; exact ez, by rw [e3]⟩
  · intro it it' a en
    unfold code.extend_row_loop.body
    simp [en]
  · rintro r ⟨h1, h2⟩
    refine .of_get fun c => ?_
    by_cases lo : c.val < 12
    · rw [h2 _ (.inl (w ▸ lo)), short_low v c lo, ← bang_z, eb, e3,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp only [Slice.length] at l2; omega, by simp⟩, e2, Nat.sub_zero,
        List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Nat.zero_add]
      exact h.get! (by omega)
    · exact h1 c (by omega) (by simp) c.2
end Refine.GlazeLasting.Code
