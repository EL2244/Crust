import Refine.Pingo.Proof.Late.Entries
import Refine.Pingo.Proof.Claim
/-! # Sizes and centres under late binding -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow En
open _root_.Pingo.Relation (Entry)
namespace Late
theorem leaf_spec : relation.late.LEAF ⦃ n => n.val = 274 ⦄ := by
  unfold relation.late.LEAF
  have : relation.late.RADII.val = 258 := by simp [relation.late.RADII, params.LEAF]
  have : params.SHELLS.val = 16 := by simp [params.SHELLS]
  have := @usize_big
  step as ⟨n, hn⟩
  omega
theorem listOf_at {R : Type} [Inhabited R] (s : Entry → R) (ρ : ℕ → R) (i : ℕ) :
    (listOf s (ρ ·))[i]! = if i < 258 then (order s)[i]! else if i < 274 then ρ (i - 258) else (order s)[i - 16]! := by
  have lo : (order s).length = 311 := by simp [order]
  simp only [listOf, List.getElem!_eq_getElem?_getD]
  split_ifs with a b
  · rw [List.append_assoc, List.getElem?_append_left (by simp [lo]; omega), List.getElem?_take_of_lt a]
  · rw [List.getElem?_append_left (by simp [lo]; omega), List.getElem?_append_right (by simp [lo]; omega), List.getElem?_ofFn]
    simp [lo, show i - 258 < 16 by omega]
  · rw [List.getElem?_append_right (by simp [lo]; omega), List.getElem?_drop]
    simp [lo, show 258 + (i - 274) = i - 16 by omega]
theorem plain_centre (i : Usize) (hi : i.val < 311) : params.centre i ⦃ c => c.val = (order Entry.centre)[i.val]! ⦄ := by
  obtain ⟨e, he⟩ := Cl.index_onto i.val hi
  exact spec_mono (tabled.2.1 e i he.symm) fun c hc => by rw [hc, ← he, order_at]

theorem centre_spec (i : Usize) (hi : i.val < 327) : relation.late.centre i ⦃ c => c.val = (listOf Entry.centre (centre ·))[i.val]! ⦄ := by
  have rd : relation.late.RADII.val = 258 := by simp [relation.late.RADII, params.LEAF]
  have sh : params.SHELLS.val = 16 := by simp [params.SHELLS]
  have eb : ∀ l < 16, Scores.ends l < 2 ^ 20 ∧ 0 < Scores.ends l := by decide +kernel
  rw [listOf_at]
  unfold relation.late.centre
  simp only [lift, bind_tc_ok]
  split
  · rw [if_pos (show i.val < 258 by scalar_tac)]; exact plain_centre i (by scalar_tac)
  rw [if_neg (show ¬ i.val < 258 by scalar_tac)]
  split
  · rw [if_pos (show i.val < 274 by scalar_tac), show i.val - 258 = 0 by scalar_tac]
    step as ⟨a, ha, _⟩
    have va : a.val = 2 ^ 15 := by rw [ha]; simp only [I128.size, I128.numBits]; decide
    step with Sq.get_spec params.ENDS 0#usize (by simp) as ⟨u, hu⟩
    have vu : (IScalar.cast .I128 u).val = 63636 := by rw [c128, hu]; exact ends_val 0 (by omega)
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    rw [hc, hb, va, vu]; decide
  step with leaf_spec as ⟨n, hn⟩
  split
  · rw [if_pos (show i.val < 274 by scalar_tac)]
    have : 258 < i.val ∧ i.val < 274 := by scalar_tac
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with Sq.get_spec params.ENDS i3 (by simp; omega) as ⟨u, hu⟩
    have vu : u.val = Scores.ends (i.val - 258 - 1) := by rw [hu, h3, h2, rd]; exact ends_val _ (by omega)
    have := eb (i.val - 258 - 1) (by omega)
    have := eb (i.val - 258) (by omega)
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step with Sq.get_spec params.ENDS i6 (by simp; omega) as ⟨z, hz⟩
    have vz : z.val = Scores.ends (i.val - 258) := by rw [hz, h6, rd]; exact ends_val _ (by omega)
    step as ⟨i8, h8⟩
    step as ⟨c, hc⟩
    rw [hc, c128, h8, h5, vu, vz, centre, if_neg (by omega)]
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  · rw [if_neg (show ¬ i.val < 274 by scalar_tac)]
    step as ⟨j, hj⟩
    exact spec_mono (plain_centre j (by omega)) fun c hc => by rw [hc, hj, sh]

theorem sizes_spec : relation.late.SIZES ⦃ s => nats s.val = listOf Entry.size (size ·) ⦄ := by
  have rd : relation.late.RADII.val = 258 := by simp [relation.late.RADII, params.LEAF]
  have sh : params.SHELLS.val = 16 := by simp [params.SHELLS]
  have := @usize_big
  have put (a : Std.Array U8 327#usize) (i : Usize) (x : U8) (j : ℕ) (hj : j < 327) : (a.set i x).val[j]! = if j = i.val then x else a.val[j]! := by
    have : a.val.length = 327 := a.property
    simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set]
    split_ifs <;> first | rfl | omega
  unfold relation.late.SIZES relation.late.sizes
  have l0 : relation.late.sizes_loop (Array.repeat 327#usize 10#u8) 0#usize ⦃ r => ∀ j < 327, (r.val[j]!).val =
      if j < 258 then (order Entry.size)[j]! else if j < 274 then 10 else (order Entry.size)[j - 16]! ⦄ := by
    unfold relation.late.sizes_loop
    refine loop.spec_decr_nat (fun s => 311 - s.2.val) (fun s => s.2.val ≤ 311 ∧ ∀ j < 327, (s.1.val[j]!).val =
      if j < 258 ∧ j < s.2.val then (order Entry.size)[j]! else if 274 ≤ j ∧ j - 16 < s.2.val then (order Entry.size)[j - 16]! else 10)
      _ _ _ ?_ ⟨by simp, fun j hj => by rw [Array.repeat_val, List.getElem!_replicate _ (by exact hj)]; simp⟩
    rintro ⟨o, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold relation.late.sizes_loop.body
    have en : params.ENTRIES ⦃ n => n.val = 311 ⦄ := by
      unfold params.ENTRIES
      have : params.LEAF.val = 258 := by simp [params.LEAF]
      have : params.LATER.val = 53 := by simp [params.LATER]
      step as ⟨n, hn⟩
      omega
    step with en as ⟨n, hn⟩
    split
    · have hi : i.val < 311 := by scalar_tac
      step with tabled.1 as ⟨a, ha⟩
      step with Sq.get_spec a i (by simpa using hi) as ⟨x, hx⟩
      have vx : x.val = (order Entry.size)[i.val]! := by
        obtain ⟨e, he⟩ := Cl.index_onto i.val hi
        rw [hx, ← he, ha, order_at]
      have at' : (if i < relation.late.RADII then ok i else i + params.SHELLS) ⦃ p => p.val = if i.val < 258 then i.val else i.val + 16 ⦄ := by
        split
        · rw [if_pos (show i.val < 258 by scalar_tac)]; simp
        · rw [if_neg (show ¬ i.val < 258 by scalar_tac)]; step as ⟨p, hp⟩; omega
      step with at' as ⟨p, hp⟩
      have : p.val < 327 := by split_ifs at hp <;> omega
      step as ⟨b, hb⟩
      step as ⟨k, hk⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [hb, hk, put _ _ _ _ hj]
      have := h2 j hj
      by_cases c : j = p.val
      · rw [if_pos c, vx]
        split_ifs at hp ⊢ <;> first | omega | (congr 1; omega)
      · rw [if_neg c, this]
        split_ifs at hp ⊢ <;> first | rfl | omega
    · simp only [spec_ok]
      have : i.val = 311 := by scalar_tac
      intro j hj
      rw [h2 j hj]
      split_ifs <;> first | rfl | omega
  step with l0 as ⟨o1, h1⟩
  step as ⟨o2, h2⟩
  step with leaf_spec as ⟨n, hn⟩
  step as ⟨m, hm⟩
  step as ⟨o3, h3⟩
  have l3 : o3.val.length = 327 := o3.property
  refine List.ext_getElem (by simp [nats, listOf, order]) fun j a b => ?_
  have hj : j < 327 := by simpa [nats] using a
  rw [← getElem!_pos (listOf ..) j b, listOf_at]
  simp only [nats, List.getElem_map]
  rw [← getElem!_pos o3.val j (by omega), h3, put _ _ _ _ hj, h2, put _ _ _ _ hj, size]
  have := h1 j hj
  split_ifs at this ⊢ <;> first | rfl | exact this | omega
theorem tables : Tables := ⟨sizes_spec, centre_spec⟩

end Late
end Refine.Pingo
