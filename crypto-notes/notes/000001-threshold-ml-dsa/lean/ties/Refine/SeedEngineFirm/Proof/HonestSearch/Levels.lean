import Refine.SeedEngineFirm.Proof.HonestSearch.LevelsKeeps
/-! # A true preparer keeps the identities of the levels -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
open Honest.Track (Sited)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len : ℕ} {o : Own R} {log : ℕ → ℕ → Bytes} {W : Walk R}

/-- With no level, the term on the rows is the term on all rows. -/
theorem rows_term (h : Honestly C I v len o log) (h0 : v.t.levels.val = []) (hr : v.t.rows.val ≠ []) :
    o.replay.terms.getD 0 0 = term C v o (0, (rows v).length) := by
  have b0 : v.t.blocks.val = [] := List.eq_nil_of_length_eq_zero (by rw [← h.ht.levels.1, h0]; rfl)
  have l0 := h.ht.lasts.2.1 b0
  have lr := (h.ht.blinds v.t.rows.val (by simp)).1.resolve_left hr
  rw [(replay_stage h.faithful).2.2.2 l0 hr, rows_true h, Slots.blinded, Honest.Track.sum_mapIdx, lr]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  rw [if_pos hs, ((replay_stage h.faithful).1 s hs).2.2.2, if_pos l0, h0, factors, getD_range_map, if_pos hs, if_pos h0,
    List.getD_eq_getElem _ _ (lr ▸ hs), List.getElem?_eq_getElem (lr ▸ hs)]
  cases v.t.rows.val[s] <;> simp [stage, mul_assoc]
theorem levels_spared (h : Honestly C I v len o log) (ok : W.Ok C v) (tr : Truthful C v o log W) {left sums} (hw : W.wait = .levels left sums)
    {y} (hy : Among C v o W y) {E} : Spares C v o log E (onLevelsOf C v W left sums y) := by
  have w := ok.wait
  unfold Truthful at tr
  simp only [hw] at w tr
  obtain ⟨all, h0, ll, ls, hb⟩ := w
  obtain ⟨kind, hf, hl, hr⟩ := tr
  obtain ⟨c0, c1, c2, c3, c4⟩ := levels_cells h
  have me : o.me ∈ members W.asked := all ▸ h.faithful.keys.1
  have idx : (listed W.asked).idxOf o.me = place v o := all ▸ place_idx h
  have ans := hy.2 me
  simp only [answer, kind, if_neg h0, Option.some.injEq] at ans
  refine spares_reading hy.1 (c := onLevels C v o) (fun _ => by rw [← ans, ← c0]; exact takeAll_whole h _) fun z lz ez => ?_
  have ez : z.getD (place v o) [] = onLevels C v o := idx ▸ ez me
  have rk : ∀ k, ByRank v.P (column z k) := fun k => by rw [ByRank, column_length, lz, hy.1, all]
  have pl : place v o < z.length := by rw [lz, hy.1, all, ← listed_length]; exact place_lt h
  have col : ∀ k, (column z k).getD (place v o) 0 = (onLevels C v o).getD k 0 := fun k => by
    rw [column, List.getD_eq_getElem _ _ (by simpa using pl), List.getElem_map, ← ez, List.getD_eq_getElem z _ pl]
  have b0 : v.t.blocks.val ≠ [] := fun e => h0 (List.eq_nil_of_length_eq_zero (by rw [h.ht.levels.1, e]; rfl))
  refine spares_naming (fun k => absurd (by rw [place_idx h, ez]; exact keeps_true h h0 hf hl hr) (names_bit k).2) fun _ => ?_
  dsimp only
  split
  · next a e =>
    have m := List.mem_of_find?_eq_some e
    simp only [List.mem_append, List.mem_map] at m
    rcases m with (⟨b, mb, rfl⟩ | ⟨b, mb, rfl⟩) | ⟨s, ms, rfl⟩
    · obtain ⟨k1, k2⟩ := List.mem_zipIdx' mb
      have ml : b.1 ∈ v.t.lasts.val := k2 ▸ List.getElem_mem _
      refine spares_cut h (hb _ (List.mem_append_left _ (by rw [List.getD_eq_getElem _ _ (ll ▸ k1)]; exact List.getElem_mem _))) fun S eS => ?_
      obtain rfl : side C v true b.1.slot.val = S := by simpa [sumOf, lasts_in h ml] using eS
      rw [side_true h true ml]; exact (hl b mb).trans (add_zero _).symm
    · have ml : b.1 ∈ v.t.lasts.val := (List.mem_zipIdx' mb).2 ▸ List.getElem_mem _
      refine spares_cut h (rk _) fun S eS => ?_
      obtain rfl : side C v false b.1.slot.val = S := by simpa [sumOf, lasts_in h ml] using eS
      rw [side_true h false ml, col, c1 b mb]; exact (add_zero _).symm
    · have hs := List.mem_range.1 ms
      refine spares_cut h (rk _) fun S eS => ?_
      obtain rfl : claim C v s = S := by simpa [sumOf, hs] using eS
      rw [col, c2 s hs, claim_true h b0 hs]
  split
  · next a e =>
    have m := List.mem_of_find?_eq_some e
    refine spares_pads ?_
    have := h.faithful.lasts a.1 ((List.mem_zipIdx' m).2 ▸ List.getElem_mem _)
    rwa [List.getD_eq_getElem _ _ (by simpa using place_lt h), List.getElem_mapIdx, hl a m, ← getElem!_pos (listed (preparers v.P)) _ (place_lt h), place_at h]
  split
  · refine spares_rows h hf ?_ le_rfl ((col _).trans c3)
    obtain ⟨i, mi⟩ := List.exists_mem_of_ne_nil _ (h.test.parts.1 (h.test.parts.2.1 h0))
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem mi
    exact List.length_pos_of_mem (a := (k, 0)) (List.mem_flatMap.2 ⟨(_, k), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk),
      List.mem_map.2 ⟨0, List.mem_range.2 (h.ht.lines _ mi).1, rfl⟩⟩)
  next a e =>
  obtain ⟨p, mp, m⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some e)
  obtain ⟨i, mi, rfl⟩ := List.mem_map.1 m
  obtain ⟨k1, k2⟩ := List.mem_zipIdx' mp
  have hi := List.mem_range.1 mi
  obtain ⟨d1, d2⟩ := c4 _ k1 i hi
  obtain ⟨-, ct, -, -, mask, em, -⟩ := level_place h k1
  rw [← k2] at d1 ct em
  split
  · refine spares_pads ?_
    have := h.faithful.nodes p mp i (ct ▸ hi)
    rwa [List.getD_eq_getElem _ _ (by simpa using pl), List.getElem_mapIdx, ← List.getD_eq_getElem z [] pl, ez, d1, d2, cell, hf]
  · refine spares_descend h (rk _) ?_
    rw [col, d1, em]; rfl

end Refine.SeedEngineFirm.Dispute
