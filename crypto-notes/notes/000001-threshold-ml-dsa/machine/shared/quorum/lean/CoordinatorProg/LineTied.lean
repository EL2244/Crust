import CoordinatorProg.LineRep
/-! A reply against the record of the coordinator. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {B : Ledger} {i : Place}

theorem tied_spec (T : Tied O o) {p : Plan} {y : Got} {n : Nat} {hd th next inp ix pl : Vec} (h : Params c.R i hd) (hp : IsPlan p pl)
    (hl : Located p y inp ix) (hr : p.roots = false ∧ (p.key = 0 ∨ p.key = 64) ∧ c.R.places.idxOf i < p.rc)
    (ht : th.toList = bytesOf (B.ths n) ∧ next.toList = bytesOf (B.ths (n + 1))) :
    l_tied.Does O [] [hd, th, next, inp, ix] fun r _ => r = bit (Bound o c B i n y) := by
  revert hl
  generalize y = g
  intro hl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hl.cuts
  have s1 := hl.size; have s2 := hl.small; have s3 := hl.bnd; have s4 := h.size; have s5 := h.bnd
  obtain ⟨nr, kk, pos⟩ := hr
  have ix10 : rd hd 10 = c.R.places.idxOf i := h.par.2.2.2.2.2.2.2.2
  obtain ⟨-, -, -, -, -, -, -, f8, f9⟩ := hl.fits
  have w : Wf (.key [] (.rcpt (.later { g.1.x.prv with ok := fun _ => false } g.1.tags) g.2.1)) := by
    refine ⟨rfl, ?_, Fm.priv_ok hp hl.fits⟩
    rcases kk with e | e
    · exact .inl (List.eq_nil_of_length_eq_zero (f8.1.trans e))
    · exact .inr (e ▸ f8)
  have ty := Tied.y T w rfl
  have s6 : th.size = 64 := by rw [size_of_toList ht.1, Fm.length_bytesOf]
  have s7 : next.size = 64 := by rw [size_of_toList ht.2, Fm.length_bytesOf]
  have b7 : Bnd next 256 := Pf.bnd_of_bytes ht.2 (Pf.bytesOf_lt _)
  rw [nr, if_neg Bool.false_ne_true] at c8
  have e1 : inp.toList.take 8 ++ (#[] : Vec).toList ++ cut inp.toList 8 (rd ix 4 - 8) = encC { g.1.x.com with aux := [g.2.2] } := by
    rw [List.append_nil, cut, ← List.drop_take, show inp.toList.take 8 = (inp.toList.take (rd ix 4)).take 8 by
      rw [List.take_take, Nat.min_eq_left (by omega)], List.take_append_drop, c8]; rfl
  have e2 : 1 :: (slice inp (rd ix 6) (rd ix 7 - rd ix 6)).toList = encAux [g.2.2] := by
    rw [toList_slice, List.take_of_length_le (by rw [List.length_drop, length_toList']; omega), c11]; rfl
  vc_start
  vc_step 4
  vc_call j_view.spec O T _ _ _ _ _ _ _ _ _ _ size_zeros ht.1 (by omega) (Fm.com_ok hp hl.fits g.2.2) e1 e2
  have b8 : Bnd z 256 := Pf.bnd_of_bytes h_j_view (Pf.bytesOf_lt _)
  vc
  have en : n = p.key := by omega
  have a1 : (slice inp (rd ix 5) n).toList = g.2.1 := by rw [toList_slice, en]; exact c10
  have a2 : (slice inp (rd ix 4) (rd ix 5 - rd ix 4)).toList = encR g.1.x.prv g.1.tags := by rw [toList_slice]; exact c9
  rw [Fm.head4, a1, a2, en, ← f8.1] at xof_y
  have ey : y.toList = bytesOf (o.ro (.key [] (.rcpt (.later { g.1.x.prv with ok := fun _ => false } g.1.tags) g.2.1))).y := xof_y.trans ty
  have lt : rd hd 10 < g.2.2.length := by omega
  have a3 : (slice inp (rd ix 6 + 64 * rd hd 10) 64).toList = bytesOf g.2.2[rd hd 10] := by
    rw [toList_slice, ← List.drop_drop, c11]; exact Fm.cut_flatY _ _ lt
  rw [h_same_0, h_same, Fm.bit_and]
  refine bit_congr ?_
  unfold Bound
  rw [← ix10, List.getElem?_eq_getElem lt, ← Array.toList_inj, ← Array.toList_inj, ey, a3, h_j_view, ht.2]
  exact ⟨fun ⟨x, z⟩ => ⟨E2E.PF.bytesOf_inj x, congrArg some (E2E.PF.bytesOf_inj z).symm⟩, fun ⟨x, z⟩ => ⟨by rw [x], by rw [Option.some.inj z]⟩⟩
end Threshold.JPf.Ln
