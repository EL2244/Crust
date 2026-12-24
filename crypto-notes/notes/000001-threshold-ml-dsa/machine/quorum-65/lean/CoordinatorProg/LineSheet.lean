import CoordinatorProg.LineNoteA
/-! The entry l_sheet. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {B : Ledger} {i : Place}
variable {pub sec inp msg priv coins : Vec}

theorem sh_w {w : Nat → Fq} {a : Vec} (ba : Bnd a 256) : ∀ {n x : Nat}, W4 a x n w → (slice a x (4 * n)).toList = (tab n fun t => Moulin.le 4 (w t).val).flatten
  | 0, _, _ => by rw [slice_zero]; rfl
  | n + 1, x, h => by
    have s := h.1
    have e := le_num (b := (slice a (x + 4 * n) 4).toList) (fun _ m => ba.slice.mem m) (n := 4) (by rw [length_toList', size_slice (by omega)])
    rw [le_slice_zero (Nat.le_refl _), h.2 n (by omega), List.take_of_length_le (by rw [length_toList', size_slice (by omega)])] at e
    rw [Nat.mul_succ, toList_slice_add, sh_w ba ⟨by omega, fun i hi => h.2 i (by omega)⟩, ← e, tab, tab, List.range_succ]
    simp
theorem sh_nonces (inp : Vec) : nonces (codesOf (inp.toList.drop 32)) = (List.range (inp.size / 2 - 17)).map fun k => rd inp (32 + 2 * k) % 32 := by
  rw [nonces, codesOf, tab, List.length_drop, length_toList', List.dropLast_eq_take, ← List.map_take, List.take_range, List.map_map, List.length_map,
    List.length_range, show min ((inp.size - 32) / 2 - 1) ((inp.size - 32) / 2) = inp.size / 2 - 17 by omega]
  refine List.map_congr_left fun k _ => ?_
  have : (inp.toList.drop 32).getD (2 * k) 0 = rd inp (32 + 2 * k) := by rw [← getD_toList]; simp [List.getD_eq_getElem?_getD]
  simp only [Function.comp]
  omega
theorem sheet_off (sp : pub.size = 2 ^ 18) (h : rd pub 0 = 0 ∨ rd pub 1 = 0 ∨ 40 < inp.size) :
    l_sheet.Gives O [pub, sec, inp, msg, priv, coins] fun l => l = [.commit (pub.toList, sec.toList), .reply [] []] := by
  vc_start
  vc_step 1
  · vc; rfl
  · omega
theorem sheet_on (h : BRep c B pub) (bi : Bnd inp 256) (ok : B.ok = true ∧ inp.size ≤ 40) :
    l_sheet.Gives O [pub, sec, inp, msg, priv, coins] fun l => l = [.commit (pub.toList, sec.toList), .reply (sheet c B inp.toList) []] := by
  obtain ⟨sp, bp⟩ := h.size
  obtain ⟨n1, n2, -⟩ := h.fine.nums
  obtain ⟨r0, r1, -, r2⟩ := h.round
  rw [ok.1, Bool.toNat_true] at r2
  have o2 := ok.2
  have q7 : rd pub 71 = c.R.S.length := (rd_slice_lt (o := 64) (n := 608) (j := 7) (by omega)).symm.trans h.hd.1.par.2.2.2.2.2.2.1
  have kl := (keyBytes_bytes c.x.key).2.1 (h.fine.task.2.2.2.2.2.2 _ h.fine.ok.2.2.2)
  have lk := (keyBytes_bytes c.x.key).2.2
  have k := h.key
  rw [Has.append, kl, keyBytes, Has.append] at k
  have k1 := k.1.1.slice
  have k2 := k.2.slice
  rw [lk] at k1
  rw [length_head] at k2
  have pl := h.hd.1.places
  rw [Par.places, List.map_append, Has.append, Has.shift (by omega) (by rw [List.length_map]; omega)] at pl
  have k3 := pl.1.slice
  rw [List.length_map, ← q7] at k3
  obtain ⟨F, hF⟩ : ∃ F : Nat → Bytes, F = fun a => (tab 1536 fun t => Moulin.le 4 (B.w (1536 * a + t)).val).flatten := ⟨_, rfl⟩
  have wF : ∀ a, a < 32 → (slice pub (55328 + 6144 * a) 6144).toList = F a := fun a ha => by
    rw [hF, show 6144 * a = 4 * (1536 * a) by omega]; exact sh_w bp (n := 1536) (Wd.sub (s := 4) h.w (by omega))
  obtain ⟨H, hH⟩ : ∃ H, H = c.x.key.pk ++ head c.W c.d ++ bytesOf B.rid ++ bytesOf (B.ths 21) := ⟨_, rfl⟩
  have lH : H.length = 2092 := by rw [hH]; simp only [List.length_append, lk, length_head, bk_y]
  rw [sheet, if_neg (fun z => z ⟨ok.1, by rw [length_toList']; exact o2⟩), sh_nonces, ← List.append_assoc, ← hH, ← hF]
  clear k pl
  vc_start
  vc_step 1
  · omega
  vc
  vc_cut n = inp.size / 2 - 17
  · vc_split <;> vc <;> omega
  rw [← hcut]
  have n3 : n ≤ 3 := by omega
  vc
  vc_for Has out 0 (H ++ ((List.range k).map fun k => rd inp (32 + 2 * k) % 32).flatMap F) ∧
    (((List.range k).map fun k => rd inp (32 + 2 * k) % 32).flatMap F).length = 6144 * k
  · refine ⟨?_, rfl⟩
    rw [hH, ← k1, ← k2, ← slice_y h.hd.2.2, ← slice_y (h.ths 21 (by omega))]
    have z : ∀ x n, x + n ≤ 2 ^ 18 → (slice pub x n).size = n := fun x n e => size_slice (by omega)
    simp only [List.range_zero, List.map_nil, List.flatMap_nil, List.append_nil]
    exact grow (grow (grow (Has.splice (by simp [z])) (by simp [z]) (by simp [z])) (by simp [z]) (by simp [z])) (by simp [z]) (by simp [z])
  · vc
    have s : (slice pub (55328 + 6144 * (rd inp (32 + 2 * k) % 32)) 6144).size = 6144 := size_slice (by omega)
    rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton, ← wF _ (by omega), ← List.append_assoc]
    exact ⟨grow inv.1 (by rw [List.length_append, lH, inv.2]) (by omega), by rw [List.length_append, inv.2, length_toList', s]; omega⟩
  · vc
    have s : (slice pub 80 (rd pub 71)).size = rd pub 71 := size_slice (by omega)
    have := (grow (b := slice pub 80 (rd pub 71)) inv.1 (o := 2092 + 6144 * n) (by rw [List.length_append, lH, inv.2]) (by omega)).slice
    rw [List.length_append, List.length_append, lH, inv.2, length_toList', s] at this
    rw [this, k3]
omit O in
theorem line_sheet : ∀ O o, Tied O o → ∀ x (z : Store) a, Rep o x z.1 → IsBytes a →
    Out.Did z (marks O l_sheet [z.1, z.2, a, [], [], []]) (x.elim [] fun x => sheet x.1 x.2 a) (·.1 = z.1) := by
  intro O o _ x z a h ba
  suffices k : l_sheet.Gives O [z.1.toArray, z.2.toArray, a.toArray, #[], #[], #[]]
      fun l => l = [.commit (z.1, z.2), .reply (x.elim [] fun x => sheet x.1 x.2 a) []] by
    rw [Proc.Gives.marks (ins := [z.1, z.2, a, [], [], []]) rfl k]; exact bk_did rfl
  cases x with
  | none => exact sheet_off O (rep_none h).1 (.inl (rep_none h).2.2)
  | some x =>
    replace h : BRep x.1 x.2 z.1.toArray := h
    by_cases e : x.2.ok = true ∧ a.length ≤ 40
    · exact sheet_on O h (Bnd.toArray (by decide) ba) e
    · rw [Option.elim_some, sheet, if_pos e]
      refine sheet_off O h.size.1 (.inr ?_)
      rw [h.round.2.2.2, List.size_toArray]
      cases q : x.2.ok
      · exact .inl rfl
      · exact .inr (Nat.lt_of_not_le fun z => e ⟨q, z⟩)
end Threshold.JPf.Ln
