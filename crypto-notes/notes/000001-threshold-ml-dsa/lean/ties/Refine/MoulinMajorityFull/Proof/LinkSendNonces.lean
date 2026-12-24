import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendListParts
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

omit X in
theorem open_common_nonces {ld : link.received.Received} {t : MoulinMajority.Task G} {kept : Bool} {flds : List (MoulinMajority.Field G)}
    {common private' : Bytes} (hld : LandedIs ld t 0 kept flds common private') (hc : CommonFits t flds common)
    {bare : Bool} {l : Link G} (hl : l.task = t) (hlf : l.fields = flds) {cx : Cut G}
    (hcut : cutAt bare l common private' = some cx) (hnon : flds.head? = some .nonces) :
    ld.common 0#usize ⦃ s => Rust.bytes s.val = ((t.partyList ++ t.receiverList).map cx.bytes).flatten ∧
      ∀ j ∈ t.partyList ++ t.receiverList, (cx.bytes j).length = 64 ⦄ := by
  obtain ⟨rest, rfl⟩ : ∃ rest, flds = .nonces :: rest := by
    cases flds with
    | nil => simp at hnon
    | cons f r => simp at hnon; exact ⟨r, by rw [hnon]⟩
  set S := t.partyList ++ t.receiverList with hS
  set P := pieces (sizes (formsOf (·.common t) (Field.nonces :: rest))) common with hP
  have hnd : S.Nodup := allParties_nodup hld.ok
  have hcs := cutAt_cs hcut
  rw [hlf, hl] at hcs
  have hnf : Field.common t (Field.nonces : MoulinMajority.Field G) = S.map fun _ => (([] : Form), 64) := rfl
  have hsz : formsOf (·.common t) (Field.nonces :: rest) = S.map (fun _ => (([] : Form), 64)) ++ formsOf (·.common t) rest := by
    simp [formsOf, hnf]
  have hPl : P.length = S.length + (formsOf (·.common t) rest).length := by
    rw [hP, pieces_length, sizes, List.length_map, hsz, List.length_append, List.length_map]
  have hn : S.length ≤ P.length := by omega
  have hfit : common.length = formsSize (formsOf (·.common t) (Field.nonces :: rest)) := hc.symm
  have hk64 : ∀ k (hk : k < S.length), (P[k]'(by omega)).length = 64 := by
    intro k hk
    have hkF : k < (sizes (formsOf (·.common t) (Field.nonces :: rest))).length := by
      rw [sizes, List.length_map, hsz, List.length_append, List.length_map]; omega
    rw [show P[k]'(by omega) = (pieces (sizes (formsOf (·.common t) (Field.nonces :: rest))) common)[k]'(by rw [pieces_length]; exact hkF) from rfl,
      pieces_getElem _ _ _ hkF]
    have e1 : (sizes (formsOf (·.common t) (Field.nonces :: rest)))[k] = 64 := by
      simp only [sizes, hsz, List.map_append, List.map_map]
      rw [List.getElem_append_left (by simpa using hk)]
      simp [Form.size]
    have e2 : ((sizes (formsOf (·.common t) (Field.nonces :: rest))).take k).sum = 64 * k := by
      rw [sizes, hsz, List.map_append, List.take_append_of_le_length (by simp; omega)]
      simp [Form.size, List.take_replicate, Nat.min_eq_left (le_of_lt hk), Nat.mul_comm]
    have e3 : (sizes (formsOf (·.common t) (Field.nonces :: rest))).sum ≥ 64 * (k + 1) := by
      rw [sizes, hsz, List.map_append, List.sum_append]
      simp [Form.size]
      omega
    rw [e1, e2, List.length_take, List.length_drop]
    have : common.length ≥ 64 * (k + 1) := by rw [hfit, formsSize_eq]; exact e3
    omega
  have hfs : fieldSlots t (Field.nonces : MoulinMajority.Field G) = S.map fun s => ((Field.nonces : MoulinMajority.Field G), some s) :=
    fieldSlots_listed t .nonces rfl
  have hAl : (fieldSlots t (Field.nonces : MoulinMajority.Field G)).length = S.length := by rw [hfs, List.length_map]
  have hbytes : ∀ j ∈ S, cx.bytes j = (P.take S.length).getD (S.idxOf j) [] := by
    intro j hj
    have hfind : cx.listed j = some ((Field.nonces : MoulinMajority.Field G), (P.take S.length).getD (S.idxOf j) []) := by
      rw [listed_find, hcs, commonSlots_cons, zip_append_any, List.find?_append, hAl, hfs,
        find_block (Field.nonces : MoulinMajority.Field G) j (by simp) S (P.take S.length) (by rw [List.length_take]; omega) hj]
      rfl
    unfold Cut.bytes
    rw [hfind]
    rfl
  have hmap : S.map cx.bytes = P.take S.length := by
    rw [List.map_congr_left hbytes]
    apply List.ext_getElem (by simp; omega)
    intro k h1 h2
    have hk : k < S.length := by simpa using h1
    rw [List.getElem_map, List.getD_eq_getElem _ _ (by rw [hnd.idxOf_getElem, List.length_take]; omega)]
    simp only [hnd.idxOf_getElem]
  refine spec_mono (landed_common_spec hld hc 0#usize (by simp)) fun s hs => ⟨?_, ?_⟩
  · have h0 : (0#usize : Usize).val = 0 := rfl
    rw [hs, h0, bytesOf_pieces _ _ 0 (by simp)]
    have e0 : (formsOf (·.common t) ((Field.nonces :: rest).take 0)).length = 0 := by simp [formsOf]
    have e1 : (fieldForms (·.common t) (Field.nonces :: rest) 0).length = S.length := by
      simp [fieldForms, hnf]
    rw [hmap, e0, e1, List.drop_zero]
  · intro j hj
    rw [hbytes j hj]
    have hi : S.idxOf j < S.length := List.idxOf_lt_length_of_mem hj
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take]
    exact hk64 _ hi
end Refine.MoulinMajorityFull
