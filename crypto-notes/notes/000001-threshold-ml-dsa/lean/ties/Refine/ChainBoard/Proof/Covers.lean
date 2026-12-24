import Refine.ChainBoard.Statement
import Refine.Seed.Proof.Parse
import Refine.Seed.Proof.Setup
import Rust.Std.Spec

/-! # Covers and the size of a table -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Refine.Seed Rust
open Refine.Seed.Log (bytesOf)

namespace Covers

theorem capsule_val : varve.wire.CAPSULE.val = 1568 := by unfold varve.wire.CAPSULE; rfl

theorem back (l : List U8) : (nats l).map (fun x => unbyte (.ofNat 256 x)) = l := by
  rw [nats, List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
  have : x.val < 256 := by scalar_tac
  rw [Function.comp, id, ← unbyte_byte x]
  congr 1
  exact Fin.ext (by simp [Nat.mod_eq_of_lt this])

theorem headOf_length {st b v} (h : headOf st b = some v) : b.length = 545 := by
  unfold headOf at h
  exact (Proof.Parse.ite_some h).1.1

/-- The bytes of rows 1 to k. -/
def rowBytes (st : varve.setup.Setup) (hd : varve.table.Head) (k : ℕ) : ℕ :=
  ∑ u ∈ Finset.Icc 1 k, packedLen (leafLen st hd u)

theorem rowBytes_succ (st hd k) : rowBytes st hd (k + 1) = rowBytes st hd k + packedLen (leafLen st hd (k + 1)) := by
  unfold rowBytes; rw [Finset.sum_Icc_succ_top (by omega)]

theorem rowBytes_le {st hd} (h : Sized st hd) (k : ℕ) : rowBytes st hd k ≤ k * 2 ^ 23 := by
  induction k with
  | zero => simp [rowBytes]
  | succ k ih =>
    have := Proof.Trees.leafLen_le h (k + 1)
    rw [rowBytes_succ, packedLen]; omega

theorem size_of (st : varve.setup.Setup) (D : Digests) (root : Spec.Dig) (cover : List ℕ) (hd : varve.table.Head)
    (h1 : 48 ≤ cover.length) (h2 : D.root (cover.take (cover.length - 48)) (digAt cover (cover.length - 48)) = root)
    (h3 : headOf st ((cover.take (cover.length - 48)).map fun x => unbyte (.ofNat 256 x)) = some (headView hd)) :
    tableSize st D root cover =
      some (545 + 1568 * hd.missing.length * hd.helpers.length + rowBytes st hd (rowsOf st.plan)) := by
  unfold tableSize
  rw [if_pos ⟨h1, h2⟩, h3]
  simp only [Option.map_some, headView, nats_length, rowBytes, leafLen, ownLen, Nat.mul_assoc]

end Covers
open Covers

theorem table_size_spec [chain_prepared.Ext] (hw : Wide) {D st} (hD : DigestsAre D) (hs : SetupOk st) (root c) :
    posts.table_size st root c ⦃ r => r.map (·.val) = tableSize st D (dig root) (Rust.nats c.val) ⦄ := by
  have hd48 := Proof.Parse.digest_val
  have hc := capsule_val
  unfold Wide at hw
  have hl : (nats c.val).length = c.length := nats_length _
  unfold posts.table_size
  dsimp only
  split
  · rw [spec_ok, tableSize, if_neg (by rw [hl]; scalar_tac)]; rfl
  step as ⟨i2, hi2⟩
  step as ⟨b, hb, hb'⟩
  step as ⟨i4, hi4⟩
  step as ⟨top, htop⟩
  have e2 : i2.val = (nats c.val).length - 48 := by rw [hl]; scalar_tac
  have eb : nats b.val = (nats c.val).take ((nats c.val).length - 48) := by
    rw [hb, ← e2]; simp [nats, List.slice, List.map_take]
  have etop : dig top = digAt (nats c.val) ((nats c.val).length - 48) := by
    rw [Log.Proof.dig_at top c.val i4.val htop (by scalar_tac), show i4.val = (nats c.val).length - 48 by rw [hl]; scalar_tac]
    rfl
  apply spec_bind (Proof.Parse.head_from_bytes st b hs)
  rintro o ⟨ho, hok⟩
  rcases o with _ | hd
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok, Option.map_none]
    unfold tableSize
    dsimp only
    rw [← eb, back, ← ho]
    split <;> rfl
  simp only [branch_some, bind_tc_ok]
  apply spec_bind (hD.2.2.1 b top)
  intro a ha
  rw [array_ne]; simp only [bind_tc_ok]
  split
  · rename_i hne
    rw [spec_ok, tableSize, if_neg]
    · rfl
    · rintro ⟨-, e⟩
      rw [← eb, ← etop, ← ha, Proof.Parse.dig_iff] at e
      simp [e] at hne
  rename_i he
  have he : a = root := by simpa using he
  have hsz : Sized st hd := Proof.rows_mean.2 st hd hs (hok hd rfl).2
  have hp := hsz.1
  have hr : rowsOf st.plan ≤ 2 ^ 21 := by have ⟨_, _, _, _⟩ := hp; unfold rowsOf; omega
  have l545 : b.length = 545 := headOf_length ho.symm
  obtain ⟨-, -, -, m1, m2⟩ := id hsz
  rw [size_of st D _ _ hd (by rw [hl]; scalar_tac) (by rw [← eb, ← etop, ← ha, he]) (by rw [← eb, back, ← ho]; rfl)]
  have mm : 1568 * hd.missing.length * hd.helpers.length ≤ 1568 * 128 * 128 := by gcongr
  step as ⟨i7, hi7⟩
  step as ⟨i9, hi9⟩
  step as ⟨size, hsize⟩
  have es : size.val = 545 + 1568 * hd.missing.length * hd.helpers.length := by
    simp only [hsize, hi9, hi7, hc, alloc.vec.Vec.len_val, Slice.len_val, l545]
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  refine spec_bind (?_ : _ ⦃ (r : Usize) => r.val = size.val + rowBytes st hd (rowsOf st.plan) ⦄) ?_
  · unfold posts.table_size_loop
    refine index_loop _ (fun k (x : Usize) => 1 ≤ k ∧ x.val = size.val + rowBytes st hd (k - 1)) _ _ _ _
      (by scalar_tac) ⟨by simp, by simp [rowBytes]⟩ ?_ ?_
    · rintro i it it' x hi e ⟨h1, h2⟩
      unfold posts.table_size_loop.body
      simp only [e, bind_tc_ok]
      apply spec_bind (Proof.Trees.leaf_len_spec st hd i hsz)
      intro l hl'
      have := Proof.Trees.leafLen_le hsz i.val
      have := rowBytes_le hsz (i.val - 1)
      apply spec_bind (Proof.packed_len_spec l (by rw [hl', packedLen]; omega))
      intro p hp'
      step as ⟨y, hy⟩
      · rw [hp', hl', packedLen]; omega
      refine ⟨y, rfl, by omega, ?_⟩
      obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
      rw [hy, h2, hp', hl', hk, Nat.add_sub_cancel, Nat.add_sub_cancel, rowBytes_succ, Nat.add_assoc]
    · rintro it it' x e ⟨-, h2⟩
      unfold posts.table_size_loop.body
      simp only [e, bind_tc_ok]
      exact ⟨x, rfl, by rw [h2, hi11, hi10, Nat.add_sub_cancel]⟩
  · intro r hr'
    simp only [spec_ok, Option.map_some, hr', es]

theorem digAt_bytesOf (x : List ℕ) (d : Spec.Dig) (rest : List ℕ) : digAt (x ++ bytesOf d ++ rest) x.length = d := by
  funext i
  have hi := i.isLt
  have : (x ++ bytesOf d ++ rest).getD (x.length + i.val) 0 = (d i).val := by
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [Log.Proof.bytesOf_length]; omega), bytesOf, List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn]
  rw [digAt, this]
  exact Fin.ext (by simp)

theorem rows_bytes (st hd) (rows : List varve.table.Row) (k : ℕ) (hu : rows.map (·.u.val) = List.range' 1 k)
    (hr : ∀ rw ∈ rows, RowOk st hd rw) :
    (rows.flatMap fun rw => pack12 (nats rw.values.val)).length = rowBytes st hd k := by
  induction k generalizing rows with
  | zero => rw [List.map_eq_nil_iff.1 hu]; simp [rowBytes]
  | succ k ih =>
    rw [List.range'_concat] at hu
    obtain ⟨l, m, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hu
    obtain ⟨rw, rfl, h3⟩ := List.map_eq_singleton_iff.1 h2
    have h4 := (hr rw (by simp)).2.2.2
    rw [List.flatMap_append, List.length_append, ih l h1 fun x hx => hr x (by simp [hx]), rowBytes_succ,
      List.flatMap_singleton, Proof.pack12_length, nats_length]
    congr 2
    rw [show k + 1 = rw.u.val by omega]
    exact h4

theorem cover_spec [chain_prepared.Ext] (hw : Wide) {D st} (hD : DigestsAre D) (hs : SetupOk st) (t)
    (ht : Setup.TableOk D st t) : posts.cover st t ⦃ c =>
    nats c.val = headBytes t.head ++ bytesOf ((nodesOf D.node (t.rows.val.map (leafOf D (dig t.head.run)))).getD 1 0) ∧
    tableSize st D (Setup.rootOf D t) (nats c.val) = some (Setup.tableBytes t).length ⦄ := by
  unfold Wide at hw
  obtain ⟨hh, hsid, hc, -, hu, hr, htree⟩ := id ht
  have hsz : Sized st t.head := Proof.rows_mean.2 st _ hs hh
  have hp := hsz.1
  have r1 : 1 ≤ rowsOf st.plan := by have := hp.1; unfold rowsOf; omega
  have r2 : rowsOf st.plan ≤ 2 ^ 21 := by have ⟨_, _, _, _⟩ := hp; unfold rowsOf; omega
  have ln : t.rows.val.length = rowsOf st.plan := by simpa using congrArg List.length hu
  set leaves := t.rows.val.map (leafOf D (dig t.head.run)) with hleaves
  have ll : leaves.length = rowsOf st.plan := by rw [hleaves, List.length_map, ln]
  have lt : t.tree.val.length = 2 * widthOf leaves.length := by
    simpa [nodesOf] using congrArg List.length htree
  have wl := Proof.Trees.le_widthOf leaves.length
  unfold posts.cover
  step as ⟨r, er⟩
  have hrow := hr r (er ▸ List.getElem_mem _)
  have u1 : r.u.val = 1 := by
    have := congrArg (·[0]?) hu
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show 0 < t.rows.val.length by omega), Option.map_some] at this
    rw [List.getElem?_range' (by omega)] at this
    rw [er]; simpa using this
  have hle := Proof.Trees.leafLen_le hsz r.u.val
  apply spec_bind (Proof.Trees.to_bytes_spec r ⟨hrow.2.2.1, by
    rw [show r.values.length = leafLen st t.head r.u.val from hrow.2.2.2, packedLen]; omega⟩)
  intro v hv
  apply spec_bind (hD.2.1 _ _ _)
  intro leaf hleaf
  have eleaf : dig leaf = leaves.getD 0 0 := by
    rw [hleaf, deref_val, hv, hleaves, List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map, leafOf]
    simp only [← er, u1]; rfl
  step as ⟨i, hi⟩
  apply spec_bind (Proof.Trees.table_path_spec t 1#usize (by simp only [alloc.vec.Vec.length]; omega)
    (by simp only [alloc.vec.Vec.length]; omega))
  intro p hpath
  rw [if_pos (by simp only [alloc.vec.Vec.length]; scalar_tac)] at hpath
  apply spec_bind (Proof.Trees.climb_spec hD i 0#usize leaf _ (by omega) (by simp))
  intro o ho
  have hc1 := (Proof.paths D.node leaves 0 (by omega)).2.1
  rw [deref_val, hpath, hi, eleaf, htree, ← ll] at ho
  have e0 : t.tree.length / 2 + ((1#usize : Usize).val - 1) = widthOf leaves.length + 0 := by
    simp only [alloc.vec.Vec.length, lt]; simp
  rw [e0, show (0#usize : Usize).val = 0 from rfl, hc1, ← Proof.Trees.nodesOf_getD _ _ (by omega)] at ho
  obtain ⟨top, rfl, etop⟩ := Option.map_eq_some_iff.1 ho
  simp only [core.option.Option.expect, ofOption, bind_tc_ok]
  obtain ⟨-, h2, -, -, h5, -, -, h8, h9⟩ := id hh
  have hn := hs.2.1
  apply spec_bind (Proof.heads.1 t.head (fun j hj => by have := h2 j hj; omega)
    (fun j hj => by have := h5 j hj; omega) (fun x hx => by have := h9 x hx; omega) (by rw [h8]; omega))
  intro out hout
  have h0 := Proof.Parse.head_round_trip st t.head _ hs hh hsid hout
  have l545 := headOf_length h0
  simp only [lift, bind_tc_ok]
  refine spec_mono (extend_spec _ _ (by rw [to_slice_val, l545]; simp; omega)) fun c hc' => ?_
  have ec : nats c.val = headBytes t.head ++ bytesOf (dig top) := by
    rw [hc', nats_append, hout, to_slice_val, Log.Proof.bytesOf_dig]
  have lh : (headBytes t.head).length = 545 := by rw [← hout, nats_length, l545]
  have lc : (nats c.val).length - 48 = (headBytes t.head).length := by
    rw [ec, List.length_append, Log.Proof.bytesOf_length]; omega
  have tk : (nats c.val).take ((nats c.val).length - 48) = headBytes t.head := by rw [lc, ec, List.take_left]
  refine ⟨by rw [ec, etop], ?_⟩
  rw [size_of st D _ _ t.head (by omega) ?_ (by rw [tk, ← hout, back, h0])]
  · rw [Setup.tableBytes, List.length_append, List.length_append, lh, rows_bytes st t.head _ _ hu hr, Session.octets,
      nats_length, show t.capsules.val.length = _ from hc]
  · rw [tk, lc, Setup.rootOf, ← hleaves, ← etop, ec]
    congr 1
    simpa using digAt_bytesOf (headBytes t.head) (dig top) []

theorem covers_claim [chain_prepared.Ext] : Covers := fun hw _ _ hD hs =>
  ⟨table_size_spec hw hD hs, cover_spec hw hD hs⟩

end Refine.ChainBoard.Proof
