import Refine.Frazil.Proof.Garble.Open.Walk
/-! # Seeds and the keys of all holders -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext] {p : Profile} {w : garble.Walk}

theorem uncover_spec (W : Words64) (h : InTwo p) (l : garble.Left) (hl : FitTables p (tablesOf l)) (n : garble.Name) (i : Usize)
    (keys : Slice (Array U8 32#usize)) (without : U64) (hi : i.val < cells p) (hk : keys.val.length = late p + 1) :
    garble.uncover n l i keys without ⦃ r => bytes r.val = uncovered (nameOf n) (tablesOf l) i.val (asKeys keys.val) ∧
      r.val.length = 32 * (late p + 1) ⦄ := by
  have := usize_big
  have hs := h.sizes
  have hb := h.bytes.2.2.2.2.1
  obtain ⟨-, l0, -, -, l3⟩ := hl
  simp only [tablesOf, bytes_length] at l0 l3
  unfold garble.uncover garble.uncover_loop uncovered
  step as ⟨all, ha⟩
  have la : all.val.length = late p + 1 := by rw [← l0, ← ha, nats_length]
  step as ⟨a, ea⟩
  have ea : a.val = 32 * (late p + 1) := by simpa [la] using ea
  have fit : a.val * i.val + a.val ≤ l.rows.val.length := by
    rw [l3, rowBytes, ea, ← Nat.mul_succ, Nat.mul_right_comm 32 (cells p)]; exact Nat.mul_le_mul_left _ hi
  step as ⟨b, eb⟩
  step as ⟨s, es, ls⟩
  step as ⟨c, ec⟩
  have ec : c.val = a.val := by simpa [la, ea] using ec
  have : c.val ≤ s.val.length := by rw [es, List.length_drop]; omega
  step as ⟨t, et, lt⟩
  step as ⟨o, eo⟩
  let Z := (rising l.garblers.val).zip (asKeys keys.val)
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length = a.val ∧ bytes x.val =
    (Z.take k).foldl (init := chunk (32 * (rising l.garblers.val).length) (bytes l.rows.val) i.val) fun r y => coverRow (nameOf n) y.1 i.val y.2 r)
    _ _ _ _ (by simp) ⟨by simpa [eo, ec] using lt, by rw [eo, cut_bytes es et, chunk, l0, ← ea, eb, ec]; rfl⟩ ?_ ?_
  · rintro g it it' x hg e ⟨h1, h2⟩
    have hg : g.val < late p + 1 := by simpa [la] using hg
    simp only [garble.uncover_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
    step as ⟨k, ek⟩
    simp only [lift, bind_tc_ok, uncurry_apply_pair]
    step with cover_row_spec n all.deref g i k without x.slice (by simp; omega) as ⟨y, y1, y2⟩
    refine ⟨_, rfl, y2.trans h1, ?_⟩
    have lz : g.val < Z.length := by simp [Z, l0, hk, hg]
    rw [List.take_add_one, List.getElem?_eq_getElem lz, List.foldl_append, ← h2]
    simp [y1, Z, ha, ek, l0, hg]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [garble.uncover_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [Z, l0, la])] at h2
    exact (spec_ok _).2 ⟨_, rfl, h2, h1.trans ea⟩

/-- The part of garbler g for holder l. -/
def handed (g l : ℕ) (seed bundle : Bytes) : Bytes := if l = g then seed else chunk 32 bundle (if g < l then l - 1 else l)
theorem hand_part_spec {n : ℕ} (g l : Usize) (seed bundle : Slice U8) (out : alloc.vec.Vec U8) (hg : g.val < n) (hl : l.val < n) (hn : n ≤ 32)
    (hs : seed.val.length = 32) (hb : bundle.val.length = 32 * (n - 1)) (ho : out.val.length < 2 ^ 20) :
    garble.hand g l seed bundle out ⦃ r => bytes r.val = bytes out.val ++ handed g.val l.val (bytes seed.val) (bytes bundle.val) ∧
      r.val.length = out.val.length + 32 ⦄ := by
  have := usize_big
  unfold garble.hand handed
  split <;> rename_i c
  · step as ⟨r, hr⟩
    simp [hr, c, hs]
  have c : l.val ≠ g.val := fun d => c (UScalar.eq_of_val_eq d)
  step as ⟨i, ei⟩
  have ei : i.val = if g.val < l.val then 1 else 0 := by
    rw [ei]; by_cases d : g.val < l.val <;> simp [d]
  have : i.val ≤ l.val ∧ l.val - i.val + 1 < n := by split at ei <;> omega
  step as ⟨j, ej⟩
  step as ⟨k, ek⟩
  have : k.val + 32 ≤ bundle.val.length := by omega
  step as ⟨s, es, ls⟩
  have : 32 ≤ s.val.length := by rw [es, List.length_drop]; omega
  step as ⟨t, et, lt⟩
  have lt : t.val.length = 32 := lt
  step as ⟨r, hr⟩
  refine ⟨?_, by simp [hr, lt]⟩
  rw [hr, bytes_append, cut_bytes es et, if_neg c, chunk, ek, ej, ei]
  split <;> rfl
theorem hand_out_spec (g : Usize) (seed bundle : Slice U8) (parts : Slice (alloc.vec.Vec U8)) {m : ℕ} (hg : g.val < parts.val.length)
    (hn : parts.val.length ≤ 32) (hs : seed.val.length = 32) (hb : bundle.val.length = 32 * (parts.val.length - 1)) (hm : m < 2 ^ 20)
    (ho : ∀ l < parts.val.length, (parts.val[l]!).val.length = m) : garble.hand_out g seed bundle parts ⦃ r =>
      r.val.length = parts.val.length ∧ ∀ l < parts.val.length, (r.val[l]!).val.length = m + 32 ∧
        bytes (r.val[l]!).val = bytes (parts.val[l]!).val ++ handed g.val l (bytes seed.val) (bytes bundle.val) ⦄ := by
  unfold garble.hand_out garble.hand_out_loop
  refine slice_loop _ (fun l (v : alloc.vec.Vec U8) => v.val.length = m + 32 ∧
    bytes v.val = bytes (parts.val[l]!).val ++ handed g.val l (bytes seed.val) (bytes bundle.val)) parts parts.len (by simp) ?_ ?_
  · intro l it it' x hl e h1 h2
    simp only [garble.hand_out_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, back, hv, hback⟩
    rw [getElem!_pos x.val _ (by omega), ← hv] at h2
    have lv := ho _ hl
    rw [← h2] at lv ⊢
    step with hand_part_spec g l seed bundle v hg hl hn hs hb (by omega) as ⟨u, u1, u2⟩
    exact ⟨_, u, rfl, by omega, u1, by rw [hback, Slice.set_val_eq]⟩
  · intro it it' x e
    simp [garble.hand_out_loop.body, e]

theorem keys_of_spec (W : Words64) (h : InTwo p) (l : garble.Left) (hl : FitTables p (tablesOf l)) (n : garble.Name) (seeds : Slice U8)
    (b : Usize) (hb : b.val < 2) (hs : 32 * (late p + 1) ≤ seeds.val.length) :
    garble.keys_of p n l seeds b ⦃ r => asKeys r.val = keysOf p (nameOf n) (tablesOf l) (bytes seeds.val) b.val ⦄ := by
  have := usize_big
  have sz := h.sizes
  have by' := h.bytes
  obtain ⟨l4, l0, l1, l2, -⟩ := hl
  simp only [tablesOf, List.length_map] at l0 l1 l2 l4
  unfold garble.keys_of garble.keys_of_loop0 garble.keys_of_loop1 keysOf
  step as ⟨all, ha⟩
  have la : all.val.length = late p + 1 := by rw [← l0, ← ha, nats_length]
  step as ⟨i, ei⟩
  step as ⟨len, el⟩
  rw [ei] at el
  step with zeros_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) p.n (vec_clone _) as ⟨z, hz⟩
  let F (j : ℕ) (g : ℕ × ℕ) : Bytes := handed g.1 j (chunk 32 (bytes seeds.val) g.2) (bundled (nameOf n) g.1 b.val (chunk 32 (bytes seeds.val) g.2)
    (chunk (32 * (p.n.val - 1)) ((asBytes l.garbled.val)[g.2]!.drop (tableBytes p)) b.val))
  let Z := (rising l.garblers.val).zipIdx
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8)) => x.val.length = p.n.val ∧ ∀ j < p.n.val,
      (x.val[j]!).val.length = 32 * k ∧ bytes (x.val[j]!).val = (Z.take k).flatMap (F j))
    (fun x => x.val.length = p.n.val ∧ ∀ j < p.n.val, bytes (x.val[j]!).val = Z.flatMap (F j)) _ _ _ (by simp)
    ⟨by simp [hz], fun j hj => by simp [hz, hj]⟩ ?_ ?_) fun x ⟨x1, x2⟩ => ?_
  · rintro g it it' x hg e ⟨h1, h2⟩
    have hg : g.val < late p + 1 := by simpa [la] using hg
    simp only [garble.keys_of_loop0.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨seed, es, ls⟩
    step as ⟨v, ev⟩
    have lv : v.val.length = garbledBytes p := by simpa using l2 (bytes v.val) (List.mem_map_of_mem (ev ▸ List.getElem_mem _))
    rw [garbledBytes] at lv
    step with table_bytes_spec W h as ⟨t, et⟩
    have : b.val * len.val ≤ len.val := by interval_cases b.val <;> omega
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨s, e6, l6⟩
    have : len.val ≤ s.val.length := by rw [e6, List.length_drop]; omega
    step as ⟨s1, e7, l7⟩
    step as ⟨u, eu⟩
    step as ⟨a, ea⟩
    simp only [lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, y1, y2⟩
    step as ⟨a', ea'⟩
    obtain rfl : a' = a := ea'.trans ea.symm
    have ga : a'.val = (rising l.garblers.val)[g.val] := by simp [← ha, nats, ea]
    have lt : a'.val < p.n.val := rising_lt l4 (ga ▸ List.getElem_mem _)
    have ls : seed.val.length = 32 := by have : seed.val.length = i3.val - i1.val := ls; omega
    have es : bytes seed.val = chunk 32 (bytes seeds.val) g.val := by
      rw [es, chunk, ← bytes_drop, ← bytes_take, List.slice, ← e1, show i3.val - i1.val = 32 by omega]
    have eu' : bytes u.val = chunk (32 * (p.n.val - 1)) ((asBytes l.garbled.val)[g.val]!.drop (tableBytes p)) b.val := by
      rw [eu, cut_bytes e6 e7, chunk, List.drop_drop, asBytes_get _ (by omega), ← ev, e5, e4, et, el, Nat.mul_comm b.val]
    have lu : u.val.length = len.val := by rw [eu]; exact l7
    step with hand_out_spec a' seed (alloc.vec.Vec.deref ⟨y⟩) x.slice (m := 32 * g.val) (by simpa [h1] using lt) (by simp; omega) ls
      (by simp [y2, lu, h1, el]) (by omega) (fun j hj => (h2 j (by simpa [h1] using hj)).1) as ⟨r, r1, r2⟩
    simp only [slice_val, h1, deref_val, vec_mk_val] at r1 r2 y1
    refine ⟨_, rfl, r1, fun j hj => ⟨(r2 j hj).1.trans (by omega), ?_⟩⟩
    show bytes (r.val[j]!).val = _
    rw [(r2 j hj).2, (h2 j hj).2, List.take_add_one, List.getElem?_eq_getElem (by simp [Z, l0, hg]), List.flatMap_append, y1, es, eu', ga]
    simp [Z, F]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [garble.keys_of_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun j hj => ?_⟩
    rw [(h2 j hj).2, List.take_of_length_le (by simp [Z, l0, la])]
  refine index_loop _ (fun k (o : alloc.vec.Vec (Array U8 64#usize)) =>
    asKeys o.val = (List.range k).map fun j => keyOf (nameOf n) j b.val (Z.flatMap (F j))) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' o hj e ho
    have lo : o.val.length = j.val := by simpa using congrArg List.length ho
    simp only [garble.keys_of_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, ev⟩
    step as ⟨k, ek⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, List.range_succ, List.map_append, ← ho, asKeys, List.map_append, List.map_singleton, List.map_singleton, ek, ← x2 _ hj,
      getElem!_pos x.val _ (by omega), ← ev, deref_val]
  · rintro it it' o e ho
    simp only [garble.keys_of_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩

end Refine.Frazil.Proof
