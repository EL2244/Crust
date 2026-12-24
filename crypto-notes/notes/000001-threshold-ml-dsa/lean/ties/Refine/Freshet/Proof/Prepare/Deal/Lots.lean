import Refine.Freshet.Proof.Prepare.Deal.Parts
/-! # deal.rs: the loops that form the lots of a dealer -/
noncomputable section
namespace Refine.Freshet.Prepare.Deals
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open ControlFlow
open Refine.RangeKeys (vidx srange sto sfrom vto vfrom vpush vext aext dext vfill zmut zref znew uadd umul copy32 extend32 q_val
  small_cast8 small_cast32 fq_length fq_append fq_take fq_drop fq_cut bytes_cut cut_length rowsOf_row range_map_get list_ext!
  push_loop lagrange_spec blend_spec lagrange_len blend_length pack_length put_values_spec)
open Refine.RangeKeys (setSlice_eq vmut seed_bytes_spec)
section
variable {T : Type}
theorem write_range (v : alloc.vec.Vec T) (a b : Usize) (n : ℕ) (h1 : b.val = a.val + n) (h2 : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩ ⦃ s back => s.val.length = n ∧
      ∀ t : Slice T, t.val.length = n → (back t).val = v.val.take a.val ++ t.val ++ v.val.drop b.val ⦄ := by
  step as ⟨s, back, t1, t2, t3⟩
  refine ⟨t2.trans (by omega), fun t ht => ?_⟩
  rw [t3, alloc.vec.Vec.setSlice!, vec_mk_val (Slice.setSlice! _ _ _), Slice.setSlice!_val, show v.slice.val = v.val from rfl,
    setSlice_eq _ _ _ (by omega), ht, h1]
theorem write_to (v : alloc.vec.Vec T) (b : Usize) (h2 : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨b⟩ ⦃ s back => s.val.length = b.val ∧
      ∀ t : Slice T, t.val.length = b.val → (back t).val = t.val ++ v.val.drop b.val ⦄ := by
  step as ⟨s, back, t1, t2, t3⟩
  exact ⟨t2, fun t ht => by rw [t3, setSlice_eq _ _ _ (by omega), ht]; simp⟩
theorem write_from (v : alloc.vec.Vec T) (a : Usize) (n : ℕ) (h : v.val.length = a.val + n) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩ ⦃ s back => s.val.length = n ∧
      ∀ t : Slice T, t.val.length = n → (back t).val = v.val.take a.val ++ t.val ⦄ := by
  step as ⟨s, back, t1, t2, t3⟩
  refine ⟨by rw [t1, List.length_drop]; omega, fun t ht => ?_⟩
  rw [t3, setSlice_eq _ _ _ (by omega), List.drop_of_length_le (by omega), List.append_nil]
theorem whole_array {N : Usize} (a : Std.Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
theorem copy_over (c : core.marker.Copy T) (s t : Slice T) (h : s.val.length = t.val.length) :
    core.slice.Slice.copy_from_slice c s t ⦃ r => r = t ⦄ := core.slice.Slice.copy_from_slice.step_spec c s t h
theorem flat_length {f : ℕ → List T} {c : ℕ} (h : ∀ a, (f a).length = c) (k : ℕ) : ((List.range k).flatMap f).length = c * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, h, Nat.mul_succ]
theorem flat_succ (f : ℕ → List T) (k : ℕ) : (List.range (k + 1)).flatMap f = (List.range k).flatMap f ++ f k := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
/-- The parts of a list around the first c of a run of equal values. -/
theorem around {A B : List T} {z : T} {p c r n : ℕ} (hA : A.length = p) (hn : n = c + r) :
    (A ++ .replicate n z ++ B).take p = A ∧ cut (A ++ .replicate n z ++ B) p c = .replicate c z ∧
      (A ++ .replicate n z ++ B).drop (p + c) = .replicate r z ++ B := by
  rw [hn, List.replicate_add, cut, ← List.drop_drop, List.append_assoc, List.append_assoc, List.drop_left' hA]
  exact ⟨List.take_left' hA, List.take_left' List.length_replicate, List.drop_left' List.length_replicate⟩
theorem cut_head {A B : List T} {o p n : ℕ} (h : p + n ≤ o) (ho : o ≤ A.length) : cut (A.take o ++ B) p n = cut A p n := by
  rw [cut, cut, List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega), List.drop_take,
    List.take_take, min_eq_left (by omega)]
theorem mapIdx_range {S : Type} (f : ℕ → T) (h : ℕ → T → S) (n : ℕ) :
    ((List.range n).map f).mapIdx h = (List.range n).map fun u => h u (f u) :=
  List.ext_getElem (by simp) fun u _ _ => by simp
end
theorem words_clone (v : alloc.vec.Vec U32) : (core.clone.CloneallocvecVec core.clone.CloneU32).clone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem fq_zeros (n : ℕ) : fq (.replicate n 0#u32) = .replicate n 0 := by simp [fq]
theorem red_zeros (n : ℕ) : Red (.replicate n 0#u32) := fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
theorem bodyAt_succ (a : ℕ) : sh.bodyAt g (a + 1) = sh.bodyAt g a + if a < sh.keyLots then 4416 else 192 * g.s.bits := by
  unfold Shape.bodyAt
  split_ifs with h1 h2 h2
  · omega
  · omega
  · rw [show a + 1 - sh.keyLots = 0 by omega, show sh.keyLots = a + 1 by omega]; omega
  · rw [show a + 1 - sh.keyLots = a - sh.keyLots + 1 by omega, Nat.mul_succ]; omega
theorem form_vals (sid : Bytes) (i a : ℕ) (seed : Bytes) : (form O g sh sid i a seed).vals.length = 17 := by
  unfold form
  split <;> simp [draw, valsG]
theorem atSlot_length (t : Lot) (u : ℕ) : (t.atSlot g.s u).length = g.s.width := by
  rw [Lot.atSlot, List.length_map, List.length_range]

/-- The masks at the end of the rows at the slots. -/
theorem masks_loop (fresh : Slice U32) (n lots width opened tail : Usize) (high : alloc.vec.Vec (alloc.vec.Vec U32))
    (z : alloc.vec.Vec U32) (hr : Red fresh.val) (hl : opened.val + tail.val + 10 * n.val ≤ fresh.val.length)
    (h0 : high.val = .replicate n.val z) (hz : z.val = .replicate (width.val * lots.val + 10) 0#u32) :
    deal.Dealing.new_loop0 ⟨0#usize, n⟩ fresh lots width opened tail ⟨high⟩ ⦃ r => AllRed r.val.val ∧ rowsOf r.val.val =
      (List.range n.val).map fun u => .replicate (width.val * lots.val) 0 ++ cut (fq fresh.val) (opened.val + tail.val + 10 * u) 10 ⦄ := by
  obtain ⟨-, -, -, c, -⟩ := deal_sizes
  have hm := fresh.property
  have lz : width.val * lots.val + 10 ≤ Usize.max := by rw [← List.length_replicate (n := _ + 10) (a := 0#u32), ← hz]; exact z.property
  unfold deal.Dealing.new_loop0
  refine index_loop _ (fun k (y : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32))) => y.val.val.length = n.val ∧ ∀ u < n.val,
    (y.val.val[u]!).val = .replicate (width.val * lots.val) 0#u32 ++
      if u < k then cut fresh.val (opened.val + tail.val + 10 * u) 10 else .replicate 10 0#u32) _ 0#usize n _ (by simp)
    ⟨by simp [h0], fun u hu => by simp [h0, hu, hz, List.replicate_add]⟩ ?_ ?_
  · rintro s it it' y hs e ⟨y1, y2⟩
    unfold deal.Dealing.new_loop0.body
    simp only [e, zmut, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (uadd _ _ (by omega)); intro p ep
    apply spec_bind (umul _ _ (by rw [c]; omega)); intro p1 ep1
    rw [c] at ep1
    apply spec_bind (uadd _ _ (by omega)); intro a ea
    apply spec_bind (vmut _ s (by omega)); rintro ⟨v, back⟩ ⟨ev, hb⟩
    simp only [uncurry_apply_pair]
    have e1 := ev ▸ y2 s.val hs
    rw [if_neg (lt_irrefl _)] at e1
    apply spec_bind (umul _ _ (by omega)); intro p2 ep2
    apply spec_bind (write_from v p2 10 (by rw [e1, ep2]; simp)); rintro ⟨t, back'⟩ ⟨t1, t2⟩
    simp only [uncurry_apply_pair]
    apply spec_bind (uadd _ _ (by omega)); intro b eb
    apply spec_bind (srange fresh a b 10 (by omega) (by omega)); rintro t' ⟨t3, t4⟩
    apply spec_bind (copy_over _ t t' (t1.trans t4.symm)); rintro _ rfl
    refine (spec_ok _).2 ⟨_, rfl, by simp only [hb, List.length_set, y1], fun u hu => ?_⟩
    simp only [hb]
    by_cases k : u = s.val
    · rw [k, getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self, t2 _ t4, e1, ep2,
        List.take_left' List.length_replicate, if_pos (Nat.lt_succ_self _), t3, ea, ep, ep1]
    · rw [getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (Ne.symm k), ← getElem!_pos _ u (by omega), y2 u hu]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' y e ⟨y1, y2⟩
    unfold deal.Dealing.new_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨y, rfl, fun v hv => ?_, list_ext! (by simp [rowsOf, y1]) fun u hu => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hv
      rw [← getElem!_pos _ u hu, y2 u (by omega), if_pos (by omega)]
      exact (red_zeros _).append (hr.cut _ _)
    · rw [rowsOf_length, y1] at hu
      rw [rowsOf_row, y2 u hu, if_pos hu, range_map_get _ hu, fq_append, fq_zeros, fq_cut]

/-- The low row, the rows at the slots, the digests, the bodies and the listed openings after k lots. -/
structure After (g : Group) (sh : Shape) (lot : ℕ → Lot) (hide : ℕ → Bytes) (head tail : Vals) (mask : ℕ → Vals) (k : ℕ)
    (zero : List U32) (high : List (alloc.vec.Vec U32)) (ds back ls : List U8) : Prop where
  (red : Red zero) (reds : AllRed high)
  (low : fq zero = head ++ (List.range (min k sh.keyLots)).flatMap (fun a => (lot a).vals) ++ .replicate (17 * (sh.keyLots - k)) 0 ++ tail)
  (rows : rowsOf high = (List.range g.s.slots).map fun u =>
    (List.range k).flatMap (fun a => (lot a).atSlot g.s u) ++ .replicate (g.s.width * (sh.lots g - k)) 0 ++ mask u)
  (digests : bytes ds = (List.range (min k sh.keyLots)).flatMap fun a => (lot a).digest) (count : ds.length = 64 * min k sh.keyLots)
  (bodies : bytes back = (List.range k).flatMap fun a => (lot a).body) (size : back.length = sh.bodyAt g k) (cap : back.length ≤ 4416 * k)
  (listed : bytes ls = (List.range' sh.keyLots (k - sh.keyLots)).flatMap hide) (more : ls.length = 48 * (k - sh.keyLots))

variable [X : Ext]
theorem lots_loop (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (sid : A64) (i : U8) (fresh tail : Vals) (mask : ℕ → Vals)
    (n width opened : Usize) (key : zeroize.Zeroizing (Std.Array U8 51#usize)) (zero : alloc.vec.Vec U32)
    (high : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32))) (ds back ls : alloc.vec.Vec U8) (hn : n.val = (shapeOf x).lots g)
    (hw : width.val = g.s.width) (ho : opened.val = (shapeOf x).openingsAt g) (hf : (shapeOf x).openingsAt g ≤ fresh.length) :
    let lot a := form O g (shapeOf x) (bytes sid.val) i.val a (seedBytes (cut fresh (17 * a) 17))
    let I := After g (shapeOf x) lot (fun a => listed O (bytes sid.val) i.val a (bytes key.val.val) (lot a).op)
      (fresh.take ((shapeOf x).openingsAt g)) tail mask
    I 0 zero.val high.val.val ds.val back.val ls.val →
    deal.Dealing.new_loop1 ⟨0#usize, n⟩ grp.setting.n grp.setting.f grp.setting.t grp.setting.slots grp.setting.degree
      grp.setting.groups grp.setting.bits grp.setting.span grp.setting.nonce_second grp.setting.inverses grp.members grp.basis x sid i
      width opened zero high key ds back ls ⦃ r => I n.val r.1.val r.2.1.val.val r.2.2.1.val r.2.2.2.1.val r.2.2.2.2.val ⦄ := by
  intro lot I h0
  have hG := U.group
  have hW : 2 ^ 62 ≤ Usize.max := U.wide
  have hs := hG.setting.ok.sizes
  obtain ⟨c, -⟩ := deal_sizes
  obtain ⟨-, -, -, -, -, -, -, s0, -, -, s1, -⟩ := hx.sizes hG.setting.ok
  obtain ⟨-, -, -, s3, s4⟩ := g.sizes hG.setting.ok
  have eo : (shapeOf x).openingsAt g = 17 * (shapeOf x).lots g := rfl
  have lh : (fresh.take ((shapeOf x).openingsAt g)).length = (shapeOf x).openingsAt g := by rw [List.length_take]; omega
  have lv : ∀ k, ((List.range k).flatMap fun a => (lot a).vals).length = 17 * k := flat_length fun a => form_vals _ _ _ _
  have la : ∀ u k, ((List.range k).flatMap fun a => (lot a).atSlot g.s u).length = g.s.width * k := fun u =>
    flat_length fun a => atSlot_length _ _
  unfold deal.Dealing.new_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U32 × zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32)) × alloc.vec.Vec U8 ×
    alloc.vec.Vec U8 × alloc.vec.Vec U8) => I k r.1.val r.2.1.val.val r.2.2.1.val r.2.2.2.1.val r.2.2.2.2.val) _ 0#usize n _ (by simp) h0 ?_ ?_
  · rintro a it it' ⟨z, hi, d, b, l⟩ ha e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have lz := congrArg List.length h3
    rw [fq_length, List.length_append, List.length_append, List.length_append, lh, lv, List.length_replicate] at lz
    have wa : g.s.width * a.val ≤ 768 * 2 ^ 15 := Nat.mul_le_mul s4 (by omega)
    have wr : g.s.width * ((shapeOf x).lots g - a.val) = g.s.width + g.s.width * ((shapeOf x).lots g - (a.val + 1)) := by
      rw [show (shapeOf x).lots g - a.val = (shapeOf x).lots g - (a.val + 1) + 1 by omega, Nat.mul_succ, Nat.add_comm]
    unfold deal.Dealing.new_loop1.body
    simp only [e, znew, zref, zmut, whole_array, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (umul _ _ (by rw [c]; omega)); intro p ep
    rw [c] at ep
    apply spec_bind (seed_bytes_spec z.deref p (by rwa [deref_val]) (by rw [deref_val]; omega)); intro seed es
    rw [deref_val, h3, List.append_assoc, List.append_assoc, cut_head (by omega) hf, ep] at es
    apply spec_bind (umul _ _ (by rw [hw]; omega)); intro w ew
    rw [hw] at ew
    have h4' : rowsOf hi.val.slice.val = _ := h4
    apply spec_bind (form_spec U hx sid i a seed.to_slice hi.val.slice w (by rw [Short, Refine.RangeKeys.alen]; decide) h2
      (by rw [← rowsOf_length, h4', List.length_map, List.length_range]) fun r hr => ?_)
    swap
    · rw [h4'] at hr
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hr
      exact (around ((la u _).trans ew.symm) wr).2.1
    rintro ⟨y, rows⟩ ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
    rw [to_slice_val, es] at f1 f2 f3 f6 f9
    simp only [uncurry_apply_pair]
    have g4 : rowsOf rows.val = (List.range g.s.slots).map fun u => (List.range (a.val + 1)).flatMap (fun a => (lot a).atSlot g.s u) ++
        .replicate (g.s.width * ((shapeOf x).lots g - (a.val + 1))) 0 ++ mask u := by
      rw [f9, h4', mapIdx_range]
      refine List.map_congr_left fun u _ => ?_
      obtain ⟨k1, -, k3⟩ := around (B := mask u) (z := (0 : Fq)) ((la u _).trans ew.symm) wr
      rw [k1, k3, flat_succ, ← List.append_assoc]
    have lb : y.body.val.length ≤ 4416 := by rw [f7]; split <;> omega
    apply spec_bind (dext b y.body (by omega)); rintro b' ⟨b1, b2⟩
    have g7 : bytes b'.val = (List.range (a.val + 1)).flatMap fun a => (lot a).body := by rw [b1, h7, f1, flat_succ]
    have g8 : b'.val.length = (shapeOf x).bodyAt g (a.val + 1) := by rw [bodyAt_succ, b2, h8, f7]
    apply spec_bind (key_lots_spec U.wide hG hx); intro m em
    split
    · have k : a.val < (shapeOf x).keyLots := em ▸ ‹a < m›
      rw [min_eq_left k.le] at h3 h5 h6 lz
      apply spec_bind (aext 64 d y.digest (by omega)); rintro d' ⟨d1, d2⟩
      apply spec_bind (umul _ _ (by rw [c]; omega)); intro p1 e1
      rw [c] at e1
      apply spec_bind (uadd _ _ (by omega)); intro p2 e2
      apply spec_bind (uadd _ _ (by scalar_tac)); intro p3 e3
      replace e3 : p3.val = a.val + 1 := e3
      apply spec_bind (umul _ _ (by rw [c]; omega)); intro p4 e4
      rw [c] at e4
      apply spec_bind (uadd _ _ (by omega)); intro p5 e5
      apply spec_bind (write_range z p2 p5 17 (by omega) (by omega)); rintro ⟨t, put⟩ ⟨t1, t2⟩
      simp only [uncurry_apply_pair]
      apply spec_bind (copy_over _ t _ (by rw [deref_val, t1, f5])); rintro _ rfl
      have ez := t2 y.drawn.values.deref (by rw [deref_val, f5])
      rw [deref_val] at ez
      obtain ⟨k1, -, k3⟩ := around (A := fresh.take ((shapeOf x).openingsAt g) ++ (List.range a.val).flatMap fun a => (lot a).vals)
        (B := tail) (z := (0 : Fq)) (p := p2.val) (c := 17) (r := 17 * ((shapeOf x).keyLots - (a.val + 1)))
        (n := 17 * ((shapeOf x).keyLots - a.val)) (by rw [List.length_append, lh, lv]; omega) (by omega)
      refine (spec_ok _).2 ⟨_, rfl, ez ▸ ((h1.take _).append f4).append (h1.drop _), f8, ?_, g4, ?_, by dsimp only; omega, g7, g8,
        by dsimp only; omega, by rw [show a.val + 1 - (shapeOf x).keyLots = a.val - (shapeOf x).keyLots by omega]; exact h10,
        by dsimp only; omega⟩
      · dsimp only
        rw [ez, fq_append, fq_append, fq_take, fq_drop, h3, show p5.val = p2.val + 17 by omega, k1, k3, f6, min_eq_left k, flat_succ]
        simp only [List.append_assoc, lot]
      · dsimp only
        rw [d1, h5, f2, min_eq_left k, flat_succ]
    · have k : (shapeOf x).keyLots ≤ a.val := em ▸ Nat.le_of_not_lt ‹¬ a < m›
      rw [min_eq_right k] at h3 h5 h6
      apply spec_bind (label_listed_spec U.runs U.wide sid i a key.val.to_slice y.drawn.bytes.to_slice
        (by rw [Short, Refine.RangeKeys.alen]; decide) (Refine.RangeKeys.alen _))
      intro o eo'
      apply spec_bind (aext 48 l o (by omega)); rintro l' ⟨l1, l2⟩
      have k' : min (a.val + 1) (shapeOf x).keyLots = (shapeOf x).keyLots := min_eq_right (k.trans (Nat.le_succ _))
      refine (spec_ok _).2 ⟨_, rfl, h1, f8, ?_, g4, by rw [k']; exact h5, by rw [k']; exact h6, g7, g8, by dsimp only; omega, ?_, by dsimp only; omega⟩
      · dsimp only
        rw [h3, k', Nat.sub_eq_zero_of_le k, Nat.sub_eq_zero_of_le (k.trans (Nat.le_succ _))]
      · dsimp only
        rw [l1, h10, eo', to_slice_val, to_slice_val, f3, Nat.succ_sub k, List.range'_concat, List.flatMap_append,
          List.flatMap_singleton, Nat.one_mul, Nat.add_sub_cancel' k]
  · rintro it it' ⟨z, hi, d, b, l⟩ e hs
    unfold deal.Dealing.new_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩

end Refine.Freshet.Prepare.Deals
