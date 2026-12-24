import Refine.SeedEngineFirm.Proof.Sheet.Plain
/-! # One row with products -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Book IsRows IsBook overTwo)
open seed_engine.firm.account.sheet (Sheet)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
variable {R T : Type} [CommRing R] {C : Field R T} {s : Sheet} {p : Page}

def lenOf (d : store.Data) : ℕ := (ksOf d).length + (fsOf d).length + (psOf d).length + (lsOf d).length + (largeOf d).length
theorem len_spec (d : store.Data) : firm.account.forms.len d ⦃ r => r.val = lenOf d ⦄ := by
  have : lenOf d ≤ Usize.max := by
    cases d <;> simp [lenOf, ksOf, fsOf, psOf, lsOf, largeOf]
  unfold firm.account.forms.len lenOf at *
  refine spec_bind (dataK_spec d) fun a ha => spec_bind (dataF_spec d) fun b hb => spec_bind (Usize.add_spec (by simp [ha, hb]; omega)) fun i hi => ?_
  simp only [Slice.len_val, Slice.length, ha, hb] at hi
  refine spec_bind (dataP_spec d) fun c hc => spec_bind (Usize.add_spec (by simp [hc]; omega)) fun j hj => ?_
  simp only [Slice.len_val, Slice.length, hc] at hj
  refine spec_bind (dataL_spec d) fun e he => spec_bind (Usize.add_spec (by simp [he]; omega)) fun k hk => ?_
  simp only [Slice.len_val, Slice.length, he] at hk
  refine spec_bind (large_spec d) fun f hf => spec_mono (Usize.add_spec (by simp [hf]; omega)) fun l hl => ?_
  simp only [Slice.len_val, Slice.length, hf] at hl
  omega
theorem lend {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i
    ⦃ x back => x = v.val[i.val] ∧ ∀ c, (back c).val = v.val.set i.val c ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  exact spec_mono (alloc.vec.Vec.index_mut_usize_spec v i h) fun ⟨_, _⟩ ⟨e1, e2⟩ => ⟨e1, fun c => by rw [e2]; simp⟩
theorem lend' {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) : v.index_mut_usize i
    ⦃ x back => x = v.val[i.val] ∧ ∀ c, (back c).val = v.val.set i.val c ⦄ := alloc.vec.Vec.index_mut_slice_index v i ▸ lend v i h
theorem rings_val : check.prove.RINGS.val = [.K, .F, .P26, .L 17#usize, .L 22#usize, .Large6] := by unfold check.prove.RINGS; rfl
theorem among (s : Slice Ring) (r : Ring) : core.slice.Slice.contains program.Ring.Insts.CoreCmpPartialEqRing s r = ok (decide (r ∈ s.val)) := by
  convert contains_eq program.Ring.Insts.CoreCmpPartialEqRing ringEq_eq s r
theorem zip_range (x y : List R) (h : y.length = x.length) (r : Rows R) :
    (List.range x.length).foldl (fun r i => r.product (x.getD i 0) (y.getD i 0)) r = (x.zip y).foldl (fun r p => r.product p.1 p.2) r := by
  rw [← List.foldl_map (f := fun i => (x.getD i 0, y.getD i 0)) (g := fun (r : Rows R) p => r.product p.1 p.2)]
  congr 1
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have : i < x.length := by simpa using h1
  simp [List.getD_eq_getElem?_getD, this, h ▸ this]

variable (W : Words64)
include W
theorem row_on {get set see put} (S : Shelf C get set see put) {I} (L : Prove.Wipes I) (h : IsSheet s p) (count : Usize)
    (hr : p.Room (2 * count.val + 8)) (ring) (hf : ring ∈ [program.Ring.K, .F, .P26, .Large6]) (a b c : alloc.vec.Vec T) (ga : ∀ u ∈ a.val, C.good u)
    (gb : ∀ u ∈ b.val, C.good u) (gc : ∀ u ∈ c.val, C.good u) (la : a.val.length = count.val) (lb : b.val.length = count.val) (lc : c.val.length = 1)
    (len : ∀ v, lenOf (C.data v) = v.val.length) (sized : ∀ m n v, v.val.length = n → Sized m ring n (C.data v))
    (one : ∀ s z m i, firm.account.sheet.Sheet.add_one s ring (C.data c) (z, m) i = do
      let u ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) c i
      let (k, r) ← check.prove.Rows.row I (get s.book) u
      ok (.Ok k, { s with book := set s.book r }))
    (two : ∀ s i (_ _ : Unit), firm.account.sheet.Sheet.product s ring (C.data a) (C.data b) i = do
      let u ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) b i
      let (k, r) ← check.prove.Rows.product I (get s.book) u v
      ok (.Ok k, { s with book := set s.book r })) :
    firm.account.sheet.Sheet.row s ring (C.data a) (C.data b) (C.data c) ⦃ r s' => Added p (le 1 6 ++ le 1 (ringByte ring) ++ le 4 count.val)
      (some (put p.book ((see p.book).append ((a.val.map C.el).zip (b.val.map C.el), (c.val.map C.el).getD 0 0)))) r s' ⦄ := by
  obtain ⟨ht, r1, r2⟩ := hr
  unfold firm.account.sheet.Sheet.row
  refine spec_bind (len_spec _) fun n hn => ?_
  obtain rfl : n = count := UScalar.eq_of_val_eq (by rw [hn, len, la])
  simp only [lift, bind_tc_ok, among, to_slice_val, rings_val]
  refine spec_bind (Pₘ := fun x => x = (ring, true)) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp) ?_
  rintro _ rfl
  simp only [uncurry_apply_pair, if_true]
  refine spec_bind (len_spec _) fun i hi => ?_
  rw [if_neg (by rw [len, lb] at hi; scalar_tac)]
  refine spec_bind (len_spec _) fun j hj => ?_
  rw [if_neg (by rw [len, lc] at hj; scalar_tac)]
  refine spec_bind (mark_spec ring) fun k hk => titled W h (by omega) _ (by simp) n (b := le 1 6 ++ le 1 (ringByte ring)) (by rw [← hk]; rfl) fun v _ hv => ?_
  refine spec_bind (sized_spec W ring _ n _ (by simp) (by omega)) fun b1 e1 => ?_
  rw [if_pos (e1.2 (sized _ _ _ la))]
  refine spec_bind (sized_spec W ring _ n _ (by simp) (by omega)) fun b2 e2 => ?_
  rw [if_pos (e2.2 (sized _ _ _ lb))]
  refine spec_bind (sized_spec W ring _ _ _ (by simp) (by simp)) fun b3 e3 => ?_
  rw [if_pos (e3.2 (sized _ _ _ (by simpa using lc)))]
  have f := fine (S.ok h.book.2.1)
  have e := (S.count p.book (see p.book)).2
  refine spec_bind (rows_loop (C := C) S (op := (firm.account.sheet.Sheet.product · ring (C.data a) (C.data b) ·))
    (f := fun r i => r.product ((a.val.map C.el).getD i 0) ((b.val.map C.el).getD i 0))
    (fun r _ => ⟨longer_product r _ _, by simp [size, Rows.product]; omega⟩) n { s with named := v } (S.read h.book.1) f (by omega) ?_) ?_
  · intro s i y hi hy ro
    simp only [two s i () ()]
    refine spec_bind (item (φ := C.el) a i ga (by simp; omega)) fun u hu => spec_bind (item (φ := C.el) b i gb (by simp; omega)) fun v hv => ?_
    exact spec_bind (Prove.product_of W L hy ro hu hv) fun ⟨n, u⟩ h => (spec_ok _).2 ⟨⟨n, rfl⟩, u, rfl, h.2⟩
  rintro ⟨_, _⟩ ⟨rfl, u, rfl, hu⟩
  rw [← la, ← List.length_map C.el, zip_range _ _ (by simp; omega)] at hu
  have g := longer_fold (fun r (p : R × R) => longer_product r p.1 p.2) ((a.val.map C.el).zip (b.val.map C.el)) (see p.book)
  have g' := size_products (see p.book) ((a.val.map C.el).zip (b.val.map C.el))
  rw [show ((a.val.map C.el).zip (b.val.map C.el)).length = n.val by simp; omega] at g'
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_mono (add_sized W 1#usize (h.fixed.1 ▸ ht) (by simp) S (sized _ _ _ (by simpa using lc)) (l := [(c.val.map C.el).getD 0 0]) (by simp)
    (fun z m _ _ s i y hi hy ro => ?_) (by rw [S.lens.1]; exact hu) (g.1 f) (by omega)) ?_
  · rw [one]
    obtain rfl : i = 0#usize := by simp at hi; scalar_tac
    exact spec_bind (item (φ := C.el) c _ gc (by simp; omega)) fun u hu => ends_row W L hy ro hu _
  rintro ⟨_, _⟩ ⟨rfl, u', rfl, hu'⟩
  refine ⟨rfl, ?_⟩
  simp only [S.lens.2.1]
  refine S.sheet hv hu' (longer_append ..) (closed_append f _) ?_
  have := (S.count p.book ((see p.book).append ((a.val.map C.el).zip (b.val.map C.el), (c.val.map C.el).getD 0 0))).1
  rw [show size (Rows.append _ _) = _ from (size_rows _ [_]).1, g', List.length_singleton] at this
  exact lt_of_le_of_lt (Nat.le_of_add_le_add_right (this.le.trans (by omega))) (show entries p.book + n.val + 1 < _ by omega)
theorem row_spec (h : IsSheet s p) (count : Usize) (hr : p.Room (2 * count.val + 8)) {m} (ring a b c x y z) (ha : IsVec m 1 ring count.val a x)
    (hb : IsVec m 1 ring count.val b y) (hc : IsVec m 1 ring 1 c z) (ta : x.There) (tb : y.There) (tc : z.There) :
    firm.account.sheet.Sheet.row s ring a b c ⦃ r s' => if ring ∈ [program.Ring.K, .F, .P26, .Large6] then
      Added p (le 1 6 ++ le 1 (ringByte ring) ++ le 4 count.val) (some (productRow ring x y z p.book)) r s' else r = .Err .Order ∧ s' = s ⦄ := by
  cases ring
  case K =>
    obtain ⟨a, rfl, rfl, la⟩ := IsVec.k ha ta
    obtain ⟨b, rfl, rfl, lb⟩ := IsVec.k hb tb
    obtain ⟨c, rfl, rfl, lc⟩ := IsVec.k hc tc
    refine spec_mono (row_on W shelfK wipesK h count hr .K (by simp) a b c (by simp [fieldK]) (by simp [fieldK]) (by simp [fieldK]) la lb lc (fun _ => by simp [lenOf, ksOf, fsOf, psOf, lsOf, largeOf, fieldK])
      (fun _ _ _ h => ⟨rfl, h⟩) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) fun ⟨_, _⟩ h => (if_pos (by simp)).mpr h
  case F =>
    obtain ⟨a, rfl, rfl, la, ga⟩ := IsVec.f ha ta
    obtain ⟨b, rfl, rfl, lb, gb⟩ := IsVec.f hb tb
    obtain ⟨c, rfl, rfl, lc, gc⟩ := IsVec.f hc tc
    refine spec_mono (row_on W shelfF wipesF h count hr .F (by simp) a b c ga gb gc la lb lc (fun _ => by simp [lenOf, ksOf, fsOf, psOf, lsOf, largeOf, fieldF])
      (fun _ _ _ h => ⟨rfl, h⟩) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) fun ⟨_, _⟩ h => (if_pos (by simp)).mpr h
  case P26 =>
    obtain ⟨a, rfl, rfl, la, ga⟩ := IsVec.p26 ha ta
    obtain ⟨b, rfl, rfl, lb, gb⟩ := IsVec.p26 hb tb
    obtain ⟨c, rfl, rfl, lc, gc⟩ := IsVec.p26 hc tc
    refine spec_mono (row_on W shelfP wipesP h count hr .P26 (by simp) a b c ga gb gc la lb lc (fun _ => by simp [lenOf, ksOf, fsOf, psOf, lsOf, largeOf, fieldP])
      (fun _ _ _ h => ⟨rfl, h⟩) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) fun ⟨_, _⟩ h => (if_pos (by simp)).mpr h
  case Large6 =>
    obtain ⟨a, rfl, rfl, la, ga⟩ := IsVec.large6 ha ta
    obtain ⟨b, rfl, rfl, lb, gb⟩ := IsVec.large6 hb tb
    obtain ⟨c, rfl, rfl, lc, gc⟩ := IsVec.large6 hc tc
    refine spec_mono (row_on W shelfG wipesG h count hr .Large6 (by simp) a b c ga gb gc la lb lc (fun _ => by simp [lenOf, ksOf, fsOf, psOf, lsOf, largeOf, fieldG])
      (fun _ _ _ h => ⟨rfl, h⟩) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) fun ⟨_, _⟩ h => (if_pos (by simp)).mpr h
  all_goals
    unfold firm.account.sheet.Sheet.row
    refine spec_bind (len_spec _) fun n hn => ?_
    simp only [lift, bind_tc_ok, among, to_slice_val, rings_val]
    refine spec_bind (Pₘ := fun x => x.2 = false) (by split <;> simp_all) ?_
    rintro ⟨_, _⟩ rfl
    simp
theorem plains (B : Prove.Books) (H : Wholes) : (∀ t (j : Usize) keys, firm.account.sheet.Sheet.new t j keys ⦃ s =>
    IsSheet s ⟨t, j.val, ownerOf keys, .empty, []⟩ ⦄) ∧ ∀ s p (count : Usize), IsSheet s p → p.Room (2 * count.val + 8) → let m := degreeOf p.terms
    ∀ ring d, let title := le 1 3 ++ le 1 (ringByte ring) ++ le 1 (decide (IsWholeRing ring)).toNat ++ le 4 count.val
      (∀ v, AreRows m ring count.val d v → firm.account.sheet.Sheet.plain s ring count d ⦃ r s' => Added p title (plainRows ring v p.book) r s' ⦄) ∧
      (¬ Sized m ring count.val d → firm.account.sheet.Sheet.plain s ring count d ⦃ r s' => Added p title none r s' ⦄) := by
  refine ⟨new_spec W B, fun s p count h ⟨ht, r1, r2⟩ ring d => ⟨fun v hv => ?_, fun c => ?_⟩⟩ <;> refine plain_spec W h (by omega) ring count d fun u hu => ?_
  · exact add_spec W count H hu ht hv (show entries p.book + _ < _ by omega)
  · exact spec_mono (add_unsized W count (h.fixed.1 ▸ ht) (by omega) (h.fixed.1 ▸ c)) fun ⟨_, _⟩ ⟨e1, e2⟩ => ⟨e1, e2 ▸ hu⟩
omit W in
theorem plains_of (B : Prove.Books) (H : Wholes) : Plains := fun W => ⟨(plains W B H).1, fun s p count h hr =>
  ⟨(plains W B H).2 s p count h hr, fun held bits x => plain_in_spec W h count held bits hr x, row_spec W h count hr⟩⟩

end Refine.SeedEngineFirm.Proof.Sheet
