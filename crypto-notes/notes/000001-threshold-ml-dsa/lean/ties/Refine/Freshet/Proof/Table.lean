import Refine.Freshet.Proof.Table.Tests
import Refine.Nilas.Proof.Challenge
/-! # table.rs: entries and tables -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (bytes_get bytes_cut cut_length cut_get sidx vidx srange vrange sfrom sto vext aext dext vpush slice_eq_cut
  nats_get sget vget alen)
open Refine.Nilas (branch_ok branch_err residual_eq)

@[step] theorem entry_put_spec (hw : Wide) (e : table.Entry) (out : alloc.vec.Vec U8) (h : Short out.val) (he : Within 16 6 e.w1.val) :
    e.put out ⦃ r => bytes r.val = bytes out.val ++ (entryOf e).bytes ∧ r.val.length = out.val.length + 774 ⦄ := by
  have w := max_eq hw
  unfold Short at h
  unfold table.Entry.put
  simp only [lift, bind_tc_ok, Refine.Nilas.K_val]
  step with put_array as ⟨o1, ho1, lo1⟩
  step with put_array as ⟨o2, ho2, lo2⟩
  refine spec_mono (Refine.Nilas.put_polys_spec o2 e.w1.to_slice 6#usize 4#u32 (by simp) (by simp) (by simp)
    (by rw [to_slice_val]; exact he) (by scalar_tac)) fun r hr => ?_
  have e1 : bytes r.val = bytes out.val ++ (entryOf e).bytes := by
    rw [hr, ho2, ho1, u32_to_be, u16_to_be, to_slice_val]
    rw [show Refine.Nilas.packed (4#u32).val (6#usize).val e.w1.val = _ from Refine.Nilas.packed_w1 he]
    simp [Entry.bytes, entryOf]
  refine ⟨e1, ?_⟩
  have := congrArg List.length e1
  rw [bytes_length, List.length_append, bytes_length, Entry.bytes, w1Encode_form, bitPack] at this
  simpa only [List.length_append, be_length, List.length_ofFn] using this
@[step] theorem put_none_spec (hw : Wide) (out : alloc.vec.Vec U8) (h : Short out.val) : table.Entry.put_none out ⦃ r =>
    bytes r.val = bytes out.val ++ be 4 noNonce ++ zeros 770 ∧ r.val.length = out.val.length + 774 ⦄ := by
  have w := max_eq hw
  unfold Short at h
  unfold table.Entry.put_none
  simp only [lift, bind_tc_ok]
  step with put_array as ⟨o1, ho1, lo1⟩
  step with put_array as ⟨o2, ho2, lo2⟩
  exact ⟨by rw [ho2, ho1, u32_to_be, none_val, Refine.RangeKeys.bytes_zeros']; rfl, by omega⟩

/-! ## Reads of a table -/

theorem TableGood.length {T : table.Table} (h : TableGood T) : T.bytes.val.length = T.entries.val + 774 * T.terms.views.val := by
  simpa [tableOf, termsOf] using h.ok.2.2.2.1
@[step] theorem nonce_spec {T : table.Table} (h : TableGood T) (p : Usize) (hp : p.val < T.terms.views.val) :
    T.nonce p ⦃ r => r.val = ((tableOf T).entry p.val).nonce ⦄ := by
  have hl := h.length
  have hb : T.bytes.val.length ≤ Usize.max := T.bytes.property
  unfold table.Table.nonce
  simp only [entry_len, bind_tc_ok]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with number_spec T.bytes.deref i2 4#usize (by rw [deref_val]; scalar_tac) as ⟨i3, hi3⟩
  have := numberAt_lt (bytes T.bytes.deref.val) i2.val 4
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega), hi3, hi2, hi1, deref_val]
  rfl
theorem table_place {T : table.Table} (h : TableGood T) (v : U64) :
    T.place v ⦃ r => Gives id (·.val) (fun p => p.val < T.terms.views.val) r ((tableOf T).place v.val) ⦄ := by
  unfold table.Table.place Table.place
  step with terms_place as ⟨r, hr⟩
  rcases r with p | k
  swap
  · rw [show (tableOf T).terms.place v.val = _ from hr]
    simp only [branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 rfl
  rw [show (tableOf T).terms.place v.val = _ from hr.1, ok_bind]
  simp only [branch_ok, bind_tc_ok]
  step with nonce_spec h p hr.2 as ⟨i, hi⟩
  rw [← hi, ← none_val]
  split
  · exact (spec_ok _).2 (if_pos (by scalar_tac))
  · exact (spec_ok _).2 ⟨if_neg (by scalar_tac), hr.2⟩
@[step] theorem table_place_spec (_hw : Wide) {T : table.Table} (h : TableGood T) (v : U64) :
    T.place v ⦃ r => Gives id (·.val) (fun p => p.val < T.terms.views.val) r ((tableOf T).place v.val) ⦄ := table_place h v
@[step] theorem entry_spec {T : table.Table} (h : TableGood T) (p : Usize) (hp : p.val < T.terms.views.val) :
    T.entry p ⦃ e => entryOf e = (tableOf T).entry p.val ∧ Within 16 6 e.w1.val ⦄ := by
  have hl := h.length
  have hb : T.bytes.val.length ≤ Usize.max := T.bytes.property
  unfold table.Table.entry
  simp only [entry_len, bind_tc_ok]
  step as ⟨i1, hi1⟩
  step as ⟨a, ha⟩
  step as ⟨i2, hi2⟩
  step with number_spec T.bytes.deref i2 2#usize (by rw [deref_val]; scalar_tac) as ⟨i3, hi3⟩
  step as ⟨sh, hsh⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step with Refine.Nilas.get_vector_spec T.bytes.deref i5 4#u32 (by simp) (by simp) (by rw [deref_val]; scalar_tac) as ⟨w, w1, w2⟩
  have := numberAt_lt (bytes T.bytes.deref.val) i2.val 2
  have e : sh.val = i3.val := by rw [hsh, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)]
  refine ⟨?_, w1⟩
  simp only [entryOf, hi4, e, hi3, hi2, ha, hi1, deref_val, Table.entry, entryAt, tableOf, Entry.mk.injEq, true_and]
  funext i
  rw [w2 i i.isLt, hi5, ha, hi1, deref_val]

/-! ## Tables -/

@[step] theorem table_decode_spec [X : Ext] (U : Under X O x s) (b : Slice U8) (h : Short b.val) : table.Table.decode x b ⦃ r =>
    Gives id tableOf (fun T => TableGood T ∧ T.setting = x) r (readTable O s (bytes b.val)) ⦄ := by
  have w := max_eq U.wide
  have hs := U.setting
  have ht := hs.t
  have t128 : s.t ≤ 128 := by have := hs.ok.2; unfold Setting.t; omega
  have h' : b.val.length < 2 ^ 61 := h
  unfold table.Table.decode readTable
  step with terms_decode_spec U.wide hs b 64#usize h as ⟨r, hr⟩
  rcases r with ⟨τ, a⟩ | k
  swap
  · rw [show readTerms s (bytes b.val) 64 = _ from hr]
    simp only [branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 rfl
  obtain ⟨h1, h2, h3, h4⟩ := hr
  rw [show readTerms s (bytes b.val) 64 = _ from h1, ok_bind]
  obtain ⟨v1, v2, -, v3, -⟩ := h2.sizes hs.ok
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, entry_len, bytes_length] at h2 h3 h4 ⊢
  have ev : (termsOf τ).views = τ.views.val := rfl
  rw [ev] at v3 ⊢
  step as ⟨en, hen⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  split
  · exact (spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  have l1 : b.val.length = a.val + s.t + 774 * τ.views.val := by scalar_tac
  step with part b a en s.t as ⟨u, hu, lu⟩
  have eu : numbers (cut (bytes b.val) a.val s.t) = nats u.val := by rw [hu, ← bytes_cut, numbers, Refine.Nilas.map_val_bytes]
  rw [eu]
  step with read_base_spec hs as ⟨r1, hr1⟩
  by_cases c : s.Rising (nats u.val)
  swap
  · rw [if_neg c] at hr1
    rcases r1 with base | k
    · cases hr1.1
    cases hr1
    simp only [branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 (if_pos (.inr c))
  rw [if_pos c] at hr1
  rcases r1 with base | k
  swap
  · cases hr1
  have eb : nats u.val = nats base.val := Except.ok.inj hr1.1
  rw [if_neg (by simp [l1, c])]
  simp only [branch_ok, bind_tc_ok]
  step as ⟨e, he, el⟩
  step with entries_fit_spec τ e v2 (by scalar_tac) as ⟨f, hf⟩
  rw [he, bytes_drop, fit_drop, hen, ht] at hf
  split
  swap
  · exact (spec_ok _).2 (if_pos (mt hf.2 ‹_›))
  have fit := hf.1 ‹_›
  rw [if_neg (not_not.2 fit)]
  step as ⟨r2, hr2⟩
  by_cases d : (termsOf τ).Expand
  swap
  · rw [if_neg d] at hr2
    simp only [hr2, branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 (if_pos d)
  rw [if_pos d] at hr2
  obtain ⟨keys, rfl, hk⟩ := hr2
  rw [if_neg (not_not.2 d)]
  simp only [branch_ok, bind_tc_ok]
  step with extension_spec hs base.deref (by rw [deref_val, ← eb]; exact c) as ⟨ex, x1, x2⟩
  step with label_table_spec U.runs U.wide x.n b h as ⟨tab, htab⟩
  step as ⟨x', hx'⟩
  step as ⟨v, hv⟩
  subst hx'
  have eT : tableOf ⟨x', tab, τ, base, keys, ex, v, en⟩ =
      ⟨s, bytesG O "freshet/table" (le 1 s.n ++ bytes b.val) 64, termsOf τ, nats u.val, bytes b.val, a.val + s.t⟩ := by
    simp only [tableOf, htab, hs.n, eb, hv, hen, ht]
  refine ⟨by rw [eT]; rfl, ⟨?_, ?_, hk, x1, ?_⟩, rfl⟩
  · rw [eT]; exact ⟨h2, c, by simp [lu], by simpa [ev] using l1, fit⟩
  · rw [eT]; exact hs
  · rw [eT, x2, deref_val, ← eb, hs.n]
@[step] theorem table_encode_spec (hw : Wide) (plan : A64) (τ : table.Terms) (base entries : Slice U8) (h : Short τ.note.val)
    (h' : Short τ.keys.val) (hb : base.val.length + entries.val.length < 2 ^ 60) : table.Table.encode plan τ base entries ⦃ r =>
      bytes r.val = bytes plan.val ++ (termsOf τ).bytes ++ bytes base.val ++ bytes entries.val ⦄ := by
  have w := max_eq hw
  unfold table.Table.encode
  simp only [lift, bind_tc_ok]
  step as ⟨o, ho⟩
  have lo : o.val.length = 64 := by rw [ho]; exact alen plan
  step with terms_encode_spec hw τ h h' as ⟨v, hv, lv⟩
  unfold Short at h h'
  step with dext as ⟨o1, ho1, lo1⟩
  step with vext as ⟨o2, ho2, lo2⟩
  step with vext as ⟨o3, ho3, lo3⟩
  rw [ho3, ho2, ho1, hv, ho, to_slice_val]

theorem readers (s : Setting) : Readers s := fun hw _ h =>
  ⟨count_spec hw h, fun b a hb => spec_mono (terms_decode_spec hw h b a hb) fun r hr => by cases r; exacts [⟨hr.1, hr.2.1⟩, hr],
    fun τ h1 h2 => ⟨spec_mono (terms_encode_spec hw τ h1 h2) fun _ hr => hr.1,
      fun v => spec_mono (terms_place τ v) fun r hr => by cases r; exacts [⟨hr.1, trivial⟩, hr], view_of_spec hw τ h1, expand_spec τ⟩,
    fun out e h1 h2 => ⟨spec_mono (entry_put_spec hw e out h1 h2) fun _ hr => hr.1, spec_mono (put_none_spec hw out h1) fun _ hr => hr.1⟩,
    number_spec, extension_spec h⟩
theorem tables (O : Oracles) (s : Setting) : Tables O s :=
  ⟨fun _ b U h => spec_mono (table_decode_spec U b h) fun r hr => by cases r; exacts [⟨hr.1, hr.2.1⟩, hr],
    fun plan τ base entries hw => table_encode_spec hw plan τ base entries,
    fun T h => ⟨(spec_ok _).2 (by rw [deref_val]; rfl), nonce_spec h,
      fun v => spec_mono (table_place h v) fun r hr => by cases r; exacts [⟨hr.1, trivial⟩, hr]⟩⟩

end Refine.Freshet
