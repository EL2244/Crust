import Refine.Freshet.Proof.Notarization
import Refine.RangeKeys.Proof.SignerRespond
/-! # The reads of a holding, the marks and the mixing of parts -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (branch_ok branch_err residual_err vrange vext aext vidx sidx vget sget vempty zref znew zmut bytes_cut
  push_loop party_loop upto_succ list_ext! range_map_get)
open Refine.Mldsa (rq)

theorem head_eq : holding.HEAD = ok 97#usize := by
  refine Refine.RangeKeys.eq_ok ?_
  unfold holding.HEAD
  step*
/-- The places of the records. -/
theorem TableGood.records {T : table.Table} (hT : TableGood T) {p : ℕ} (hp : p < T.terms.views.val) :
    (tableOf T).recordAt 0 + (tableOf T).s.recordLen * (p + 1) ≤ (tableOf T).recordAt (tableOf T).terms.views ∧
    (tableOf T).recordAt (tableOf T).terms.views < 2 ^ 29 := by
  obtain ⟨-, -, -, a, -, b, -⟩ := hT.sizes
  have z := hT.setting.ok.sizes
  have h1 : (tableOf T).s.shareLen ≤ 2208 := by unfold Setting.shareLen; omega
  have h2 : (tableOf T).s.recordLen ≤ 2 ^ 14 := by unfold Setting.recordLen; omega
  have h3 := Nat.mul_le_mul h1 b
  have h4 := Nat.mul_le_mul h2 a
  have h5 := Nat.mul_le_mul_left (tableOf T).s.recordLen (Nat.succ_le_of_lt hp)
  unfold Table.recordAt
  exact ⟨by rw [mul_zero]; exact Nat.add_le_add_left h5 _, by show _ + _ * T.terms.views.val < _; omega⟩

/-- The polynomial at place a of the bytes. -/
def polyAt (b : Bytes) (a : ℕ) : Fips204.Rq := Vector.ofFn fun k => (field 23 (b.drop a) k : Fq)
@[step] theorem poly_at_spec (b : Slice U8) (a : Usize) (h : a.val + 736 ≤ b.val.length) :
    holding.poly_at b a ⦃ p => Refine.Mldsa.Red p ∧ rq p = polyAt (bytes b.val) a.val ⦄ := by
  unfold holding.poly_at holding.poly_at_loop
  step with Refine.Nilas.unpack_at b a.val 0 a 23#u32 (by simp) (by simp) (by simp) (by simpa using h) as ⟨w, w1, w2⟩
  apply spec_bind (fill_loop _ (fun j (v : U32) => v.val = (w.val[j]!).val % q) _ _ _ (by simp) (by simp) ?_ ?_)
  · rintro p ⟨hp, -⟩
    step
    refine ⟨fun j hj => hp j (by simp) hj ▸ Nat.mod_lt _ (by decide), Vector.ext fun j hj => ?_⟩
    simp only [rq, polyAt, Vector.getElem_ofFn]
    rw [hp j (by simp) hj, w2 j hj, ZMod.natCast_mod]
    simp
  · intro j it it' p _ hj e _ _
    have hj' : j.val < 256 := hj
    unfold holding.poly_at_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    have hi' : i = w.val[j.val]! := by rw [hi, getElem!_pos w.val j.val (by simpa using hj')]
    have hb : i.val < 2 ^ 23 := hi' ▸ Refine.Flurry.within_one.1 w1 _ hj'
    step with Refine.Mldsa.reduce_once_spec i (by unfold q; omega) as ⟨v, hv⟩
    step as ⟨r, hr⟩
    exact ⟨v, hi' ▸ hv, by rw [hr]⟩
  · intro it it' p e
    unfold holding.poly_at_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem arrays_get {n : Usize} (l : List (Std.Array U8 n)) {p : ℕ} (h : p < l.length) : (arrays l)[p]! = bytes (l[p]!).val := by
  simp [arrays, h]
theorem blank_bytes : bytes holding.BLANK.val = zeros 64 := by unfold holding.BLANK; exact Refine.RangeKeys.bytes_zeros' _
theorem mark_spec (m : Slice A64) (p : Usize) (v : A64) (hp : p.val < m.val.length) :
    (∃ k, holding.mark m p v = ok (.Err k, m) ∧ mark (arrays m.val) p.val (bytes v.val) = .error k) ∨
    ∃ m', holding.mark m p v = ok (.Ok (), m') ∧ mark (arrays m.val) p.val (bytes v.val) = .ok (arrays m'.val) ∧
      m'.val.length = m.val.length := by
  obtain ⟨m', e, hm⟩ := spec_imp_exists (Slice.update_spec m p v hp)
  have hm' : m'.val = m.val.set p.val v := by simp [hm]
  unfold holding.mark mark
  simp only [sget m rfl hp, arrays_ne, bind_tc_ok, blank_bytes, e, arrays_get _ hp, decide_eq_true_eq]
  by_cases c : bytes (m.val[p.val]!).val ≠ zeros 64 ∧ bytes (m.val[p.val]!).val ≠ bytes v.val
  · exact .inl ⟨.Voted, by rw [if_pos c.1, if_pos c.2], if_pos c⟩
  · refine .inr ⟨m', ?_, by rw [if_neg c, hm', arrays, arrays, List.map_set], by simp [hm']⟩
    split_ifs with c1 c2
    exacts [(c ⟨c1, c2⟩).elim, rfl, rfl]

variable [Lock]
@[step] theorem mix_spec (l : Slice Elem) (al : Std.Array Elem 2#usize) (n : ℕ) (dig : Bytes) (hl : AllReduced l.val (n * 3))
    (ha : ∀ k < 2, Reduced al.val[k]! ∧ elem U al.val[k]! = multiplier O dig k) :
    holding.mix l al ⦃ r => AllReduced r.val n ∧ elems r.val = mix O (elems l.val) n dig ⦄ := by
  have hm := l.property
  obtain ⟨h1, h2⟩ := hl
  have red (k : ℕ) (hk : k < n * 3) : Reduced l.val[k]! := h2 _ (Refine.QuorumLock.get_mem (by omega))
  unfold holding.mix holding.mix_loop
  step as ⟨len, hn⟩
  have hn : len.val = n := by scalar_tac
  refine spec_mono (push_loop _ (fun k (a : Elem) => Reduced a ∧ elem U a = (mix O (elems l.val) n dig)[k]!) _ _ rfl ?_ ?_) ?_
  · intro k it it' v hk e hv
    unfold holding.mix_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with sidx l i1 (by omega) as ⟨a, e0⟩
    step as ⟨a1, e1⟩
    step as ⟨i2, hi2⟩
    step with sidx l i2 (by omega) as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step with sidx l k (by omega) as ⟨a4, e4⟩
    subst e0 e2 e4
    have e1' : a1 = al.val[1]! := by rw [e1, getElem!_pos al.val 1 (by simp)]
    have e3' : a3 = al.val[0]! := by rw [e3, getElem!_pos al.val 0 (by simp)]
    step with Refine.QuorumLock.mul_add_spec Lock.root _ a3 _ (red i2.val (by omega)) (e3' ▸ (ha 0 (by omega)).1) (red k.val (by omega))
      as ⟨a5, r5, h5⟩
    step with Refine.QuorumLock.mul_add_spec Lock.root _ a1 a5 (red i1.val (by omega)) (e1' ▸ (ha 1 (by omega)).1) r5 as ⟨a6, r6, h6⟩
    step as ⟨v', hv'⟩
    refine ⟨a6, v', r6, ?_, hv', rfl⟩
    rw [mix, range_map_get _ (by omega), h6, h5, e1', e3', (ha 0 (by omega)).2, (ha 1 (by omega)).2, elems_get _ (by omega),
      elems_get _ (by omega), elems_get _ (by omega), hi1, hi, hi2, hn]
    ring
  · intro it it' v e
    unfold holding.mix_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨r1, r2⟩
    rw [hn] at r1 r2
    refine ⟨⟨r1, fun a ha => ?_⟩, list_ext! (by simp [mix, r1]) fun k hk => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      exact getElem!_pos r.val k hk ▸ (r2 k (by omega)).1
    · rw [elems_length] at hk
      rw [elems_get _ hk, (r2 k (by omega)).2]

theorem elements_spec (h : holding.Holding) (a n : Usize) (hl : a.val + 26 * n.val ≤ h.bytes.val.val.length) :
    h.elements a n ⦃ r => Gives id (fun z => elems z.val.val) (fun z => AllReduced z.val.val n.val) r
      (readElems (holdingOf h).bytes a.val n.val) ⦄ := by
  unfold holding.Holding.elements
  simp only [zref, bind_tc_ok]
  apply spec_bind (read_elems _ a n (by rw [deref_val]; exact hl))
  rw [deref_val]
  rintro (_ | l) hr
  · exact (spec_ok _).2 hr
  · simp only [znew, bind_tc_ok]
    exact (spec_ok _).2 hr
theorem parts_spec {T : table.Table} (hT : TableGood T) {h : holding.Holding} (hh : HoldingGood (tableOf T) h) (p a c : Usize)
    (hp : p.val < T.terms.views.val) (hc : a.val + c.val ≤ 4) : h.parts T.setting p a c ⦃ r =>
      Gives id (fun y => (elems y.1.val.val, elems y.2.val.val)) (fun y => AllReduced y.1.val.val (((tableOf T).s.f + 1) * c.val) ∧
        AllReduced y.2.val.val ((tableOf T).s.t * c.val)) r ((holdingOf h).parts (tableOf T) p.val a.val c.val) ⦄ := by
  have big := usize_big
  obtain ⟨z1, z2⟩ := hT.records hp
  have z := hT.setting.ok.sizes
  have hf := hT.setting.f
  have ht := hT.setting.t
  have hl := hh.length
  have hr := hh.records
  have hL := locks_len
  have hB := elem_len
  have y0 : (tableOf T).recordAt p.val = (tableOf T).recordAt 0 + (tableOf T).s.recordLen * p.val := by simp [Table.recordAt]
  generalize hS : tableOf T = S at *
  have y1 : S.s.rowLen * a.val + 26 * ((S.s.f + 1) * c.val) ≤ S.s.rowLen * 4 := by
    rw [← mul_assoc, ← Setting.rowLen, ← mul_add]; exact Nat.mul_le_mul_left _ hc
  have y2 : 26 * S.s.t * a.val + 26 * (S.s.t * c.val) ≤ 26 * S.s.t * 4 := by
    rw [← mul_assoc, ← mul_add]; exact Nat.mul_le_mul_left _ hc
  have y3 : S.s.rowLen * 4 + 26 * S.s.t * 4 ≤ S.s.recordLen := by unfold Setting.rowLen Setting.recordLen; omega
  rw [mul_add, mul_one] at z1
  obtain ⟨w, ew, hw⟩ := spec_imp_exists (row_len_spec (hS ▸ hT.setting))
  unfold holding.Holding.parts Holding.parts
  simp only [ew, bind_tc_ok]
  step with record_len_spec (hS ▸ hT.setting) as ⟨i, hi⟩
  step with Refine.RangeKeys.umul i p (by rw [hi]; omega) as ⟨i1, h1⟩
  rw [hi] at h1
  step with Refine.RangeKeys.uadd h.records i1 (by omega) as ⟨b, hb⟩
  step with Refine.RangeKeys.umul w a (by rw [hw]; omega) as ⟨i3, h3⟩
  rw [hw] at h3
  step with Refine.RangeKeys.uadd b i3 (by omega) as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  rw [hf] at h5
  step with Refine.RangeKeys.umul i5 c (by rw [h5]; omega) as ⟨i6, h6⟩
  rw [h5] at h6
  apply spec_bind (elements_spec h i4 i6 (by omega))
  rw [show i4.val = S.recordAt p.val + S.s.rowLen * a.val by omega, h6]
  rintro (u | k) hu <;> simp only [Gives, id] at hu
  swap
  · simp only [hu, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  simp only [hu.1, branch_ok, bind_tc_ok]
  step with Refine.RangeKeys.umul w setting.LOCKS (by rw [hw, hL]; omega) as ⟨i8, h8⟩
  rw [hw, hL] at h8
  step with Refine.RangeKeys.uadd b i8 (by omega) as ⟨i9, h9⟩
  step with Refine.RangeKeys.umul quorum_lock.field.BYTES T.setting.t (by rw [hB]; omega) as ⟨i10, h10⟩
  rw [hB, ht] at h10
  step with Refine.RangeKeys.umul i10 a (by rw [h10]; omega) as ⟨i11, h11⟩
  rw [h10] at h11
  step with Refine.RangeKeys.uadd i9 i11 (by omega) as ⟨i12, h12⟩
  step with Refine.RangeKeys.umul T.setting.t c (by rw [ht]; omega) as ⟨i13, h13⟩
  rw [ht] at h13
  apply spec_bind (elements_spec h i12 i13 (by omega))
  rw [show i12.val = S.recordAt p.val + S.s.rowLen * 4 + 26 * S.s.t * a.val by omega, h13]
  rintro (v | k) hv <;> simp only [Gives, id] at hv
  · simp only [hv.1, branch_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, hu.2, hv.2⟩
  · simp only [hv, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl

end Refine.Freshet
