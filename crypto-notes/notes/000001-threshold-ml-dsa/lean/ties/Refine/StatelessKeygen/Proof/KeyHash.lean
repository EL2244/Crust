import Rust.NunatakStatelessKeygen.Funs.KeygenKey
import Refine.StatelessKeygen.Proof.Base
import Refine.Stateless.Proof.Wipes
import Refine.Nunatak.Proof.Fill
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Scalar
/-! # The hashes and MACs of the key circuit -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives xor)
open Refine.Nunatak (RustTag)

theorem cast_small {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using h)
/-- The numbers of a vector, four bytes each. -/
def numbers (l : List U32) : Bytes := l.flatMap (n4 ·.val)
theorem numbers_vals {l : List U32} (lo : Low l) : (vals l).flatMap (n4 ·.val) = numbers l := by
  simp only [vals, numbers, List.flatMap_map]
  exact List.flatMap_congr fun x hx => by rw [val_cast (lo x hx)]
theorem numbers_loop (o : Slice U32) (c : bytes.Code) (h : o.val.length ≤ 2 ^ 14) (hc : c.bytes.val.length ≤ 2 ^ 10) :
    keygen.key.next_view_loop ⟨0#usize, o.len⟩ o c ⦃ r => bytes r.bytes.val = bytes c.bytes.val ++ numbers o.val ∧
      r.bytes.val.length = c.bytes.val.length + 4 * o.val.length ⦄ := by
  have big := usize_big
  unfold keygen.key.next_view_loop
  refine index_loop _ (fun k x => bytes x.bytes.val = bytes c.bytes.val ++ numbers (o.val.take k) ∧
    x.bytes.val.length = c.bytes.val.length + 4 * k) _ _ _ _ (by simp) (by simp [numbers]) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi' : i.val < o.val.length := by simpa using hi
    simp only [keygen.key.next_view_loop.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    step as ⟨c', e1, e2⟩
    refine ⟨c', rfl, ?_, by omega⟩
    rw [e1, h1, List.take_succ_eq_append_getElem hi', ev]
    simp only [numbers, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [keygen.key.next_view_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simpa using h2⟩
theorem final_body_loop_eq : keygen.key.final_body_loop = keygen.key.next_view_loop := rfl
theorem values_digest_loop_eq : keygen.key.values_digest_loop = keygen.key.next_view_loop := rfl
theorem given_code_spec (kd full) (g p w : Usize) (hg : g.val < 4) (hp : p.val < 4) (hw : w.val < 4) :
    keygen.key.given_code kd full g p w ⦃ c => bytes c.bytes.val = Calls.givenCode (bytes kd.val) full g.val p.val w.val ∧
      c.bytes.val.length = 80 ⦄ := by
  have big := usize_big
  unfold keygen.key.given_code
  step as ⟨c, ec⟩
  step as ⟨s1, es1⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨n, en⟩
  step as ⟨c2, e2, l2⟩
  step as ⟨a, ea⟩
  step as ⟨c3, e3, l3⟩
  step as ⟨b, eb⟩
  step as ⟨c4, e4, l4⟩
  step as ⟨d, ed⟩
  step as ⟨c5, e5, l5⟩
  have hn : n.val = full.toNat := by rw [en]
  have ha : a.val = g.val := by rw [ea, cast_small _ (by omega)]
  have hb : b.val = p.val := by rw [eb, cast_small _ (by omega)]
  have hd : d.val = w.val := by rw [ed, cast_small _ (by omega)]
  exact ⟨by simp [Calls.givenCode, e5, e4, e3, e2, e1, ec, es1, hn, ha, hb, hd], by simp [l5, l4, l3, l2, l1, ec, es1]⟩

variable [Outside] {C : Calls} (law : Laws C)
include law
theorem first_view_spec (kd0) (index : U32) (h : index.val = 0) :
    keygen.key.first_view kd0 index ⦃ r => bytes r.val = C.firstView (bytes kd0.val) ⦄ := by
  have big := usize_big
  unfold keygen.key.first_view
  step as ⟨s, es⟩
  step as ⟨c, ec⟩
  step as ⟨s1, es1⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨c2, e2, l2⟩
  refine spec_mono (view_spec law _ _ (by simp [es]) (by simp [l2, l1, ec, es1])) fun r e => ?_
  rw [e "key-start" (by rw [es]; rfl)]
  simp [Calls.firstView, e2, e1, ec, es1, h]
theorem next_view_spec (v) (o : Slice U32) (lo : Low o.val) (h : o.val.length ≤ 2 ^ 14) :
    keygen.key.next_view v o ⦃ r => bytes r.val = C.nextView (bytes v.val) (vals o.val) ⦄ := by
  have big := usize_big
  unfold keygen.key.next_view
  step as ⟨c, ec⟩
  step as ⟨s1, es1⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨i, ei⟩
  step as ⟨c2, e2, l2⟩
  step with numbers_loop o c2 h (by simp [l2, l1, ec, es1]) as ⟨c3, e3, l3⟩
  step as ⟨s, es⟩
  refine spec_mono (view_spec law _ _ (by simp [es]) (by simp [l3, l2, l1, ec, es1]; omega)) fun r e => ?_
  rw [e "key-view" (by rw [es]; rfl)]
  have : i.val = o.val.length := by rw [ei, cast_small _ (by simp; omega)]; simp
  simp [Calls.nextView, code, e3, e2, e1, ec, es1, this, numbers_vals lo]
theorem final_digest_spec (kd0 last) :
    keygen.key.final_digest kd0 last ⦃ r => bytes r.val = C.G "kd" (bytes kd0.val ++ bytes last.val) ⦄ := by
  have big := usize_big
  unfold keygen.key.final_digest
  step as ⟨s, es⟩
  step as ⟨c, ec⟩
  step as ⟨s1, es1⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨s2, es2⟩
  step as ⟨c2, e2, l2⟩
  refine spec_mono (view_spec law _ _ (by simp [es]) (by simp [l2, l1, ec, es1, es2])) fun r e => ?_
  rw [e "kd" (by rw [es]; rfl)]
  simp [e2, e1, ec, es1, es2]
/-- The body has 128 bytes, and is the specification's if the values lie below q. -/
theorem final_body_spec (kd rho) (t : Slice U32) (h : t.val.length ≤ 2 ^ 14) :
    keygen.key.final_body kd rho t ⦃ r => r.val.length = 128 ∧
      (Low t.val → bytes r.val = C.finalBody (bytes kd.val) (bytes rho.val) (vals t.val)) ⦄ := by
  have big := usize_big
  unfold keygen.key.final_body
  rw [final_body_loop_eq]
  step as ⟨c, ec⟩
  step as ⟨s1, es1⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨i, ei⟩
  step as ⟨c2, e2, l2⟩
  step with numbers_loop t c2 h (by simp [l2, l1, ec, es1]) as ⟨c3, e3, l3⟩
  step as ⟨d, ed⟩
  step as ⟨s2, es2⟩
  step as ⟨d1, f1, m1⟩
  step as ⟨s, es⟩
  step with view_spec law s c3.bytes.deref (by simp [es]) (by simp [l3, l2, l1, ec, es1]; omega) as ⟨a, e⟩
  step as ⟨s4, es4⟩
  step as ⟨d2, f2, m2⟩
  refine ⟨by simp [m2, m1, ed, es2, es4], fun lo => ?_⟩
  have : i.val = t.val.length := by rw [ei, cast_small _ (by simp; omega)]; simp
  rw [f2, f1, es4, Array.val_to_slice, e "public-key" (by rw [es]; rfl)]
  simp [Calls.finalBody, code, e3, e2, e1, ec, ed, es1, es2, this, numbers_vals lo]
theorem values_digest_spec (v : Slice U32) (lo : Low v.val) (h : v.val.length ≤ 2 ^ 14) :
    keygen.key.values_digest v ⦃ r => bytes r.val = C.G "values" (code (vals v.val)) ⦄ := by
  have big := usize_big
  unfold keygen.key.values_digest
  rw [values_digest_loop_eq]
  step as ⟨c, ec⟩
  step as ⟨i, ei⟩
  step as ⟨c2, e2, l2⟩
  step with numbers_loop v c2 h (by simp [l2, ec]) as ⟨c3, e3, l3⟩
  step as ⟨s, es⟩
  refine spec_mono (view_spec law _ _ (by simp [es]) (by simp [l3, l2, ec]; omega)) fun r e => ?_
  rw [e "values" (by rw [es]; rfl)]
  have : i.val = v.val.length := by rw [ei, cast_small _ (by simp; omega)]; simp
  simp [code, e3, e2, ec, this, numbers_vals lo]
theorem open_tag_spec (pair kd0 step v) (i j : Usize) (x : Slice U32) (hi : i.val < 4) (hj : j.val < 4) (lo : Low x.val)
    (h : x.val.length ≤ 2 ^ 14) : keygen.key.open_tag pair kd0 step v i j x ⦃ r =>
      bytes r.val = C.openMac (bytes pair.val) (bytes kd0.val) step.val (bytes v.val) i.val j.val (vals x.val) ⦄ := by
  have big := usize_big
  unfold keygen.key.open_tag
  step as ⟨c, ec⟩
  step as ⟨s1, es1⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨n, en⟩
  step as ⟨c2, e2, l2⟩
  step as ⟨s2, es2⟩
  step as ⟨c3, e3, l3⟩
  step as ⟨a, ea⟩
  step as ⟨c4, e4, l4⟩
  step as ⟨b, eb⟩
  step as ⟨c5, e5, l5⟩
  step as ⟨s, es⟩
  step with values_digest_spec law x lo h as ⟨d, ed⟩
  step as ⟨s3, es3⟩
  step as ⟨c6, e6, l6⟩
  refine spec_mono (mac_spec law _ _ _ (by simp [es]) (by simp [l6, l5, l4, l3, l2, l1, ec, es1, es2, es3])) fun r e => ?_
  rw [e "open" (by rw [es]; rfl)]
  have hn : n.val = step.val := by rw [en, cast_small _ (by scalar_tac)]
  have ha : a.val = i.val := by rw [ea, cast_small _ (by omega)]
  have hb : b.val = j.val := by rw [eb, cast_small _ (by omega)]
  simp [Calls.openMac, e6, e5, e4, e3, e2, e1, ec, es1, es2, es3, ed, hn, ha, hb]
theorem signing_key_spec (k kd) (p : Slice U8) (hp : p.val.length < 2 ^ 60) :
    keygen.key.signing_key k kd p ⦃ r => ∀ s, bytes p.val = ascii s → bytes r.val = C.key (bytes k.val) s (bytes kd.val) ⦄ := by
  unfold keygen.key.signing_key
  step as ⟨s1, es1⟩
  refine spec_mono (derive_spec law _ _ _ hp (by simp [es1])) fun r e s hs => ?_
  rw [e s hs, es1]; simp
theorem tags_digest_spec (kd) (p w : Usize) (b : Slice U8) (hp : p.val < 4) (hw : w.val < 4) (h : b.val.length ≤ 2 ^ 20) :
    keygen.key.tags_digest kd p w b ⦃ r => bytes r.val = C.setHash (bytes kd.val) p.val w.val (bytes b.val) ⦄ := by
  have big := usize_big
  unfold keygen.key.tags_digest
  simp only [Stateless.vec_wipe, Stateless.bind_ok_id]
  step as ⟨n, en⟩
  step as ⟨c, ec⟩
  step as ⟨s1, es1⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨a, ea⟩
  step as ⟨c2, e2, l2⟩
  step as ⟨d, ed⟩
  step as ⟨c3, e3, l3⟩
  step as ⟨c4, e4, l4⟩
  step as ⟨s, es⟩
  refine spec_mono (view_spec law _ _ (by simp [es]) (by simp [l4, l3, l2, l1, ec, es1]; omega)) fun r e => ?_
  rw [e "key-tags" (by rw [es]; rfl)]
  have ha : a.val = p.val := by rw [ea, cast_small _ (by omega)]
  have hb : d.val = w.val := by rw [ed, cast_small _ (by omega)]
  simp [Calls.setHash, e4, e3, e2, e1, ec, es1, ha, hb]
theorem open_tags_spec (pair) (me : Usize) (kd0 step v) (x : Slice U32) (hm : me.val < 4) (lo : Low x.val)
    (h : x.val.length ≤ 2 ^ 14) : keygen.key.open_tags pair me kd0 step v x ⦃ t =>
      strings t.val = tagsFor (toKeys pair) me.val fun key i =>
        C.openMac key (bytes kd0.val) step.val (bytes v.val) me.val i (vals x.val) ⦄ := by
  unfold keygen.key.open_tags keygen.key.open_tags_loop
  rw [parties_eq]
  refine index_loop _ (fun k t => ∀ i < 4, bytes (t.val[i]!).val = if i < k then
    (tagsFor (toKeys pair) me.val fun key i => C.openMac key (bytes kd0.val) step.val (bytes v.val) me.val i (vals x.val))[i]!
    else zeros 32) _ _ _ _ (by simp) (fun i hi => by interval_cases i <;> rfl) ?_ ?_
  · rintro j it it' t hj e hI
    have hj' : j.val < 4 := by simpa using hj
    have tj : (tagsFor (toKeys pair) me.val fun key i =>
        C.openMac key (bytes kd0.val) step.val (bytes v.val) me.val i (vals x.val))[j.val]! = if j.val = me.val then zeros 32 else
        ((pair.val[j.val]!).map (bytes ·.val)).elim (zeros 32) fun key =>
          C.openMac key (bytes kd0.val) step.val (bytes v.val) me.val j.val (vals x.val) := by
      simp [tagsFor, four, toKeys, hj']
    have keep (z : (tagsFor (toKeys pair) me.val fun key i =>
        C.openMac key (bytes kd0.val) step.val (bytes v.val) me.val i (vals x.val))[j.val]! = zeros 32) : ∀ i < 4,
        bytes (t.val[i]!).val = if i < j.val + 1 then (tagsFor (toKeys pair) me.val fun key i =>
          C.openMac key (bytes kd0.val) step.val (bytes v.val) me.val i (vals x.val))[i]! else zeros 32 := fun i hi => by
      rw [hI i hi]
      by_cases c : i = j.val
      · subst c; simp [z]
      · simp only [show i < j.val + 1 ↔ i < j.val by omega]
    simp only [keygen.key.open_tags_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    have eo' : pair.val[j.val]! = o := by rw [eo, getElem!_pos]
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, keep (by rw [tj, eo']; simp)⟩
    | some k =>
      simp only
      split_ifs with c
      · have ne : j.val ≠ me.val := by scalar_tac
        step with open_tag_spec law k kd0 step v me j x hm hj' lo h as ⟨a, ea⟩
        step as ⟨t', et⟩
        refine ⟨_, rfl, fun i hi => ?_⟩
        rw [et, Array.set_val_eq, Nunatak.set_at _ _ _ _ (by simpa using hj')]
        split_ifs with c1 c2 c2
        · subst c1; rw [tj, eo', if_neg ne, ea]; rfl
        · omega
        · rw [hI i hi, if_pos (by omega)]
        · rw [hI i hi, if_neg (by omega)]
      · exact (spec_ok _).2 ⟨_, rfl, keep (by rw [tj, if_pos (by scalar_tac)])⟩
  · rintro it it' t e hI
    simp only [keygen.key.open_tags_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [strings, tagsFor]) fun i h1 h2 => ?_⟩
    have hi : i < 4 := by simpa [strings] using h1
    have := hI i hi
    rw [if_pos (by simpa using hi), getElem!_pos t.val i (by simpa using hi), getElem!_pos _ i h2] at this
    simpa [strings] using this
theorem given_pad_spec (pair kd full) (g p w poly n : Usize) (hg : g.val < 4) (hp : p.val < 4) (hw : w.val < 4)
    (hq : poly.val < 2 ^ 32) : keygen.key.given_pad pair kd full g p w poly n ⦃ r => r.val.length = n.val ∧ bytes r.val =
      Mldsa.read (C.F (bytes pair.val) "key-tags" (Calls.givenCode (bytes kd.val) full g.val p.val w.val ++ n4 poly.val)) 0 n.val ⦄ := by
  have big := usize_big
  unfold keygen.key.given_pad
  step as ⟨out, eo⟩
  step as ⟨s, es⟩
  step with given_code_spec kd full g p w hg hp hw as ⟨c, ec, lc⟩
  step as ⟨i, ei⟩
  step as ⟨c1, e1, l1⟩
  step with prf_spec law pair s c1.bytes.deref (by simp [es]) (by simp [l1, lc]) as ⟨z, ez⟩
  have ez := ez "key-tags" (by rw [es]; rfl)
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with Mldsa.squeeze_spec _ _ ez as ⟨t, y, ly, ey, _⟩
  have hi : i.val = poly.val := by rw [ei, cast_small _ hq]
  have lo : out.slice.val.length = n.val := by show out.val.length = n.val; simp [eo]
  have ed : bytes c1.bytes.deref.val = Calls.givenCode (bytes kd.val) full g.val p.val w.val ++ n4 poly.val := by
    rw [← ec, ← hi, ← e1]; simp
  rw [lo] at ly ey; rw [ed] at ey
  exact ⟨ly, ey⟩
theorem given_mac_spec (pair) (c : bytes.Code) (m : Slice U8) (hc : c.bytes.val.length = 80) (hm : m.val.length ≤ 2 ^ 20) :
    keygen.key.given_mac pair c m ⦃ r => bytes r.val = C.M (bytes pair.val) "key-tags" (bytes c.bytes.val ++ str8 (bytes m.val)) ⦄ := by
  have big := usize_big
  unfold keygen.key.given_mac
  step as ⟨s, es⟩
  step as ⟨c1, e1, l1⟩
  refine spec_mono (mac_spec law _ _ _ (by simp [es]) (by simp [l1, hc]; omega)) fun r e => ?_
  rw [e "key-tags" (by rw [es]; rfl)]
  simp [e1]

end Refine.StatelessKeygen
