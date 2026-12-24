import Refine.MoulinMajorityFull.Proof.KeyOpenZero
open Common MoulinMajority
open moulin_majority_full.link.received moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games
open Refine.MoulinMajorityFull.Bits (lenOf lenAll)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem entryFormAt_is {t : MoulinMajority.Task G} (ok : t.Ok) {n : ℕ} {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G}
    (hf : FieldIs t n kept c f) (hl : (∃ y, f = .list y) ∨ ∃ w a b y m, f = .echo w a b y m) {p : ℕ}
    (hp : p < (allParties t).length) : List.Forall₂ FormIs (entryFormAt t c p) (f.entry t ((allParties t)[p])) := by
  unfold entryFormAt
  rcases hl with ⟨y, rfl⟩ | ⟨w, a, b, y, m, rfl⟩
  · obtain ⟨-, -, -, he, ho⟩ := hf
    rw [ho, ite_self]; exact he
  · obtain ⟨-, -, hk, -, he, ho, -⟩ := hf
    have hd := Loops.addsEnd_echo ok hk hp
    by_cases hq : p < Loops.addsEnd t c
    · rw [if_pos hq]; simp only [Field.entry, if_pos (hd.1 hq)]; exact he
    · rw [if_neg hq]; simp only [Field.entry, if_neg (mt hd.2 hq), List.append_nil]; exact ho

omit X in
theorem pieceAt_listed_length {t : MoulinMajority.Task G} {fs : List (MoulinMajority.Field G)} {common : Bytes} (hc : CommonFits t fs common)
    {i : ℕ} (hi : i < fs.length) (hl : (∃ f, fs[i] = .list f) ∨ ∃ w a b f m, fs[i] = .echo w a b f m) {k : ℕ}
    (hk : k < (fs[i].senders t).length) :
    (pieceAt (fieldForms (·.common t) fs i) k (bytesOf (·.common t) fs i common)).length =
      Form.size (fs[i].entry t (fs[i].senders t)[k]) := by
  have hF : fieldForms (·.common t) fs i = (fs[i].senders t).map fun j => (fs[i].entry t j, 0) := by
    rw [fieldForms_eq _ _ _ hi]
    rcases hl with ⟨y, e⟩ | ⟨w, a, b, y, m, e⟩ <;> exact common_listed (by simp [e])
  have hB := bytesOf_length (·.common t) fs i hi common hc
  rw [fieldForms_eq _ _ _ hi] at hF ⊢
  rw [hF] at hB ⊢
  set l := (fs[i].senders t).map fun j => (fs[i].entry t j, 0) with hl'
  have hkl : k < l.length := by simp [hl', hk]
  have e := formsSize_take_add_one l k hkl
  have le : formsSize (l.take (k + 1)) ≤ formsSize l := by
    conv_rhs => rw [← List.take_append_drop (k + 1) l]
    rw [formsSize_append]; omega
  have e1 : (l.drop k).take 1 = [l[k]] := by rw [List.drop_eq_getElem_cons hkl]; rfl
  simp only [pieceAt, e1, List.length_take, List.length_drop]
  simp [formsSize, hl'] at e le hB ⊢
  omega

omit X in
theorem append_entry_listed {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m)
    (hzc : ∀ x, I.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x) {b : U32}
    (hB : I.BITS = ok b) (hb : b.val ≤ 64)
    {x : Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}
    (h : LandedIs x t n kept fs common private') (hc : CommonFits t fs common) (cr : quorum.Quorum) (hcr : QuorumIs cr t)
    (i : Usize) (hi : i.val < fs.length) (hl : (∃ f, fs[i.val] = .list f) ∨ ∃ w a b f m, fs[i.val] = .echo w a b f m)
    (k : ℕ) (hk : k < (fs[i.val].senders t).length) (p : Usize)
    (hp : p.val = (placesOf t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)).from).1 + k)
    (vector : Usize) {pre post : Form} {y : Bool × ℕ}
    (he : fs[i.val].entry t (fs[i.val].senders t)[k] = pre ++ y :: post) (hv : vector.val = pre.length)
    (hw : b.val = width y.1) (hsz : 8 * Form.size (pre ++ y :: post) + 64 ≤ Usize.max)
    (rd : Vals → ℕ → ZMod m)
    (hrd : ∀ bs : Bytes, bs.length = Form.size [y] → ∀ g (hg : g < y.2),
      rd (unpack [y] bs) g = (((Bits.taken (width y.1) y.2 bs)[g]'(by simpa using hg)) : ZMod m))
    (out : alloc.vec.Vec F) (hroom : out.val.length + y.2 ≤ Usize.max) :
    open.append_entry I out x cr i vector p ⦃ r => ∃ l, r.val = out.val ++ l ∧ Goods L l ∧
      l.map L.val = (List.range y.2).map fun g =>
        rd (cut (span y) (skip pre.span (unpack (pre ++ y :: post)
          (pieceAt (fieldForms (·.common t) fs i.val) k (bytesOf (·.common t) fs i.val common))))) g ⦄ := by
  have hlen := h.fields.length_eq
  have hix : i.val < x.fields.val.length := hlen ▸ hi
  have hF : FieldIs t n kept (x.fields.val[i.val]'hix) fs[i.val] := h.fields.get hix hi
  have hsend : sideParties t (x.fields.val[i.val]'hix).from = fs[i.val].senders t := hF.1
  obtain ⟨hq, hseat⟩ := side_getElem t (x.fields.val[i.val]'hix).from k (by rw [hsend]; exact hk)
  have hpq : p.val < (allParties t).length := by rw [hp]; exact hq
  have hj : (allParties t)[p.val] = (fs[i.val].senders t)[k] := by
    simp only [hp]; rw [← hseat]; congr 1
  have hl' : (∃ y, fs[i.val] = .list y) ∨ ∃ w a b y m, fs[i.val] = .echo w a b y m := hl
  have hform := entryFormAt_is h.ok hF hl' hpq
  rw [hj, he] at hform
  set Lf := entryFormAt t (x.fields.val[i.val]'hix) p.val with hLf
  have hlL : Lf.length = pre.length + 1 + post.length := by
    have := hform.length_eq; simp at this; omega
  obtain ⟨hall, -, -⟩ := Bits.forms_fit hform
  have hpre : lenAll (Lf.take vector.val) = Form.size pre := by
    have := List.forall₂_take pre.length hform
    rw [List.take_left] at this
    rw [hv]; exact (Bits.forms_fit this).1
  have hvl : vector.val < Lf.length := by omega
  have hfv : FormIs Lf[vector.val] y := by
    have := List.Forall₂.get hform hvl (by simp; omega)
    simpa [hv] using this
  have hvlen : lenOf Lf[vector.val] = Form.size [y] := Bits.lenOf_form hfv
  have hsizes : Form.size (pre ++ y :: post) = Form.size pre + (Form.size [y] + Form.size post) := by
    simp [Form.size]
  have hw0 : 0 < b.val := by rw [hw]; cases y.1 <;> decide
  have hwid : width y.1 ≤ 44 := by cases y.1 <;> decide
  have hpiece := pieceAt_listed_length hc hi hl hk
  rw [he] at hpiece
  set pc := pieceAt (fieldForms (·.common t) fs i.val) k (bytesOf (·.common t) fs i.val common) with hpc
  have hvb : vectorBytes Lf vector.val pc = (pc.drop (Form.size pre)).take (Form.size [y]) := by
    simp only [vectorBytes, hpre, List.getElem?_eq_getElem hvl, Option.map_some, Option.getD_some, hvlen]
  have hvbl : (vectorBytes Lf vector.val pc).length = Form.size [y] := by
    rw [hvb, List.length_take, List.length_drop, hpiece, hsizes]; omega
  have hcount : 8 * (vectorBytes Lf vector.val pc).length / b.val = y.2 := by
    rw [hvbl, hw]; exact Bits.count_of_size y.1 y.2
  have hfit : lenAll (Lf.take (vector.val + 1)) ≤ pc.length := by
    rw [Bits.lenAll_take_succ hvl, hpre, hvlen, hpiece, hsizes]; omega
  have hget : ((Lf[vector.val]?.map lenOf).getD 0) = Form.size [y] := by
    rw [List.getElem?_eq_getElem hvl]; simpa using hvlen
  have hsane : ∀ v ∈ Lf, v.count.val * v.bits.val ≤ Usize.max := fun v hv' => by
    have := lenOf_le_lenAll hv'
    unfold lenOf at this
    generalize v.count.val * v.bits.val = cb at this ⊢
    omega
  refine spec_mono (open_append_entry_spec L hzc hB hb hw0 h hc cr hcr h.small i hi hl k hk p hp vector hvl hsane
    (by rw [hall]; omega) hfit out (by rw [hget]; omega) (by rw [hget, hw, Bits.count_of_size]; omega))
    fun r ⟨l, e1, g, e2⟩ => ⟨l, e1, g, ?_⟩
  have key : ∀ g (hg : g < y.2), rd (cut (span y) (skip pre.span (unpack (pre ++ y :: post) pc))) g =
      ((Bits.taken (width y.1) y.2 (vectorBytes Lf vector.val pc))[g]'(by simpa using hg) : ZMod m) := fun g hg => by
    rw [← Check.unpack_vector y post pre pc, ← hvb, hrd _ hvbl g hg]
  rw [e2, hcount, hw]
  refine List.ext_getElem (by simp) fun g h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact (key g (by simpa using h2)).symm

theorem at_zero_listed {t : MoulinMajority.Task G} {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m)
    (hzc : ∀ x, I.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x) {b : U32}
    (hB : I.BITS = ok b) (hb : b.val ≤ 64) (ok : G.Ok) (hn : NewPoints t)
    {x : Received} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}
    (h : LandedIs x t n kept fs common private') (hc : CommonFits t fs common)
    (i : Usize) (hi : i.val < fs.length) (hl : (∃ f, fs[i.val] = .list f) ∨ ∃ w a b f m, fs[i.val] = .echo w a b f m)
    (side : quorum.Side)
    (hsub : (placesOf t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)).from).1 ≤ (placesOf t side).1 ∧
      (placesOf t side).2 ≤ (placesOf t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)).from).2)
    (vector : Usize) {pre post : Form} {y : Bool × ℕ}
    (he : ∀ j ∈ sideParties t side, fs[i.val].entry t j = pre ++ y :: post) (hv : vector.val = pre.length)
    (hw : b.val = width y.1) (hsz : 8 * Form.size (pre ++ y :: post) + 64 ≤ Usize.max)
    (rd : Vals → ℕ → ZMod m)
    (hrd : ∀ bs : Bytes, bs.length = Form.size [y] → ∀ g (hg : g < y.2),
      rd (unpack [y] bs) g = (((Bits.taken (width y.1) y.2 bs)[g]'(by simpa using hg)) : ZMod m))
    (lst : Party G → Vals)
    (hlst : ∀ k (hk : k < (fs[i.val].senders t).length), lst ((fs[i.val].senders t)[k]) =
      unpack (fs[i.val].entry t (fs[i.val].senders t)[k])
        (pieceAt (fieldForms (·.common t) fs i.val) k (bytesOf (·.common t) fs i.val common)))
    (hf : degreeOf t side + 1 ≤ (sideParties t side).length) (hsz' : (sideParties t side).length ≤ 128) (hnb : y.2 ≤ 256)
    (hnd : (numL ((sideParties t side).map G.point) : List (ZMod m)).Nodup) :
    AtZero I (fun a v => L.good a ∧ L.val a = v) x i side vector y.2
      (fun g => Check.zeroOf G.point (sideParties t side) (degreeOf t side)
        fun j => rd (cut (span y) (skip pre.span (lst j))) g)
      (Check.Cols G.point (sideParties t side) (degreeOf t side) y.2
        fun j g => rd (cut (span y) (skip pre.span (lst j))) g) := by
  have hlen := h.fields.length_eq
  have hix : i.val < x.fields.val.length := hlen ▸ hi
  have hF : FieldIs t n kept (x.fields.val[i.val]'hix) fs[i.val] := h.fields.get hix hi
  have hsend : sideParties t (x.fields.val[i.val]'hix).from = fs[i.val].senders t := hF.1
  have lf := sideParties_length t (x.fields.val[i.val]'hix).from
  have ls := sideParties_length t side
  refine at_zero_spec L ok hn h.group h.small x rfl i vector side y.2 _ (fun p q1 q2 out go room => ?_) hf hsz' hnb hnd
  set s0 := (placesOf t (x.fields.val[i.val]'hix).from).1 with hs0
  have hk : p.val - s0 < (fs[i.val].senders t).length := by rw [← hsend, lf]; omega
  have hks : p.val - (placesOf t side).1 < (sideParties t side).length := by rw [ls]; omega
  obtain ⟨hq1, e1⟩ := side_getElem t side _ hks
  obtain ⟨hq2, e2⟩ := side_getElem t (x.fields.val[i.val]'hix).from (p.val - s0) (by rw [hsend]; exact hk)
  have hjs : (sideParties t side)[p.val - (placesOf t side).1] = (fs[i.val].senders t)[p.val - s0] := by
    have a : (placesOf t side).1 + (p.val - (placesOf t side).1) = s0 + (p.val - s0) := by omega
    have e3 : (fs[i.val].senders t)[p.val - s0] = (sideParties t (x.fields.val[i.val]'hix).from)[p.val - s0]'(by
        rw [hsend]; exact hk) := by
      simp only [hsend]
    rw [e1, e3, e2]
    congr 1
  have hmem : (fs[i.val].senders t)[p.val - s0] ∈ sideParties t side := by rw [← hjs]; exact List.getElem_mem _
  refine spec_mono (append_entry_listed L hzc hB hb h hc x.quorum.val h.group i hi hl (p.val - s0) hk p (by omega) vector
    (he _ hmem) hv hw hsz rd hrd out (by omega)) fun r ⟨l, e, g, e'⟩ => ⟨l, e, g, ?_⟩
  rw [e', List.getElem?_eq_getElem hks, Option.elim_some, hjs, hlst _ hk, he _ hmem]

end Refine.MoulinMajorityFull
