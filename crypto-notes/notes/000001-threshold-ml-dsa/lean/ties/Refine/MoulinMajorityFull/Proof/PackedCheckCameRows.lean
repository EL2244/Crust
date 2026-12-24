import Refine.MoulinMajorityFull.Proof.PackedCheckCameBase
import Refine.MoulinMajorityFull.Proof.PackedCheckLaws
open Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Common (Bytes)
variable {G : Setup} {t : MoulinMajority.Task G} {d : link.received.Received} {f : MoulinMajority.Field G} {l : Party G → Vals}

def Ours' (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) : Prop := (∃ x, f = .list x) ∨ ∃ w ts x m, f = .echo w t.partyList ts x m
theorem Came.lists' {f d r l} (h : Came t f d r l) (ho : Ours' t f) : Lists d t f l := by
  obtain ⟨m, kept, common, private', own, b, k, x, k', w, a, e, hL, rfl, hf, hx, ht, rfl, rfl⟩ := h
  refine ⟨m, kept, common, private', hL, by simpa [CommonFits, formsOf] using (cut_one hf hx).2, fun j hj => ?_⟩
  refine list_one hf hx ?_ ?_ ?_ ht w a e j hj <;> rcases ho with ⟨x, rfl⟩ | ⟨w, ts, x, m, rfl⟩ <;>
    first | exact dealers_nodup _ | exact olds_nodup _ | rfl | simp
theorem vector_spec' (hn : t.receivers = ∅) (ho : Ours' t f) (h : Lists d t f l) (p : Usize) (hp : p.val < (f.senders t).length) {pre post : Form}
    {y : Bool × ℕ} (e : f.entry t (f.senders t)[p.val] = pre ++ y :: post) (hs : Form.size (pre ++ y :: post) ≤ 400) (k : Usize)
    (hk : k.val = pre.length) : check.vector d p k ⦃ s => s.val.length = Form.size [y] ∧
      MoulinMajority.unpack [y] (bytes s.val) = cut (span y) (skip pre.span (l (f.senders t)[p.val])) ⦄ := by
  obtain ⟨n, kept, common, private', h, hc, hl⟩ := h
  have hf : f.common t = (f.senders t).map fun j => (f.entry t j, 0) := by rcases ho with ⟨x, rfl⟩ | ⟨w, ts, x, m, rfl⟩ <;> rfl
  unfold check.vector
  step with landed_field_spec h as ⟨c, ec, hc'⟩; step with landed_quorum_spec as ⟨cr, ecr⟩; subst ecr
  step with field_entry_of_spec h.group h.small as ⟨forms, hforms⟩
  have hv : List.Forall₂ FormIs forms.val (pre ++ y :: post) := by
    rw [hforms, ← e]
    rcases ho with ⟨x, rfl⟩ | ⟨w, ts, x, m, rfl⟩
    · have := hc'.2.2; rw [this.2.2, ite_self]; exact this.2.1
    · have := hc'.2.2
      have hp' : p.val < (allParties t).length := by simp only [allParties, List.length_append]; exact Nat.lt_add_right _ hp
      have e1 := Loops.addsEnd_echo h.ok this.1 hp'
      simp only [allParties, List.getElem_append_left (show p.val < t.partyList.length from hp)] at e1
      simp only [Field.entry, Field.senders, ← e1]
      split_ifs
      · exact this.2.2.1
      · rw [List.append_nil]; exact this.2.2.2.1
  have hlen := hv.length_eq
  simp only [List.length_append, List.length_cons] at hlen
  have sz : Form.size (pre ++ y :: post) = Form.size pre + (Form.size [y] + Form.size post) := by simp [Form.size]
  step as ⟨s, hs1, _⟩
  have hv1 : List.Forall₂ FormIs s.val pre := by
    have := List.forall₂_take pre.length hv
    rw [List.take_left, ← hk] at this
    rw [hs1]; exact this
  obtain ⟨a1, a2, -⟩ := Bits.forms_fit hv1
  refine spec_bind (Bits.wire_len_spec s (fun v hv' => ?_) (by rw [a1]; scalar_tac)) fun start hst => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv'
    have b := List.Forall₂.get hv1 hi (hv1.length_eq ▸ hi)
    have := a2 _ (List.get_mem pre ⟨i, hv1.length_eq ▸ hi⟩)
    simp only [List.get_eq_getElem, Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at b this hs sz
    rw [b.1, b.2.1]; scalar_tac
  have from0 : (placesOf t c.from).1 = 0 := by
    have := (hc'.2.1 hn).1; cases e : c.from <;> first | rfl | exact absurd e this
  refine spec_bind (landed_entry_spec h hc 0#usize (by simp) (by rcases ho with ⟨x, rfl⟩ | ⟨w, ts, x, m, rfl⟩ <;> simp) p.val hp p
    (by rw [ec] at from0; exact ((congrArg (· + p.val) from0).trans (Nat.zero_add _)).symm)) fun b hb => ?_
  replace hb : bytes b.val = pieceAt (f.common t) p.val common := by
    rw [hb, pieceAt_bytesOf _ _ _ (by simp) _ (by simpa [fieldForms, hf] using hp)]; simp [formsOf]
  have lb : b.val.length = Form.size (pre ++ y :: post) := by
    have hcf : formsSize (f.common t) = common.length := by simpa [CommonFits, formsOf] using hc
    have hp2 : p.val < (f.common t).length := by simpa [hf] using hp
    have := formsSize_append ((f.common t).take p.val) ((f.common t).drop p.val)
    rw [List.take_append_drop, List.drop_eq_getElem_cons hp2] at this
    rw [← bytes_length, hb, pieceAt_pieces _ _ hp2, pieces_getElem _ _ _ (by simpa [sizes] using hp2), List.length_take, List.length_drop]
    simp only [formsSize, sizes, List.map_cons, List.sum_cons, List.map_take, List.getElem_map, hf, e] at this hcf ⊢
    omega
  step as ⟨v, ev⟩
  have hy : FormIs v y := by
    have := List.Forall₂.get hv (i := k.val) (by omega) (by simp; omega)
    simpa [ev, hk] using this
  step with Bits.form_len_spec hy as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨r, er, lr⟩
  refine ⟨by scalar_tac, ?_⟩
  rw [hl _ hp, e, ← unpack_vector, ← hb, er, List.slice, bytes_take, bytes_drop, hst, a1, show i1.val - Form.size pre = Form.size [y] by omega]

variable [MoulinMajority.Rust.Ext]
theorem rows_p_of (hn : t.receivers = ∅) (ho : Ours' t f) (h : Lists d t f l) {side : Side}
    (hside : side = .Old ∨ side = .Signers) {ls : List (Party G)} (hls : sideParties t side = ls) (hp : ls <+: f.senders t)
    (hshort : ls.length ≤ 129) (pre : Form) {n : ℕ} (hy : n ≤ 24)
    (e : ∀ j ∈ ls, ∃ post, f.entry t j = pre ++ (false, n) :: post ∧ Form.size (pre ++ (false, n) :: post) ≤ 400) (k : Usize)
    (hk : k.val = pre.length) :
    RowsP d side k ls n (fun j g => (l j (pre.span.1 + g)).1) := by
  have ⟨n0, kept, common, private', hL, _⟩ := h
  obtain ⟨c, ec, rfl⟩ := spec_imp_exists (landed_quorum_spec d)
  have hlen : (placesOf t side).1 = 0 ∧ (placesOf t side).2 = ls.length := by
    have := congrArg List.length (sideParties_map t side)
    rcases hside with rfl | rfl <;> exact ⟨rfl, by simpa [hls, placesOf] using this⟩
  unfold RowsP
  refine spec_mono (rows_of_spec (R := fun x v => fpLaws.good x ∧ fpLaws.val x = v) field.Fp.Insts.Moulin_majority_fullFieldScalar ec (a := 0)
    (n := n) (ls := ls) (col := fun j g => (l j (pre.span.1 + g)).1)
    (spec_mono (quorum_places_spec hL.group hL.small side) fun r hr => by omega) ?_) fun r hr => ?_
  · intro p hp' _
    obtain ⟨post, e1, e2⟩ := e _ (List.getElem_mem hp')
    have e3 : (f.senders t)[p.val]'(hp'.trans_le hp.length_le) = ls[p.val - 0] := (hp.getElem hp').symm
    refine spec_mono (vector_spec' hn ho h p (hp'.trans_le hp.length_le) (e3 ▸ e1) e2 k hk) fun s ⟨h1, h2⟩ rows hr => ?_
    have : s.val.length ≤ 132 := by rw [h1]; simp [Form.size, width]; omega
    have hrl : rows.val.length ≤ 24 * 129 := le_trans hr (Nat.mul_le_mul hy hshort)
    refine spec_mono (Bits.into_p s h1 rows (by scalar_tac) (by scalar_tac)) fun r ⟨z, e, hz⟩ => ⟨z, e, ?_⟩
    have hz' := holdsP_tab.1 hz
    refine ⟨hz'.1, fun g hg => ?_⟩
    have hzl := hz'.1
    have := hz'.2 g hg
    rw [h2, e3] at this
    simp only [cut, skip, span, Bool.false_eq_true, if_false] at this
    rw [if_pos (by omega)] at this
    exact this
  · rw [Tab.forall₂]
    have e4 : rowsOf ls n (fun j g => (l j (pre.span.1 + g)).1) = (List.range (ls.length * n)).map fun m =>
        ls[m / n]?.elim 0 fun j => (l j (pre.span.1 + m % n)).1 := by
      refine List.ext_getElem (by simp [rowsOf_length, Nat.mul_comm]) fun m h1 h2 => ?_
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · simp [rowsOf_length, h0] at h1
        · exact h0
      have hm : m / n < ls.length := by
        rw [rowsOf_length] at h1; exact (Nat.div_lt_iff_lt_mul hn0).2 (by rw [Nat.mul_comm]; exact h1)
      have := rowsOf_get (ls := ls) (n := n) (col := fun j g => (l j (pre.span.1 + g)).1) hm (Nat.mod_lt m hn0)
      rw [Nat.div_add_mod, List.getD_eq_getElem _ _ h1] at this
      rw [this]; simp [List.getElem?_eq_getElem hm]
    rw [← e4]; exact hr
theorem rows_q_of (hn : t.receivers = ∅) (ho : Ours' t f) (h : Lists d t f l) {side : Side}
    (hside : side = .Old ∨ side = .Signers) {ls : List (Party G)} (hls : sideParties t side = ls) (hp : ls <+: f.senders t)
    (hshort : ls.length ≤ 129) (pre : Form) (hpre : pre.span.2 = 0)
    (e : ∀ j ∈ ls, ∃ post, f.entry t j = pre ++ (true, 16) :: post ∧ Form.size (pre ++ (true, 16) :: post) ≤ 400) (k : Usize)
    (hk : k.val = pre.length) :
    RowsQ d side k ls 16 (fun j g => (l j g).2) := by
  have ⟨n0, kept, common, private', hL, _⟩ := h
  obtain ⟨c, ec, rfl⟩ := spec_imp_exists (landed_quorum_spec d)
  have hlen : (placesOf t side).1 = 0 ∧ (placesOf t side).2 = ls.length := by
    have := congrArg List.length (sideParties_map t side)
    rcases hside with rfl | rfl <;> exact ⟨rfl, by simpa [hls, placesOf] using this⟩
  unfold RowsQ
  refine spec_mono (rows_of_spec (R := fun x v => fqLaws.good x ∧ fqLaws.val x = v) field.Fq.Insts.Moulin_majority_fullFieldScalar ec (a := 0)
    (n := 16) (ls := ls) (col := fun j g => (l j g).2)
    (spec_mono (quorum_places_spec hL.group hL.small side) fun r hr => by omega) ?_) fun r hr => ?_
  · intro p hp' _
    obtain ⟨post, e1, e2⟩ := e _ (List.getElem_mem hp')
    have e3 : (f.senders t)[p.val]'(hp'.trans_le hp.length_le) = ls[p.val - 0] := (hp.getElem hp').symm
    refine spec_mono (vector_spec' hn ho h p (hp'.trans_le hp.length_le) (e3 ▸ e1) e2 k hk) fun s ⟨h1, h2⟩ rows hr => ?_
    have : s.val.length = 46 := h1
    have hrl : rows.val.length ≤ 16 * 129 := le_trans hr (Nat.mul_le_mul le_rfl hshort)
    refine spec_mono (Bits.into_q s h1 rows (by scalar_tac) (by scalar_tac)) fun r ⟨z, e, hz⟩ => ⟨z, e, ?_⟩
    have hz' := holdsQ_tab.1 hz
    refine ⟨hz'.1, fun g hg => ?_⟩
    have hzl := hz'.1
    have := hz'.2 g hg
    rw [h2, e3] at this
    simp only [cut, skip, span, if_true, hpre, Nat.zero_add] at this
    rw [if_pos (by omega)] at this
    exact this
  · rw [Tab.forall₂]
    have e4 : rowsOf ls 16 (fun j g => (l j g).2) = (List.range (ls.length * 16)).map fun m =>
        ls[m / 16]?.elim 0 fun j => (l j (m % 16)).2 := by
      refine List.ext_getElem (by simp [rowsOf_length, Nat.mul_comm]) fun m h1 h2 => ?_
      have hn0 : 0 < 16 := by decide
      have hm : m / 16 < ls.length := by
        rw [rowsOf_length] at h1; exact (Nat.div_lt_iff_lt_mul hn0).2 (by rw [Nat.mul_comm]; exact h1)
      have := rowsOf_get (ls := ls) (n := 16) (col := fun j g => (l j g).2) hm (Nat.mod_lt m hn0)
      rw [Nat.div_add_mod, List.getD_eq_getElem _ _ h1] at this
      rw [this]; simp [List.getElem?_eq_getElem hm]
    rw [← e4]; exact hr
end Refine.MoulinMajorityFull.Check
