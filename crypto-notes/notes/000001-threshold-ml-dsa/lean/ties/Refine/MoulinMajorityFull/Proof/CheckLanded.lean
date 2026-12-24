import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.CheckOpened
import Refine.MoulinMajorityFull.Proof.CheckPlan
import Refine.MoulinMajorityFull.Proof.Landed
open _root_.Rust MoulinMajority
open moulin_majority_full.link.received moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Common (Bytes)
variable {G : Setup} {t : MoulinMajority.Task G} {d : Received} {f : MoulinMajority.Field G} {l : Party G → Vals}

def Lists (d : Received) (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) (l : Party G → Vals) : Prop := ∃ n kept common private',
  LandedIs d t n kept [f] common private' ∧ CommonFits t [f] common ∧
    ∀ k (hk : k < (f.senders t).length), l (f.senders t)[k] = MoulinMajority.unpack (f.entry t (f.senders t)[k]) (pieceAt (f.common t) k common)
def Ours (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) : Prop := (∃ x, f = .list x) ∨ ∃ w x m, f = .echo w t.partyList t.partyList x m
theorem Apart.short {ls : List (Party G)} {f : ℕ} (h : Apart ls f) : ls.length ≤ 129 := by
  have := (h.1.map_on h.2.1).length_le_of_subset (l₂ := List.range 129) fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (Nat.lt_succ_of_le (h.2.2.1 j hj))
  simpa using this
theorem dealers_prefix : t.dealers = t.partyList.take (dealersEnd t) := by
  cases t with
  | reshare S a ρ => simp [dealersEnd, Task.dealers, Task.partyList, Task.parties]
  | keygen ρ => simp only [dealersEnd, List.take_eq_take_min.symm, min_comm]; rfl
  | batch S k K => simp only [dealersEnd, List.take_eq_take_min.symm, min_comm]; rfl
theorem vector_spec (hn : t.receivers = ∅) (ho : Ours t f) (h : Lists d t f l) (p : Usize) (hp : p.val < (f.senders t).length) {pre post : Form}
    {y : Bool × ℕ} (e : f.entry t (f.senders t)[p.val] = pre ++ y :: post) (hs : Form.size (pre ++ y :: post) ≤ 400) (k : Usize)
    (hk : k.val = pre.length) : check.vector d p k ⦃ s => s.val.length = Form.size [y] ∧
      MoulinMajority.unpack [y] (bytes s.val) = cut (span y) (skip pre.span (l (f.senders t)[p.val])) ⦄ := by
  obtain ⟨n, kept, common, private', h, hc, hl⟩ := h
  have hf : f.common t = (f.senders t).map fun j => (f.entry t j, 0) := by rcases ho with ⟨x, rfl⟩ | ⟨w, x, m, rfl⟩ <;> rfl
  unfold check.vector
  step with landed_field_spec h as ⟨c, ec, hc'⟩; step with landed_quorum_spec as ⟨cr, ecr⟩; subst ecr
  step with field_entry_of_spec h.group h.small as ⟨forms, hforms⟩
  have hv : List.Forall₂ FormIs forms.val (pre ++ y :: post) := by
    rw [hforms, ← e]
    rcases ho with ⟨x, rfl⟩ | ⟨w, x, m, rfl⟩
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
  refine spec_bind (landed_entry_spec h hc 0#usize (by simp) (by rcases ho with ⟨x, rfl⟩ | ⟨w, x, m, rfl⟩ <;> simp) p.val hp p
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
theorem Lists.cut (h : Lists d t f l) {j : Party G} (hj : j ∈ f.senders t) : l j = MoulinMajority.cut (f.entry t j).span (l j) := by
  obtain ⟨_, _, _, _, -, -, h⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
  rw [h k hk]; exact unpack_cut _ _
variable [MoulinMajority.Rust.Ext]
theorem opens_of {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (Λ : Laws I m) (hG : G.Ok) (hn : t.receivers = ∅) (ho : Ours t f)
    (h : Lists d t f l) {side : Side} (hside : side = .Dealers ∨ side = .Old) {ls : List (Party G)} (hls : sideParties t side = ls)
    (hA : Apart ls t.f) (hnum : (numL (ls.map G.point) : List (ZMod m)).Nodup) (hp : ls <+: f.senders t) {pre : Form} {y : Bool × ℕ}
    (hy : y.2 ≤ 24) (e : ∀ j ∈ ls, ∃ post, f.entry t j = pre ++ y :: post ∧ Form.size (pre ++ y :: post) ≤ 400) (k : Usize)
    (hk : k.val = pre.length) {rd : Vals → ℕ → ZMod m} {col : Party G → ℕ → ZMod m}
    (hcol : ∀ j, ∀ g < y.2, rd (cut (span y) (skip pre.span (l j))) g = col j g)
    (into : ∀ (s : Slice U8) (out : alloc.vec.Vec F), s.val.length = Form.size [y] → out.val.length ≤ 2 ^ 20 → wire.read_into I s out ⦃ r =>
      ∃ z, r.val = out.val ++ z ∧ Tab (fun x v => Λ.good x ∧ Λ.val x = v) z y.2 (rd (MoulinMajority.unpack [y] (bytes s.val))) ⦄) :
    Opens I (fun x v => Λ.good x ∧ Λ.val x = v) d side k y.2 (fun g => zeroOf G.point ls t.f (col · g)) (Cols G.point ls t.f y.2 col) := by
  have ⟨n, kept, common, private', hL, _⟩ := h
  have short := hA.short
  obtain ⟨c, ec, rfl⟩ := spec_imp_exists (landed_quorum_spec d)
  have hlen : (placesOf t side).1 = 0 ∧ (placesOf t side).2 = ls.length := by
    have := congrArg List.length (sideParties_map t side)
    rcases hside with rfl | rfl <;> exact ⟨rfl, by simpa [hls, placesOf] using this⟩
  refine opened_spec I ec (a := 0) hA.2.2.2 hnum (spec_mono (quorum_places_spec hL.group hL.small side) fun r hr => by omega) ?_ ?_
  · intro p hp' _
    obtain ⟨post, e1, e2⟩ := e _ (List.getElem_mem hp')
    have e3 : (f.senders t)[p.val]'(hp'.trans_le hp.length_le) = ls[p.val - 0] := (hp.getElem hp').symm
    refine spec_mono (vector_spec hn ho h p (hp'.trans_le hp.length_le) (e3 ▸ e1) e2 k hk) fun s ⟨h1, h2⟩ rows hr => ?_
    refine spec_mono (into s rows h1 (by nlinarith)) fun r ⟨z, e, hz⟩ => ⟨z, e, hz.congr fun g hg => ?_⟩
    rw [h2, e3, hcol _ g hg]
  · have hf := hA.2.2.2
    refine spec_mono (quorum_points_spec hG (fun k hk => by simp [Task.receiverList, hn] at hk) hL.group hL.small side) fun v hv => ?_
    rw [hls] at hv
    have lv : v.val.length = ls.length := by simpa [Rust.nats] using congrArg List.length hv
    refine spec_mono (points_Fit_at_zero_spec Λ v.deref _ (by rw [deref_val, hL.group.f]; omega)) fun T hT rows hr => ?_
    rw [deref_val, show v.val.map (·.val) = _ from hv, hL.group.f] at hT
    have lr : rows.val.length = y.2 * ls.length := by rw [hr.length_eq, rowsOf_length]
    have hv' : Goods Λ rows.val ∧ rows.val.map Λ.val = rowsOf ls y.2 col := by
      generalize rows.val = a, rowsOf ls y.2 col = b at hr
      induction hr with
      | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
      | cons h _ ih => exact ⟨List.forall_mem_cons.2 ⟨h.1, ih.1⟩, by rw [List.map_cons, h.2, ih.2]⟩
    have s1 : T.parties.val = ls.length := by simpa [FitL.atZero, FitL.new] using hT.1
    have s2 : T.opens.val = 1 := by simpa [FitL.atZero, FitL.new] using hT.2.1
    have s3 : T.weights.val.length ≤ ls.length + 1 := by
      have := congrArg List.length hT.2.2.1; have := hT.2.2.2.2.2; rw [← hT.1, ← hT.2.1] at this; simp only [List.length_map] at *; omega
    have b1 : rows.val.length ≤ 24 * 129 := by rw [lr]; exact Nat.mul_le_mul hy short
    have b2 : rows.val.length * T.weights.val.length ≤ 24 * 129 * 130 := Nat.mul_le_mul b1 (by omega)
    refine spec_mono (points_Fit_read_spec Λ T _ hT rows hv'.1 (by omega) (by scalar_tac) (by scalar_tac)
      (by rw [s1, lr, Nat.mul_div_cancel _ (by omega)]) (by omega) (by scalar_tac)) fun r ⟨g1, g2, g3⟩ => ?_
    rw [hv'.2] at g2 g3
    refine ⟨?_, by rw [← g3, Option.map_eq_none_iff]⟩
    rw [← g2, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun x hx => ⟨g1 x hx, rfl⟩
theorem opens_p (hG : G.Ok) (hn : t.receivers = ∅) (ho : Ours t f) (h : Lists d t f l) {side : Side} (hside : side = .Dealers ∨ side = .Old)
    {ls : List (Party G)} (hls : sideParties t side = ls) (hA : Apart ls t.f) (hp : ls <+: f.senders t) (pre : Form) {n : ℕ} (hy : n ≤ 24)
    (e : ∀ j ∈ ls, ∃ post, f.entry t j = pre ++ (false, n) :: post ∧ Form.size (pre ++ (false, n) :: post) ≤ 400) (k : Usize)
    (hk : k.val = pre.length) : OpensP d t l side ls k pre.span.1 n :=
  opens_of fpLaws hG hn ho h hside hls hA (numL_nodup_fst hA.1 hA.2.1 hA.2.2.1) hp (y := (false, n)) hy e k hk
    (rd := fun v g => (v g).1) (fun _ _ hg => if_pos hg) fun s out h1 h2 =>
      have : s.val.length ≤ 132 := by rw [h1]; simp [Form.size, width]; omega
      spec_mono (Bits.into_p s h1 out (by scalar_tac) (by scalar_tac)) fun _ ⟨z, e, hz⟩ => ⟨z, e, holdsP_tab.1 hz⟩
theorem opens_q (hG : G.Ok) (hn : t.receivers = ∅) (ho : Ours t f) (h : Lists d t f l) {side : Side} (hside : side = .Dealers ∨ side = .Old)
    {ls : List (Party G)} (hls : sideParties t side = ls) (hA : Apart ls t.f) (hp : ls <+: f.senders t)
    (e : ∀ j ∈ ls, ∃ post, f.entry t j = [(false, 8)] ++ (true, 16) :: post ∧ Form.size ([(false, 8)] ++ (true, 16) :: post) ≤ 400) :
    OpensQ d t l side ls 1#usize 16 :=
  opens_of fqLaws hG hn ho h hside hls hA (numL_nodup_snd hA.1 hA.2.1 hA.2.2.1) hp (y := (true, 16)) (by decide) e 1#usize rfl
    (rd := fun v g => (v g).2) (fun _ g hg => (if_pos hg).trans (congrArg (fun k => (l _ k).2) (Nat.zero_add g))) fun s out h1 h2 =>
      have : s.val.length = 46 := h1
      spec_mono (Bits.into_q s h1 out (by scalar_tac) (by scalar_tac)) fun _ ⟨z, e, hz⟩ => ⟨z, e, holdsQ_tab.1 hz⟩
variable (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅)
include hG ht hn
theorem listed1_of (h : Lists d t (.list [(false, 8), (true, 16)]) l) : Listed1 t d l :=
  ⟨fun _ hj => h.cut hj, opens_p hG hn (.inl ⟨_, rfl⟩) h (.inl rfl) rfl (apart_dealers hG ht) List.prefix_rfl [] (by decide)
    (fun _ _ => ⟨_, rfl, by decide⟩) _ rfl,
    opens_q hG hn (.inl ⟨_, rfl⟩) h (.inl rfl) rfl (apart_dealers hG ht) List.prefix_rfl fun _ _ => ⟨_, rfl, by decide⟩⟩
theorem listed_of (h : Lists d t (.list [(false, 8)]) l) : Listed t d l :=
  ⟨fun _ hj => h.cut hj, opens_p hG hn (.inl ⟨_, rfl⟩) h (.inl rfl) rfl (apart_dealers hG ht) List.prefix_rfl [] (by decide)
    (fun _ _ => ⟨_, rfl, by decide⟩) _ rfl⟩
theorem gated_of (hk : t.slots = 0) (h : Lists d t (.echo "gate" t.partyList t.partyList [(false, 8), (true, 16)] [(false, 24), (false, 8)]) l) : Gated t d l := by
  have pre : t.dealers <+: t.partyList := dealers_prefix ▸ List.take_prefix _ _
  have ho : Ours t _ := .inr ⟨"gate", [(false, 8), (true, 16)], [(false, 24), (false, 8)], rfl⟩
  have hD := apart_dealers hG ht; have hS := apart_olds hG ht
  refine ⟨fun j hj => ?_, opens_p hG hn ho h (.inl rfl) rfl hD pre [(false, 8), (true, 16)] (by decide) (fun j hj => ?_) _ rfl,
    opens_p hG hn ho h (.inl rfl) rfl hD pre [(false, 8), (true, 16), (false, 24)] (by decide) (fun j hj => ?_) _ rfl,
    opens_p hG hn ho h (.inr rfl) rfl hS List.prefix_rfl [] (by decide) (fun j _ => ?_) _ rfl,
    opens_q hG hn ho h (.inr rfl) rfl hS List.prefix_rfl fun j _ => ?_⟩
  · have := h.cut (pre.subset hj)
    rwa [Field.entry, if_pos hk, if_pos hj] at this
  · exact ⟨[(false, 8)], by rw [Field.entry, if_pos hk, if_pos (show j ∈ t.dealers from hj)], by decide⟩
  · exact ⟨[], by rw [Field.entry, if_pos hk, if_pos (show j ∈ t.dealers from hj)]; rfl, by decide⟩
  · exact ⟨_, rfl, by split_ifs <;> decide⟩
  · exact ⟨_, rfl, by split_ifs <;> decide⟩
end Refine.MoulinMajorityFull.Check
