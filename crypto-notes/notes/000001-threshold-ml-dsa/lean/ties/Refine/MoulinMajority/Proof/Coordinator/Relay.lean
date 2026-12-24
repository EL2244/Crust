import Refine.MoulinMajority.Proof.Coordinator.Hand
open Common MoulinMajority MoulinMajority.ByteBlame
/-! # One field of a reply -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {l : Link G} {m : Party G → ByteBlame.Parts G} {f : MoulinMajority.Field G} {c : wire.Field} {g : group.Group} {n : ℕ} {i j : Party G} {p : ByteBlame.Parts G}

theorem sizeOf'_le (ok : RoundOk l) (hf : f ∈ l.fields) (hl : isListed f ∨ isValued f) (hi : i ∈ f.senders l.task) :
    sizeOf' (entryPart f (formK l i f)) ≤ 2 ^ 32 := by
  by_cases hv : isValued f
  · have := (ok.small f hf i).2.1
    rw [shape_valued hv, shapeSize_inl] at this
    simpa [entryPart_valued hv hi, sizeOf'] using this
  · cases f <;> simp [isListed, isValued] at hl hv
    simp [entryPart, isTagged, formK, sentForm, hi, sizeOf', Form.size]
theorem entry_le (ok : RoundOk l) (hf : f ∈ l.fields) (j : Party G) : sizeOf' (entryPart f (formK l j f)) ≤ 2 ^ 40 := by
  have sm := (ok.small f hf j).2.1
  have tl := targets_le ok hf j
  by_cases hj : j ∈ f.senders l.task
  swap
  · simp [formK_none hj, entryPart, sizeOf']
  by_cases hv : isListed f ∨ isValued f
  · exact (sizeOf'_le ok hf hv hj).trans (by norm_num)
  by_cases hr : routeOf f = .Hand
  · obtain ⟨e1, e2, e3⟩ := formK_hand hr hj
    rw [e3] at sm
    simp only [entryPart, e2, Bool.false_eq_true, if_false, e1, sizeOf', List.map_replicate, List.sum_replicate, smul_eq_mul]
    nlinarith
  cases f <;> simp [isListed, isValued, routeOf, Field.senders] at hv hr hj
  · simp only [entryShape, shapeSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at sm
    simp only [entryPart, isTagged, formK, sentForm, Field.senders, hj, not_true, if_false, Bool.false_eq_true, List.map_const']
    split_ifs at sm ⊢ <;> rw [sizeOf'_replicate] <;> omega
  · simp only [entryPart, isTagged, formK, sentForm, Field.senders, hj, not_true, if_false, Bool.false_eq_true]
    simp only [entryShape, shapeSize, sizeOf', List.map_map, Function.comp_def, Nat.add_zero] at sm ⊢; omega
theorem list_spec (hf : l.fields[n]? = some f) (few : l.fields.length ≤ 8) (hc : c.route = routeOf f) {cut : wire.Cut} (hm : MsgIs l i cut p)
    {nn : Usize} (en : nn.val = n) (out : alloc.vec.Vec U8) (hb : isListed f → out.val.length + (entryOf p n).length ≤ Usize.max) :
    wire.list c cut nn out ⦃ r => bytes r.val = bytes out.val ++ if isListed f then entryOf p n else [] ⦄ := by
  have hn := (List.getElem?_eq_some_iff.1 hf).1
  have go (hl : isListed f) : (do let i ← 2#usize * nn; let s ← cut.at i; alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) ⦃ r =>
      bytes r.val = bytes out.val ++ if isListed f then entryOf p n else [] ⦄ := by
    step as ⟨k, ek⟩
    refine spec_bind (hm.entry_spec hn (by omega)) fun s hs => ?_
    exact spec_mono (extend_spec out s (by rw [← bytes_length s.val, hs]; exact hb hl)) fun r hr => by rw [hr, bytes_append, hs, if_pos hl]
  unfold wire.list
  simp only [route_eq, bind_tc_ok, hc]
  cases f <;> simp only [routeOf, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true] <;>
    first | exact go rfl | exact (spec_ok _).2 (by simp [isListed])
/-- What party j gets in field n from the parties ls. -/
def handedBy (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) (m : Party G → ByteBlame.Parts G) (n : ℕ) (ls : List (Party G)) (j : Party G) : Bytes :=
  (ls.filter (j ∈ f.targets t ·)).flatMap fun i => pieceFor t f (m i) n i j
theorem no_targets (h : ¬ (isTagged f ∨ routeOf f = .Hand)) (t : MoulinMajority.Task G) (i) : f.targets t i = [] := by
  cases f <;> first | rfl | simp [isTagged, routeOf] at h
theorem handedBy_le (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) (hf : l.fields[n]? = some f) {ls} (hl : ls ⊆ f.senders l.task) (j) :
    (handedBy l.task f m n ls j).length ≤ 2 ^ 32 * ls.length := by
  have hm' := List.mem_of_getElem? hf
  induction ls with
  | nil => simp [handedBy]
  | cons i ls ih =>
    have := ih fun x hx => hl (by simp [hx])
    unfold handedBy at *
    rw [List.filter_cons, List.length_cons]
    split
    · rename_i x
      have x : j ∈ f.targets l.task i := by simpa using x
      have a := (pieceFor_size (hm i ((ok.senders f hm').2 (hl (by simp)))) hf (hl (by simp)) x).length
      have b := piece_le ok hm' (by rintro e rfl; simp [Field.targets] at x)
      rw [List.flatMap_cons, List.length_append]; omega
    · omega
theorem listed_le (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) (hf : l.fields[n]? = some f) (h : isListed f) {ls}
    (hl : ls ⊆ f.senders l.task) : (ls.flatMap fun j => entryOf (m j) n).length ≤ 2 ^ 32 * ls.length := by
  have hm' := List.mem_of_getElem? hf
  induction ls with
  | nil => simp
  | cons i ls ih =>
    have := ih fun x hx => hl (by simp [hx])
    have a := ((hm i ((ok.senders f hm').2 (hl (by simp)))).entry_size hf).1
    have b := sizeOf'_le ok hm' (.inl h) (hl (List.mem_cons_self))
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem CutsAre.parted {cuts} (h : CutsAre l cuts m) (j) (hj : j ∈ partyList l.task) : Parted l j (m j) := (h.at hj).2.1
/-- relay lists the entries of field n and hands on its pieces. -/
theorem wire_relay_spec (ok : RoundOk l) (hf : l.fields[n]? = some f) (hc : FieldIs l c f) (hg : GroupIs g l.task) {cuts : Slice wire.Cut}
    (hm : CutsAre l cuts.val m) {nn : Usize} (en : nn.val = n) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 50)
    {ps : Slice (alloc.vec.Vec U8)} {φ} (h : Rows l.task ps.val φ) (hb : ∀ j ∈ partyList l.task, (φ j).length ≤ 2 ^ 49) :
    wire.relay c g cuts nn out ps ⦃ r => bytes r.1.val = bytes out.val ++ (if isListed f then (f.senders l.task).flatMap fun j => entryOf (m j) n else []) ∧
      Rows l.task r.2.val fun j => φ j ++ handedBy l.task f m n (f.senders l.task) j ⦄ := by
  have hw := ok.sound.max
  have hm' := List.mem_of_getElem? hf
  have sl := senders_le ok hm'
  unfold wire.relay
  refine spec_bind hc.tagged_spec fun b eb => ?_
  refine spec_bind (Pₘ := fun r => r.1 = c ∧ (r.2 = true ↔ isTagged f ∨ routeOf f = .Hand)) ?_ fun ⟨c', hands⟩ ⟨ec, eh⟩ => ?_
  · split
    · exact (spec_ok _).2 ⟨rfl, by simp_all⟩
    · simp only [route_eq, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, by simp_all [hc.route]⟩
  dsimp only at ec eh
  subst ec
  rw [uncurry_apply_pair]
  unfold wire.relay_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × Slice (alloc.vec.Vec U8) × Bool) => s.2.2 = hands ∧
    bytes s.1.val = bytes out.val ++ (if isListed f then ((f.senders l.task).take k).flatMap fun j => entryOf (m j) n else []) ∧
    Rows l.task s.2.1.val fun j => φ j ++ handedBy l.task f m n ((f.senders l.task).take k) j) _ 0#usize c'.from.len _ (by simp)
    ⟨rfl, by simp, by simpa [handedBy] using h⟩ ?_ ?_
  · rintro k it it' ⟨o, s, hs⟩ hk ek ⟨rfl, h1, h2⟩
    dsimp only at h1 h2
    obtain ⟨hk', ej⟩ := place_at hc.senders (by simpa using hk)
    have hi := List.getElem_mem hk'
    obtain ⟨hp, hmsg⟩ := hm.at ((ok.senders f hm').2 hi)
    have sub := List.take_subset k.val (f.senders l.task)
    have tk : ((f.senders l.task).take k.val).length ≤ 256 := by simp; omega
    simp only [wire.relay_loop.body, ek, bind_tc_ok]
    step as ⟨q, eq⟩
    have eq : q.val = placeOf l.task (f.senders l.task)[k.val] := eq ▸ ej
    step as ⟨d, ed⟩
    have ed : d = cuts.val[placeOf l.task (f.senders l.task)[k.val]] := by simp only [ed, eq]
    refine spec_bind (list_spec hf ok.few hc.route (ed ▸ hmsg) en o fun hl => ?_) fun o1 e1 => ?_
    · have := listed_le ok hm.parted hf hl sub
      have a := (hmsg.1.entry_size hf).1
      have b := sizeOf'_le ok hm' (.inl hl) hi
      rw [← bytes_length, h1, if_pos hl, List.length_append, bytes_length]; omega
    have c1 : bytes o1.val = bytes out.val ++ (if isListed f then ((f.senders l.task).take (k.val + 1)).flatMap fun j => entryOf (m j) n else []) := by
      rw [e1, h1, List.take_succ_eq_append_getElem hk', List.append_assoc, List.flatMap_append]; split <;> simp
    split
    · rename_i hh
      step as ⟨d', ed'⟩
      have ed' : d' = cuts.val[placeOf l.task (f.senders l.task)[k.val]] := by simp only [ed', eq]
      refine spec_bind (hand_spec ok hf hc hg (eh.1 hh) hi (ed' ▸ hmsg) en eq h2 fun j hj => ?_) fun s1 e2 => ?_
      · have := handedBy_le ok hm.parted hf sub j
        have := hb j hj
        rw [List.length_append]; omega
      refine (spec_ok _).2 ⟨_, rfl, hh.symm, c1, e2.congr fun j _ => ?_⟩
      rw [List.take_succ_eq_append_getElem hk', List.append_assoc]
      simp only [handedBy, List.filter_append, List.flatMap_append, List.filter_singleton]
      by_cases x : j ∈ f.targets l.task (f.senders l.task)[k.val] <;> simp [x]
    · rename_i hh
      refine (spec_ok _).2 ⟨_, rfl, by simpa using hh, c1, h2.congr fun j _ => ?_⟩
      simp [handedBy, no_targets (mt eh.2 hh)]
  · rintro it it' ⟨o, s, hs⟩ ek ⟨-, h1, h2⟩
    simp only [wire.relay_loop.body, ek, bind_tc_ok]
    rw [show c'.from.len.val = (f.senders l.task).length by simpa [placesOf] using congrArg List.length hc.senders, List.take_length] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
/-- write_sum appends the sum of the entries. -/
theorem write_sum_spec (ok : RoundOk l) {s M} (hf : l.fields[n]? = some (.sum s M)) (hc : FieldIs l c (.sum s M)) {cuts : Slice wire.Cut}
    (hm : CutsAre l cuts.val m) {nn : Usize} (en : nn.val = n) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 50) :
    wire.write_sum c cuts nn out ⦃ r => bytes r.val = bytes out.val ++ MoulinMajority.pack M (s.map fun j => MoulinMajority.unpack M (entryOf (m j) n)).sum ⦄ := by
  have hw := ok.sound.max
  have few := ok.few
  have hm' := List.mem_of_getElem? hf
  have hn := (List.getElem?_eq_some_iff.1 hf).1
  have s0 : 0 < (partyList l.task).length := by have := ok.sound.olds_pos; simp [partyList]; omega
  obtain ⟨p0, e0⟩ := forall₂_at hc.entry (List.getElem?_eq_getElem s0)
  have e0 := forms_of_shapes e0
  have big : Form.size M ≤ 2 ^ 32 := by simpa [entryShape, shapeSize_inl] using (ok.small _ hm' l.party).2.1
  generalize hz : (s.map fun j => MoulinMajority.unpack M (entryOf (m j) n)).sum = z
  unfold wire.write_sum wire.write_sum_loop
  step as ⟨v, ev⟩
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × Usize) => bytes x.1.val = bytes out.val ++ MoulinMajority.pack (M.take k) z ∧ x.2.val = Form.size (M.take k))
    _ 0#usize v.len _ (by simp) ⟨by simp [MoulinMajority.pack], by simp [Form.size]⟩ ?_ ?_
  · rintro k it it' ⟨o, st⟩ hk ek ⟨h1, h2⟩
    dsimp only at h1 h2
    have hk' : k.val < M.length := by rw [← e0.length_eq, ← ev]; simpa using hk
    obtain ⟨q0, fv⟩ := forall₂_at e0 (List.getElem?_eq_getElem hk')
    have hv := List.getElem?_eq_getElem hk'
    have sl := (pack_slice hv z).2.1
    have lo : o.val.length ≤ 2 ^ 50 + 2 ^ 32 := by rw [← bytes_length, h1, List.length_append, bytes_length, Byte.pack_length]; omega
    simp only [wire.write_sum_loop.body, ek, bind_tc_ok]
    step as ⟨v3, ev3⟩
    step as ⟨vec, evec⟩
    have fv : FormIs vec M[k.val] := by simpa only [evec, ev3] using fv
    generalize M[k.val] = x at hv sl fv
    obtain ⟨b, cnt⟩ := x
    have cb : 44 * cnt ≤ Usize.max := by
      have : cnt ≤ 8 * Form.size [(b, cnt)] := by cases b <;> simp [Form.size, width] <;> omega
      omega
    have go {F : Type} {I : field.Scalar F} {L : Laws I (modulus b)} (S : Side L b) : (do
        let i1 ← 2#usize * nn
        let v4 ← wire.sum I cuts c.from.deref i1 st vec
        pack.Vector.write_values I vec o v4.deref) ⦃ r => bytes r.val = bytes out.val ++ MoulinMajority.pack (M.take (k.val + 1)) z ⦄ := by
      step as ⟨i1, e1⟩
      refine spec_bind (sum_spec S ok hm hf rfl (M := M) (fun _ => rfl) (by rw [deref_val]; exact hc.senders) (by omega) hv h2 fv) fun v4 h4 => ?_
      refine spec_mono (Side.append_spec fv o (s := v4.deref) (by rw [deref_val]; exact h4) cb (by omega)) fun r hr => ?_
      rw [hr, h1, List.take_add_one, hv, Option.toList_some, pack_append, List.append_assoc, ← hz]; rfl
    refine spec_bind fpLaws.modulus fun md emd => ?_
    refine spec_bind (Pₘ := fun r => bytes r.val = bytes out.val ++ MoulinMajority.pack (M.take (k.val + 1)) z) ?_ fun o1 e1 => ?_
    · cases b
      · rw [if_pos (UScalar.eq_of_val_eq (fv.2.2.trans emd.symm))]; exact go side_p
      · rw [if_neg fun x => absurd ((fv.2.2.symm.trans (congrArg UScalar.val x)).trans emd) (show ¬ modulus true = Moulin.P by decide)]; exact go side_q
    refine spec_bind (Bits.form_len_spec fv (by omega)) fun w ew => ?_
    step as ⟨st1, e2⟩
    exact ⟨_, rfl, e1, by rw [e2, h2, ew, List.take_add_one, hv, Option.toList_some, size_append]⟩
  · rintro it it' ⟨o, st⟩ ek ⟨h1, -⟩
    simp only [wire.write_sum_loop.body, ek, bind_tc_ok]
    rw [show v.len.val = M.length by rw [← e0.length_eq, ← ev]; simp, List.take_length] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
end Refine.Moulin.Coordinator
