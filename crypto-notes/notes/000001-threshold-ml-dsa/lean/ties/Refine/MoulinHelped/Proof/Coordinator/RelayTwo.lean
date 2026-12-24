import Refine.MoulinHelped.Proof.Coordinator.KeyingSpec
import Refine.MoulinHelped.Proof.Coordinator.Take
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The relay of round 4 of resharing, whose sums stand in two fields -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) {l : Link G} {j : Party G} {w : Words G} {ms : Messages} {g : group.Group} {A B M : Form}
  {s : List (Party G)} {fields : Slice wire.Field} {cuts : Slice wire.Cut} {z : Party G → Vals}

/-- The form of party j's message, and the sizes of the pieces that the code cuts it to. -/
def sideOf (t : MoulinHelped.Task G) (A B : Form) (j : Party G) : Form := if j ∈ t.parties then A else B
def sizesOf (t : MoulinHelped.Task G) (A B : Form) (j : Party G) : List ℕ := if j ∈ t.parties then [A.size, 0, 0, 0] else [0, 0, B.size, 0]
theorem cut_single {d : Bytes} : (cutBy [(M, 0)] d).isSome ↔ ∃ z, d = MoulinHelped.pack M z := by
  rw [cut_isSome_iff]
  refine ⟨fun ⟨p, e, h⟩ => ?_, fun ⟨z, e⟩ => ⟨[d], by simp, .cons ⟨z, [], by simp [e], rfl⟩ .nil⟩⟩
  cases h with | cons a r =>
  cases r
  obtain ⟨z, rfl⟩ := FitsPiece.pack a
  exact ⟨z, by simpa using e.symm⟩
theorem cut_padded {L : List (Form × ℕ)} (hL : L = [(M, 0), ([], 0), ([], 0)] ∨ L = [([], 0), (M, 0), ([], 0)]) {d : Bytes} :
    (cutBy L d).isSome ↔ ∃ z, d = MoulinHelped.pack M z := by
  have nil {y} (h : FitsPiece ([], 0) y) : y = [] := List.length_eq_zero_iff.1 h.length
  have yes : FitsPiece ([], 0) [] := ⟨0, [], rfl, rfl⟩
  rw [cut_isSome_iff]
  rcases hL with rfl | rfl
  · refine ⟨fun ⟨p, e, h⟩ => ?_, fun ⟨z, e⟩ => ⟨[d, [], []], by simp, .cons ⟨z, [], by simp [e], rfl⟩ (.cons yes (.cons yes .nil))⟩⟩
    cases h with | cons a r => cases r with | cons b r => cases r with | cons c r =>
    cases r
    obtain ⟨z, rfl⟩ := FitsPiece.pack a
    exact ⟨z, by simpa [nil b, nil c] using e.symm⟩
  · refine ⟨fun ⟨p, e, h⟩ => ?_, fun ⟨z, e⟩ => ⟨[[], d, []], by simp, .cons yes (.cons ⟨z, [], by simp [e], rfl⟩ (.cons yes .nil))⟩⟩
    cases h with | cons a r => cases r with | cons b r => cases r with | cons c r =>
    cases r
    obtain ⟨z, rfl⟩ := FitsPiece.pack b
    exact ⟨z, by simpa [nil a, nil c] using e.symm⟩
theorem news_iff (S : Sound l.task) (hj : j ∈ partyList l.task) : j ∈ l.task.receiverList ↔ j ∉ l.task.parties := by
  rw [mem_news]
  exact ⟨fun a b => disjoint_left.1 (disjoint_old_new S.task) b a, fun a => (mem_partiesOf.1 hj).resolve_left a⟩
theorem sum_small {fs} (ok : Fit l fs) (h : Field.sum s M ∈ fs) : M.length ≤ 8 ∧ M.size ≤ 2 ^ 32 := by
  have := ok.small _ h l.party
  exact ⟨by simpa [entryShape] using this.1, by simpa [entryShape, Helped.shapeSize_inl] using this.2.1⟩
/-- A message of the round is cut just when it holds values of its sender's form. -/
theorem message_two (ok : Fit l (twoSums l.task A B)) (hf : List.Forall₂ (FieldIs l) fields.val (twoSums l.task A B)) (hj : j ∈ partyList l.task)
    {i : Usize} (e : i.val = placeOf l.task j) (y : Slice U8) : wire.Cut.message fields i y ⦃ r =>
      if ∃ z, bytes y.val = MoulinHelped.pack (sideOf l.task A B j) z then ∃ c, r = some c ∧ CutIs c (sizesOf l.task A B j) (bytes y.val) else r = none ⦄ := by
  have hw := ok.sound.max
  have apart := news_iff ok.sound hj
  let φ (f : MoulinHelped.Field G) : List (List (Form × ℕ)) := match f with | .sum s M => [if j ∈ s then [(M, 0)] else [], [([], 0)]] | _ => []
  unfold wire.Cut.message wire.Cut.message_loop
  refine spec_bind (index_loop _ (fun n (v : alloc.vec.Vec (alloc.vec.Vec pack.Vector)) =>
    List.Forall₂ (fun (v : alloc.vec.Vec pack.Vector) m => Shaped v.val m ∧ v.val.length ≤ 2 ^ 20) v.val (((twoSums l.task A B).take n).flatMap φ))
    (fun v => List.Forall₂ (fun (v : alloc.vec.Vec pack.Vector) m => Shaped v.val m ∧ v.val.length ≤ 2 ^ 20) v.val ((twoSums l.task A B).flatMap φ))
    0#usize fields.len _ (by simp) .nil ?_ ?_) fun forms h => ?_
  · intro n it it' v hn en h1
    have hn' : n.val < (twoSums l.task A B).length := by simpa [← hf.length_eq] using hn
    obtain ⟨hn2, hc⟩ := Helped.forall₂_at hf (List.getElem?_eq_getElem hn')
    have hm := List.getElem_mem hn'
    have lv : v.val.length ≤ 4 := by
      rw [h1.length_eq]
      have : n.val = 0 ∨ n.val = 1 := by simp [twoSums] at hn'; omega
      rcases this with c | c <;> simp [c, twoSums, φ]
    rw [List.take_succ_eq_append_getElem hn', List.flatMap_append]
    obtain ⟨s, M, ef⟩ : ∃ s M, (twoSums l.task A B)[n.val] = .sum s M := by
      simp only [twoSums, List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with c | c <;> exact ⟨_, _, c⟩
    rw [ef] at hc hm ⊢
    simp only [wire.Cut.message_loop.body, en, bind_tc_ok]
    step as ⟨c, ec⟩
    refine spec_bind (FieldIs.sent_spec ok hm (ec ▸ hc) hj e) fun s' hs => ?_
    step as ⟨v1, e1⟩
    step as ⟨c', ec'⟩
    refine spec_bind (FieldIs.tags_spec ok hm (ec' ▸ hc) hj e) fun k hk => ?_
    step as ⟨o, ho⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (to_vec' _ (fun _ => rfl) _) fun v2 e2 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v1 v2 (by rw [e1, List.length_append, hw]; simp; omega)) fun v3 e3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have e2 : v2.val = [o] := by simpa using e2
    have hs : ShapesAre s'.val (if j ∈ s then M.map .inl else []) := by simpa [Field.senders, routeOf, entryShape] using hs
    rw [e3, e1, List.append_assoc]
    refine List.rel_append h1 (.cons ⟨?_, ?_⟩ (.cons ⟨?_, by simp [e2]⟩ .nil))
    · split_ifs at hs ⊢
      · exact shaped_form (shapes_form.1 hs)
      · rw [List.forall₂_nil_right_iff.1 hs]; exact shaped_nil
    · have := (sum_small ok hm).1
      rw [hs.length_eq]; split <;> simp; omega
    · rw [e2]; refine shaped_octets ?_
      rwa [show k.val = 0 by simpa [isTagged] using hk] at ho
  · intro it it' v en h1
    simp only [wire.Cut.message_loop.body, en, bind_tc_ok]
    rw [show fields.len.val = (twoSums l.task A B).length by simpa using hf.length_eq, List.take_length] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  · have a := (sum_small (s := l.task.partyList) (M := A) ok (by simp [twoSums])).2
    have b := (sum_small (s := l.task.receiverList) (M := B) ok (by simp [twoSums])).2
    have eφ : (twoSums l.task A B).flatMap φ = if j ∈ l.task.parties then [[(A, 0)], [([], 0)], [], [([], 0)]] else [[], [([], 0)], [(B, 0)], [([], 0)]] := by
      by_cases c : j ∈ l.task.parties <;> simp [twoSums, φ, mem_olds, apart, c]
    rw [eφ] at h
    refine spec_mono (of_spec hw forms.deref (by rw [deref_val]; exact h) (by split <;> simp) ?_ y) fun r hr => ?_
    · split <;> simp [sizeOf'] <;> (simp only [Form.size, List.map_nil, List.sum_nil] at *; omega)
    · unfold sideOf sizesOf
      by_cases c : j ∈ l.task.parties <;> simp only [c, if_true, if_false] at hr ⊢
      · have u := cut_padded (M := A) (d := bytes y.val) (.inl rfl)
        split
        · exact (if_pos (u.2 ‹_›)).mp hr
        · exact (if_neg (mt u.1 ‹_›)).mp hr
      · have u := cut_padded (M := B) (d := bytes y.val) (.inr rfl)
        split
        · exact (if_pos (u.2 ‹_›)).mp hr
        · exact (if_neg (mt u.1 ‹_›)).mp hr
/-- Each party of s has, as piece i of its message, the values z of the form M. -/
def SumRows (t : MoulinHelped.Task G) (cuts : List wire.Cut) (s : List (Party G)) (i : ℕ) (M : Form) (z : Party G → Vals) : Prop :=
  ∀ j ∈ s, ∃ hp : placeOf t j < cuts.length, ∀ n : Usize, n.val = i → cuts[placeOf t j].at n ⦃ r => bytes r.val = MoulinHelped.pack M (z j) ⦄
theorem sum_rows {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)} (S : Side L b)
    (hw : Usize.max = 2 ^ 64 - 1) {i start : Usize} (hc : SumRows l.task cuts.val s i.val M z) (big : M.size ≤ 2 ^ 32)
    {places : Slice Usize} (e : nats places.val = placesOf l.task s) {v cnt : ℕ}
    (hv : M[v]? = some (b, cnt)) (hs : start.val = Form.size (M.take v)) {vec : pack.Vector} (hvec : FormIs vec (b, cnt)) :
    wire.sum I cuts places i start vec ⦃ r => HoldsIn L b r.val cnt (skip (Form.span (M.take v)) (s.map fun j => MoulinHelped.unpack M (MoulinHelped.pack M (z j))).sum) ⦄ := by
  have len : places.val.length = s.length := by simpa [placesOf] using congrArg List.length e
  unfold wire.sum wire.sum_loop
  refine spec_bind L.zero fun o ⟨g0, e0⟩ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ o vec.count (L.clone o)) fun s0 h0 => ?_
  refine index_loop _ (fun k (u : alloc.vec.Vec F) => HoldsIn L b u.val cnt
    (skip (Form.span (M.take v)) ((s.take k).map fun j => MoulinHelped.unpack M (MoulinHelped.pack M (z j))).sum)) _ 0#usize places.len _ (by simp) ?_ ?_ ?_
  · refine holdsIn_iff.2 ⟨fun x hx => ?_, ?_⟩
    · rw [h0.1] at hx; rw [List.eq_of_mem_replicate hx]; exact g0
    · rw [h0.1, hvec.1, List.map_replicate, e0]
      refine List.ext_getElem (by simp) fun i _ _ => by simp [half_skip]
  · intro k it it' u hk en hs'
    obtain ⟨hk', ek⟩ := place_at e (by simpa using hk)
    obtain ⟨hp, hmsg⟩ := hc _ (List.getElem_mem hk')
    have sl := pack_slice hv (z s[k.val])
    simp only [wire.sum_loop.body, en, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step as ⟨p, ep⟩
    step as ⟨c, ec⟩
    have ec' : c = cuts.val[placeOf l.task s[k.val]] := by simp only [ec, ep, ek]
    refine spec_bind (ec' ▸ hmsg i rfl) fun y hy => ?_
    have ly : y.val.length = Form.size M := by rw [← bytes_length, hy, Byte.pack_length]
    refine spec_bind (show pack.Vector.len vec ⦃ r => r.val = Form.size [(b, cnt)] ⦄ from Bits.form_len_spec hvec (by omega)) fun w hw' => ?_
    step as ⟨w1, e1⟩
    step as ⟨y1, ey1, ey2⟩
    have by1 : bytes y1.val = MoulinHelped.pack [(b, cnt)] (skip (Form.span (M.take v)) (z s[k.val])) := by
      rw [ey1, List.slice, bytes_take, bytes_drop, hy, hs, show w1.val - Form.size (M.take v) = Form.size [(b, cnt)] by omega, sl.1]
    refine spec_bind (add_spec S hw (sums := u.slice) hs' y1 (by rw [← bytes_length, by1, Byte.pack_length])
      (by rw [← bytes_length, by1, Byte.pack_length]; omega)) fun s3 h3 => ?_
    refine (spec_ok _).2 ⟨_, rfl, h3.congr fun k' hk'' => ?_⟩
    rw [List.take_succ_eq_append_getElem hk', List.map_append, List.sum_append, skip_sum, Pi.add_apply, Pi.add_apply, map_add, map_add, by1,
      half_slice hv _ hk'', List.map_singleton, List.sum_singleton]
  · intro it it' u en hs'
    simp only [wire.sum_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show places.len.val = s.length by simpa using len, List.take_length] at hs'
theorem write_rows (S : Sound l.task) {c : wire.Field} (hc : FieldIs l c (.sum s M)) (big : M.size ≤ 2 ^ 32) {nn : Usize} (few : nn.val ≤ 8)
    (hm : SumRows l.task cuts.val s (2 * nn.val) M z) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 50) :
    wire.write_sum c cuts nn out ⦃ r => bytes r.val = bytes out.val ++ MoulinHelped.pack M (s.map fun j => MoulinHelped.unpack M (MoulinHelped.pack M (z j))).sum ⦄ := by
  have hw := S.max
  obtain ⟨_, -, p0, e0⟩ := hc.entry_zero S
  have e0 := shapes_form.1 e0
  generalize hz : (s.map fun j => MoulinHelped.unpack M (MoulinHelped.pack M (z j))).sum = y
  unfold wire.write_sum wire.write_sum_loop
  step as ⟨v, ev⟩
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × Usize) => bytes x.1.val = bytes out.val ++ MoulinHelped.pack (M.take k) y ∧ x.2.val = Form.size (M.take k))
    _ 0#usize v.len _ (by simp) ⟨by simp [MoulinHelped.pack], by simp [Form.size]⟩ ?_ ?_
  · rintro k it it' ⟨o, st⟩ hk ek ⟨h1, h2⟩
    dsimp only at h1 h2
    have hk' : k.val < M.length := by rw [← e0.length_eq, ← ev]; simpa using hk
    obtain ⟨q0, fv⟩ := Helped.forall₂_at e0 (List.getElem?_eq_getElem hk')
    have hv := List.getElem?_eq_getElem hk'
    have sl := (pack_slice hv y).2.1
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
        pack.Vector.write_values I vec o v4.deref) ⦃ r => bytes r.val = bytes out.val ++ MoulinHelped.pack (M.take (k.val + 1)) y ⦄ := by
      step as ⟨i1, e1⟩
      refine spec_bind (sum_rows S hw (e1 ▸ hm) big (by rw [deref_val]; exact hc.senders) hv h2 fv) fun v4 h4 => ?_
      refine spec_mono (Side.append_spec fv o (s := v4.deref) (by rw [deref_val]; exact h4) cb (by omega)) fun r hr => ?_
      rw [hr, h1, List.take_add_one, hv, Option.toList_some, pack_append, List.append_assoc, ← hz]
    refine spec_bind fpLaws.modulus fun md emd => ?_
    refine spec_bind (Pₘ := fun r => bytes r.val = bytes out.val ++ MoulinHelped.pack (M.take (k.val + 1)) y) ?_ fun o1 e1 => ?_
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
/-- A sum lists nothing and hands nothing on. -/
theorem relay_quiet {c : wire.Field} (hc : FieldIs l c (.sum s M)) {i} (hm : SumRows l.task cuts.val s i M z) (nn : Usize)
    (out : alloc.vec.Vec U8) (ps : Slice (alloc.vec.Vec U8)) : wire.relay c g cuts nn out ps ⦃ r => r = (out, ps) ⦄ := by
  have hr : c.route = .Sum := hc.route
  unfold wire.relay
  refine spec_bind hc.tagged_spec fun b eb => ?_
  obtain rfl : b = false := eb
  simp only [Bool.false_eq_true, if_false, route_eq, hr, reduceCtorEq, decide_false, bind_tc_ok, uncurry_apply_pair]
  unfold wire.relay_loop
  refine index_loop _ (fun _ (u : alloc.vec.Vec U8 × Slice (alloc.vec.Vec U8) × Bool) => u = (out, ps, false)) _ 0#usize c.from.len _ (by simp) rfl ?_ ?_
  · rintro k it it' _ hk ek rfl
    obtain ⟨hk', ej⟩ := place_at hc.senders (by simpa using hk)
    obtain ⟨hp, -⟩ := hm _ (List.getElem_mem hk')
    simp only [wire.relay_loop.body, ek, bind_tc_ok]
    step as ⟨q, eq⟩
    have eq : q.val = placeOf l.task s[k.val] := eq ▸ ej
    step as ⟨d, ed⟩
    simp [wire.list, route_eq]
  · rintro it it' _ ek rfl
    simp only [wire.relay_loop.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
/-- The reply to the two sums. -/
theorem reply_two (ok : Fit l (twoSums l.task A B)) (hf : List.Forall₂ (FieldIs l) fields.val (twoSums l.task A B)) (hg : GroupIs g l.task)
    (h0 : SumRows l.task cuts.val l.task.partyList 0 A z) (h1 : SumRows l.task cuts.val l.task.receiverList 2 B z) (words pieces) :
    wire.reply fields g cuts words pieces ⦃ r => bytes r.common.val = MoulinHelped.pack A (l.task.partyList.map fun j => MoulinHelped.unpack A (MoulinHelped.pack A (z j))).sum ++
      MoulinHelped.pack B (l.task.receiverList.map fun j => MoulinHelped.unpack B (MoulinHelped.pack B (z j))).sum ∧ r.private.val.map (bytes ·.val) = (partyList l.task).map fun _ => [] ⦄ := by
  have a := (sum_small (s := l.task.partyList) (M := A) ok (by simp [twoSums])).2
  have b := (sum_small (s := l.task.receiverList) (M := B) ok (by simp [twoSums])).2
  let φ (f : MoulinHelped.Field G) : Bytes := match f with | .sum s M => MoulinHelped.pack M (s.map fun j => MoulinHelped.unpack M (MoulinHelped.pack M (z j))).sum | _ => []
  unfold wire.reply wire.reply_loop0
  refine spec_bind hg.size_spec fun sz esz => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ sz (vec_clone _)) fun p0 e0 => ?_
  refine spec_bind (index_loop _ (fun k (u : alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8) × Usize) =>
      bytes u.1.val = ((twoSums l.task A B).take k).flatMap φ ∧ u.2.1 = p0)
    (fun r => bytes r.1.val = (twoSums l.task A B).flatMap φ ∧ r.2 = p0) 0#usize fields.len _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) fun ⟨x, y⟩ h => ?_
  · rintro k it it' ⟨o, ps, wd⟩ hk ek ⟨e1, rfl⟩
    dsimp only at e1
    have hk' : k.val < (twoSums l.task A B).length := by simpa [← hf.length_eq] using hk
    obtain ⟨q, hc⟩ := Helped.forall₂_at hf (List.getElem?_eq_getElem hk')
    obtain ⟨s, M, ef, hm, big, lo⟩ : ∃ s M, (twoSums l.task A B)[k.val] = .sum s M ∧ SumRows l.task cuts.val s (2 * k.val) M z ∧ M.size ≤ 2 ^ 32 ∧
        o.val.length ≤ 2 ^ 50 := by
      rw [← bytes_length, e1]
      have : k.val = 0 ∨ k.val = 1 := by simp [twoSums] at hk'; omega
      rcases this with c | c <;> simp only [c]
      · exact ⟨_, _, rfl, h0, a, by simp⟩
      · refine ⟨_, _, rfl, h1, b, ?_⟩
        simp only [twoSums, φ, List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [Byte.pack_length]; omega
    rw [List.take_succ_eq_append_getElem hk', List.flatMap_append, ef, ← e1]
    rw [ef] at hc
    simp only [wire.reply_loop0.body, ek, bind_tc_ok]
    step as ⟨c, ec⟩
    subst ec
    simp only [route_eq, bind_tc_ok, hc.route, routeOf, decide_true, if_true, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (write_rows ok.sound hc big (by simp [twoSums] at hk'; omega) hm o lo) fun o1 e2 => ?_
    refine spec_bind (relay_quiet hc hm k o1 _) fun r er => ?_
    subst er
    exact (spec_ok _).2 ⟨_, rfl, by simpa [φ] using e2, rfl⟩
  · rintro it it' ⟨o, ps, wd⟩ ek ⟨e1, e2⟩
    simp only [wire.reply_loop0.body, ek, bind_tc_ok]
    rw [show fields.len.val = (twoSums l.task A B).length by simpa using hf.length_eq, List.take_length] at e1
    exact (spec_ok _).2 ⟨_, rfl, e1, e2⟩
  · obtain ⟨e1, rfl⟩ := h
    refine (spec_ok _).2 ⟨by simpa [twoSums, φ] using e1, ?_⟩
    simp only [e0.1, esz, List.map_replicate]
    exact (List.map_const' ..).symm
theorem sends_two (hf : List.Forall₂ (FieldIs l) fields.val (twoSums l.task A B)) (hj : j ∈ partyList l.task) {p : Usize}
    (e : p.val = placeOf l.task j) (b : Bool) : coordinator.take_loop0_loop0 ⟨0#usize, fields.len⟩ fields p b ⦃ r => r = true ⦄ := by
  unfold coordinator.take_loop0_loop0
  refine index_loop _ (fun k (r : Bool) => r = true ↔ b = true ∨ ∃ f ∈ (twoSums l.task A B).take k, j ∈ f.senders l.task) _ 0#usize fields.len _
    (by simp) (by simp) ?_ ?_
  · intro k it it' r hk ek hr
    have hk' : k.val < (twoSums l.task A B).length := by simpa [← hf.length_eq] using hk
    obtain ⟨q, hc⟩ := Helped.forall₂_at hf (List.getElem?_eq_getElem hk')
    simp only [coordinator.take_loop0_loop0.body, ek, bind_tc_ok, List.take_succ_eq_append_getElem hk', List.mem_append, List.mem_singleton,
      or_and_right, exists_or, exists_eq_left, ← or_assoc, ← hr]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
    · step as ⟨c, ec⟩
      refine spec_bind (has_spec _ p) fun r1 e1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [e1, deref_val, ec, hc.senders, e, placeOf_mem hj]; simp_all
  · intro it it' r ek hr
    simp only [coordinator.take_loop0_loop0.body, ek, bind_tc_ok]
    rw [show fields.len.val = (twoSums l.task A B).length by simpa using hf.length_eq, List.take_length] at hr
    refine (spec_ok _).2 ⟨_, rfl, hr.2 (.inr ?_)⟩
    rcases List.mem_append.1 hj with c | c
    exacts [⟨.sum l.task.partyList A, by simp [twoSums], c⟩, ⟨.sum l.task.receiverList B, by simp [twoSums], c⟩]
/-- Party j's message came, with values of its form. -/
def Came (t : MoulinHelped.Task G) (A B : Form) (w : Words G) (j : Party G) : Prop := w j ≠ none ∧ ∃ z, (w j).getD [] = MoulinHelped.pack (sideOf t A B j) z
theorem take_two (ok : Fit l (twoSums l.task A B)) (hf : List.Forall₂ (FieldIs l) fields.val (twoSums l.task A B)) (hg : GroupIs g l.task)
    {set : Slice U8} (hs : set.val = []) (h : Hears l.task ms w) : coordinator.take fields g set ms ⦃ r =>
      if ∀ j ∈ partyList l.task, Came l.task A B w j then ∃ cuts, r = .Ok cuts ∧
        List.Forall₂ (fun c j => CutIs c (sizesOf l.task A B j) ((w j).getD [])) cuts.val (partyList l.task) else ∃ e, r = .Err e ⦄ := by
  have hw := ok.sound.max
  have sz := ok.sound.size_le
  let P (L : List (Party G)) (u : select.Findings × alloc.vec.Vec wire.Cut) := u.1.silent.val.length ≤ L.length ∧
    u.1.disputes.val.length = 0 ∧ u.1.cheaters.val.length ≤ L.length ∧
    List.Forall₂ (fun c j => CutIs c (sizesOf l.task A B j) ((w j).getD [])) u.2.val (L.filter (Came l.task A B w ·))
  unfold coordinator.take coordinator.take_loop0
  rw [findings_default, bind_tc_ok]
  refine spec_bind hg.size_spec fun n en => ?_
  refine spec_bind (index_loop _ (fun k u => P ((partyList l.task).take k) u) (P (partyList l.task)) 0#usize n _ (by simp)
    ⟨le_rfl, rfl, le_rfl, .nil⟩ ?_ ?_) fun ⟨f, cuts⟩ ⟨_, _, _, hc⟩ => ?_
  · rintro k it it' ⟨f, cuts⟩ hk ek ⟨l1, l2, l3, hc⟩
    dsimp only at l1 l2 l3 hc
    have hk' : k.val < (partyList l.task).length := en ▸ hk
    have hj := List.getElem_mem hk'
    have ek' := (ok.sound.placeOf_at hk').symm
    rw [List.take_succ_eq_append_getElem hk']
    have tk : ((partyList l.task).take k.val).length ≤ 256 := by simp; omega
    generalize (partyList l.task)[k.val] = j at hj ek'
    generalize (partyList l.task).take k.val = L at l1 l3 hc tk
    have l4 : cuts.val.length ≤ 256 := by rw [hc.length_eq]; exact (List.length_filter_le ..).trans tk
    simp only [coordinator.take_loop0.body, ek, bind_tc_ok]
    refine spec_bind (heard_spec h hj ek') fun ⟨v, came⟩ ⟨ev, ec⟩ => ?_
    dsimp only at ev ec
    simp only [core.slice.Slice.is_empty, bind_tc_ok]
    refine spec_bind (sends_two hf hj ek' _) fun sends es => ?_
    subst es
    rw [if_pos rfl]
    split
    · have cm : w j ≠ none := by cases e : w j <;> simp_all
      refine spec_bind (hg.point_party hj ek') fun o eo => ?_
      refine spec_bind (complaint_spec (S := []) ok.sound (.inr ⟨hs, rfl⟩) hj eo v.deref f (by omega)) fun ⟨b, f1⟩ ⟨e0, e1, e2⟩ => ?_
      dsimp only at e0 e1 e2
      obtain rfl : b = false := by simpa [complainedOf] using e0
      have d1 : f1.disputes.val.length = 0 := by
        have := congrArg List.length e2; simpa [pairNums, disputeOf, complainedOf, l2] using this
      have s1 : f1.silent = f.silent := by rw [e1]
      have c1 : f1.cheaters = f.cheaters := by rw [e1]
      rw [uncurry_apply_pair, if_neg (by simp)]
      refine spec_bind (message_two ok hf hj ek' v.deref) fun o1 e3 => ?_
      rw [deref_val, ev] at e3
      split_ifs at e3 with x
      · obtain ⟨c, rfl, hc'⟩ := e3
        refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 ev2 => (spec_ok _).2 ⟨_, rfl, by simp [s1]; omega, d1, by simp [c1]; omega, ?_⟩
        rw [ev2, List.filter_append, List.filter_cons_of_pos (by simpa [Came, cm] using x)]
        exact List.rel_append hc (.cons hc' .nil)
      · subst e3
        refine spec_bind (hg.point_party hj ek') fun o2 eo2 => ?_
        refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [c1]; omega)) fun v2 ev2 =>
          (spec_ok _).2 ⟨_, rfl, by simp [s1]; omega, d1, by simp [ev2, c1, l3], ?_⟩
        rw [List.filter_append, List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact fun u => x u.2)]
        simpa using hc
    · have cm : w j = none := by cases e : w j <;> simp_all
      refine spec_bind (hg.point_party hj ek') fun o eo => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 ev2 => (spec_ok _).2 ⟨_, rfl, by simp [ev2, l1], l2, by simp; omega, ?_⟩
      rw [List.filter_append, List.filter_cons_of_neg (by simp [Came, cm])]
      simpa using hc
  · rintro it it' ⟨f, cuts⟩ ek hs'
    simp only [coordinator.take_loop0.body, ek, bind_tc_ok]
    rw [en, List.take_length] at hs'
    exact (spec_ok _).2 ⟨_, rfl, hs'⟩
  · rw [uncurry_apply_pair]
    refine spec_bind hg.size_spec fun n' en' => ?_
    have all : cuts.val.length = (partyList l.task).length ↔ ∀ j ∈ partyList l.task, Came l.task A B w j := by
      rw [hc.length_eq, List.length_filter_eq_length_iff]; simp
    split
    · have e := all.1 (by rw [← en', ← ‹_ = n'›]; simp)
      refine (spec_ok _).2 ?_
      rw [if_pos e]
      exact ⟨_, rfl, by rwa [List.filter_eq_self.2 fun j hj => by simpa using e j hj] at hc⟩
    · refine (spec_ok _).2 ?_
      rw [if_neg fun x => ‹¬ _› (UScalar.eq_of_val_eq (by simp [all.2 x, en']))]
      exact ⟨_, rfl⟩
section
variable {cs : List wire.Field} (h : TwoSums l cs)
include h
theorem TwoSums.form (hj : j ∈ partyList l.task) :
    formK l j (.sum (partyList l.task) (heldSum ++ testSum)) = [(sideOf l.task heldSum testSum j, 0)] := by
  rw [formK, if_pos ⟨h.new, hj⟩]; rfl
theorem TwoSums.parts (hj : j ∈ partyList l.task) {d : Bytes} :
    partsK l j d = if ∃ z, d = MoulinHelped.pack (sideOf l.task heldSum testSum j) z then some [(.sum (partyList l.task) (heldSum ++ testSum), [d])] else none := by
  split
  · rename_i c
    obtain ⟨z, e⟩ := c
    have : cutBy [(sideOf l.task heldSum testSum j, 0)] d = some [d] := cutBy_iff.2 ⟨by simp, .cons ⟨z, [], by simp [e], rfl⟩ .nil⟩
    simp only [partsK, h.one, List.flatMap_cons, List.flatMap_nil, List.append_nil, h.form hj, this]
    simp only [Option.map_some, List.foldl_cons, List.foldl_nil, h.form hj]; rfl
  · rw [partsK, h.one, List.flatMap_cons, List.flatMap_nil, List.append_nil, h.form hj, Option.not_isSome_iff_eq_none.1 (mt cut_single.1 ‹_›)]
    rfl
theorem TwoSums.missing : RelayMissing l w ↔ ¬ ∀ j ∈ partyList l.task, Came l.task heldSum testSum w j := by
  rw [RelayMissing]
  simp only [not_forall, exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [h.parts hj, h.one, Came, not_and_or, not_not]
  refine or_congr (and_iff_left ⟨_, List.mem_singleton_self _, hj⟩) ?_
  split <;> simp [*]
end
/-- The relay forms the model's reply to round 4 of resharing. -/
theorem relay_two {ch : channel.Channel} (h2 : TwoSums l ch.fields.val) (hg : GroupIs ch.group l.task) (h : Hears l.task ms w) :
    coordinator.Keying.relay ch ms ⦃ r => match relayRound X l w with
      | .missing => r = .Err .Missing | .misfit => r = .Err .Inconsistent
      | .reply v _ _ _ => ∃ out, r = .Ok out ∧ ReplyIs l.task out v ∧ out.common.val.length < 2 ^ 32 ⦄ := by
  have S := hg.sound
  have ok : Fit l (twoSums l.task heldSum testSum) := fit_two S (by simp [Slim]) (by simp [Slim])
  have hf : List.Forall₂ (FieldIs l) (alloc.vec.Vec.deref ch.fields).val (twoSums l.task heldSum testSum) := by rw [deref_val]; exact h2.fields
  unfold coordinator.Keying.relay
  rw [show channel.Channel.impl.fields ch = Result.ok (alloc.vec.Vec.deref ch.fields) from rfl, bind_tc_ok]
  erw [bind_tc_ok]
  refine spec_bind (take_two ok hf hg (set := Array.to_slice (Std.Array.empty U8)) rfl h) fun r hr => ?_
  by_cases c1 : RelayMissing l w
  · rw [relay_missing X c1]; rw [if_neg (h2.missing.1 c1)] at hr; obtain ⟨e, rfl⟩ := hr; exact (spec_ok _).2 rfl
  have all := not_not.1 (mt h2.missing.2 c1)
  rw [if_pos all] at hr
  obtain ⟨cuts, rfl, hc⟩ := hr
  obtain ⟨l0, f0⟩ := Helped.forall₂_at hf (i := 0) rfl
  dsimp only
  refine spec_bind (Slice.index_usize_spec _ 0#usize (by simpa using l0)) fun f ef => ?_
  have fr : f.route = .Sum := by rw [ef]; exact f0.route
  obtain ⟨l', c, lst, e⟩ := relay_reply X c1 (fun u => by have := u.1; rw [h2.one] at this; simp at this)
  rw [e]
  simp only [coordinator.spread_fits, route_eq, fr, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, moulin_majority.require, if_true,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.lift]
  choose! z hz using fun j hj => (all j hj).2
  have at' (j) (hj : j ∈ partyList l.task) : ∃ hp : placeOf l.task j < cuts.val.length,
      CutIs cuts.val[placeOf l.task j] (sizesOf l.task heldSum testSum j) (MoulinHelped.pack (sideOf l.task heldSum testSum j) (z j)) := by
    have hp := placeOf_lt hj
    obtain ⟨a, b⟩ := Helped.forall₂_at hc (List.getElem?_eq_getElem hp)
    rw [show (partyList l.task)[placeOf l.task j] = j from List.getElem_idxOf hp, hz j hj] at b
    exact ⟨a, b⟩
  have r0 : SumRows l.task cuts.val l.task.partyList 0 heldSum z := fun j hj => by
    obtain ⟨a, b⟩ := at' j (List.mem_append_left _ hj)
    simp only [sizesOf, sideOf, if_pos (mem_olds.1 hj)] at b
    refine ⟨a, fun n en => spec_mono (b.at_spec (by simp [en])) fun r hr => ?_⟩
    rw [hr, en, sliceAt, ← Byte.pack_length heldSum (z j)]; simp
  have r1 : SumRows l.task cuts.val l.task.receiverList 2 testSum z := fun j hj => by
    have hj' : j ∈ partyList l.task := List.mem_append_right _ hj
    obtain ⟨a, b⟩ := at' j hj'
    simp only [sizesOf, sideOf, if_neg ((news_iff S hj').1 hj)] at b
    refine ⟨a, fun n en => spec_mono (b.at_spec (by simp [en])) fun r hr => ?_⟩
    rw [hr, en, sliceAt, ← Byte.pack_length testSum (z j)]; simp
  refine spec_bind (reply_two (z := z) ok hf hg (by rwa [deref_val]) (by rwa [deref_val]) _ _) fun out ⟨o1, o2⟩ => (spec_ok _).2 ⟨out, rfl, ⟨?_, ?_⟩, ?_⟩
  · rw [o1, (formed_two h2 _).1, handCommon]
    have part (j) (hj : j ∈ partyList l.task) : ((relayParts l w j)[0]?.elim [] (·.2)).headD [] = MoulinHelped.pack (sideOf l.task heldSum testSum j) (z j) := by
      rw [relayParts, h2.parts hj, if_pos (all j hj).2, hz j hj]; rfl
    have f1 : (partyList l.task).filter (· ∈ l.task.parties) = l.task.partyList := by
      rw [partyList, List.filter_append, List.filter_eq_self.2 fun j hj => by simpa using mem_olds.1 hj,
        List.filter_eq_nil_iff.2 fun j hj => by simpa using (news_iff S (List.mem_append_right _ hj)).1 hj, List.append_nil]
    have f2 : (partyList l.task).filter (· ∉ l.task.parties) = l.task.receiverList := by
      rw [partyList, List.filter_append, List.filter_eq_nil_iff.2 fun j hj => by simpa using mem_olds.1 hj,
        List.filter_eq_self.2 fun j hj => by simpa using (news_iff S (List.mem_append_right _ hj)).1 hj, List.nil_append]
    rw [f1, f2, show (heldSum ++ testSum).take 2 = heldSum from rfl, show (heldSum ++ testSum).drop 2 = testSum from rfl]
    rw [List.map_congr_left (l := l.task.partyList) fun j hj => show MoulinHelped.unpack heldSum (MoulinHelped.pack heldSum (z j)) = MoulinHelped.unpack heldSum (((relayParts l w j)[0]?.elim [] (·.2)).headD []) by
        rw [part j (List.mem_append_left _ hj), sideOf, if_pos (mem_olds.1 hj)],
      List.map_congr_left (l := l.task.receiverList) fun j hj => show MoulinHelped.unpack testSum (MoulinHelped.pack testSum (z j)) = MoulinHelped.unpack testSum (((relayParts l w j)[0]?.elim [] (·.2)).headD []) by
        rw [part j (List.mem_append_right _ hj), sideOf, if_neg ((news_iff S (List.mem_append_right _ hj)).1 hj)]]
  · rw [funext (formed_two h2 (relayParts l w)).2]; exact o2
  · rw [← bytes_length, o1, List.length_append, Byte.pack_length, Byte.pack_length]; decide
end Refine.Helped.Coordinator
