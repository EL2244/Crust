import Refine.MoulinMajority.Proof.Coordinator.Parts
open MoulinMajority
/-! # Sums of entries -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {l : Link G} {m : Party G → ByteBlame.Parts G} {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)}

theorem size_append (a c : Form) : Form.size (a ++ c) = Form.size a + Form.size c := by simp [Form.size]
theorem span_append (a c : Form) : Form.span (a ++ c) = Form.span a + Form.span c := by simp [Form.span]
theorem skip_add (a c : ℕ × ℕ) (z : Vals) : skip c (skip a z) = skip (a + c) z := by
  funext k; simp [skip, Nat.add_assoc]
theorem pack_append : ∀ (a c : Form) (z : Vals), MoulinMajority.pack (a ++ c) z = MoulinMajority.pack a z ++ MoulinMajority.pack c (skip (Form.span a) z)
  | [], c, z => by
    simp only [List.nil_append, MoulinMajority.pack]; congr 1; funext k; simp [skip, Form.span]
  | x :: a, c, z => by
    rw [List.cons_append, MoulinMajority.pack, MoulinMajority.pack, pack_append a c, List.append_assoc, skip_add, Byte.span_cons]
theorem form_split {M : Form} {v : ℕ} {x} (hv : M[v]? = some x) : M = M.take v ++ x :: M.drop (v + 1) := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
/-- Vector v of a row of values lies at its place. -/
theorem pack_slice {M : Form} {v : ℕ} {x} (hv : M[v]? = some x) (z : Vals) :
    ((MoulinMajority.pack M z).drop (Form.size (M.take v))).take (Form.size [x]) = MoulinMajority.pack [x] (skip (Form.span (M.take v)) z) ∧
      Form.size (M.take v) + Form.size [x] ≤ Form.size M ∧ Form.span (M.take v) + span x ≤ Form.span M := by
  have e := form_split hv
  refine ⟨?_, ?_, ?_⟩
  · rw [show MoulinMajority.pack M z = _ from (congrArg (MoulinMajority.pack · z) e).trans (pack_append ..), show x :: M.drop (v + 1) = [x] ++ M.drop (v + 1) from rfl,
      pack_append, List.drop_left' (Byte.pack_length _ _), List.take_left' (Byte.pack_length _ _)]
  · conv_rhs => rw [e, size_append, Byte.size_cons]
    omega
  · conv_rhs => rw [e, span_append, Byte.span_cons]
    exact ⟨by simp, by simp⟩
theorem half_slice {M : Form} {v cnt : ℕ} (hv : M[v]? = some (b, cnt)) (z : Vals) {k : ℕ} (hk : k < cnt) :
    half b (MoulinMajority.unpack [(b, cnt)] (MoulinMajority.pack [(b, cnt)] (skip (Form.span (M.take v)) z)) k) = half b (skip (Form.span (M.take v)) (MoulinMajority.unpack M (MoulinMajority.pack M z)) k) := by
  have h := (pack_slice hv z).2.2
  rw [Byte.unpack_pack, Byte.unpack_pack]
  simp only [half_cut, half_skip]
  have h1 : k < if b = true then (Form.span [(b, cnt)]).2 else (Form.span [(b, cnt)]).1 := by cases b <;> simpa [Form.span, span] using hk
  have h2 : ((if b = true then (Form.span (M.take v)).2 else (Form.span (M.take v)).1) + k) < if b = true then (Form.span M).2 else (Form.span M).1 := by
    cases b <;> simp [span, Prod.le_def] at h ⊢ <;> omega
  rw [if_pos h1, if_pos h2]
theorem holdsIn_set {s : List F} {n : ℕ} {f : ℕ → ZMod (modulus b)} (h : Goods L s ∧ s.map L.val = (List.range n).map f) {k : ℕ} {a : F}
    (ha : L.good a) : Goods L (s.set k a) ∧ (s.set k a).map L.val = (List.range n).map (Function.update f k (L.val a)) := by
  refine ⟨fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h.1 x) (· ▸ ha), ?_⟩
  rw [List.map_set, h.2]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_set, Function.update_apply, eq_comm]
theorem holds_at {s : List F} {n : ℕ} {f : ℕ → ZMod (modulus b)} (h : Goods L s ∧ s.map L.val = (List.range n).map f) {k : ℕ}
    (hk : k < s.length) : L.good s[k] ∧ L.val s[k] = f k := by
  refine ⟨h.1 _ (List.getElem_mem _), ?_⟩
  have := congrArg (·[k]?) h.2
  have l : s.length = n := by simpa using congrArg List.length h.2
  simpa [hk, l ▸ hk] using this
theorem add_spec (S : Side L b) (hw : Usize.max = 2 ^ 64 - 1) {sums : Slice F} {n : ℕ} {z : Vals} (h : HoldsIn L b sums.val n z) (y : Slice U8)
    (hy : y.val.length = Form.size [(b, n)]) (hs : y.val.length ≤ 2 ^ 40) :
    wire.add I sums y ⦃ r => HoldsIn L b r.val n (z + MoulinMajority.unpack [(b, n)] (bytes y.val)) ⦄ := by
  unfold wire.add wire.add_loop
  refine spec_bind (S.read_spec y hy (by omega)) fun v hv => ?_
  have l1 := h.length
  have l2 := hv.length
  rw [holdsIn_iff] at h hv
  refine index_loop _ (fun i (s : Slice F) => Goods L s.val ∧ s.val.map L.val = (List.range n).map fun k =>
    half b (z k) + if k < i then half b (MoulinMajority.unpack [(b, n)] (bytes y.val) k) else 0) _ 0#usize sums.len _ (by simp) (by simpa using h) ?_ ?_
  · intro k it it' s hk e hs
    have l3 : s.val.length = n := by simpa using congrArg List.length hs.2
    have hk' : k.val < n := by simpa [l1] using hk
    simp only [wire.add_loop.body, e, bind_tc_ok]
    step as ⟨t, et⟩
    step as ⟨t1, et1⟩
    have a1 := holds_at hs (l3 ▸ hk')
    have a2 := holds_at hv (l2 ▸ hk')
    refine spec_bind (L.add t t1 (et ▸ a1.1) (et1 ▸ a2.1)) fun t2 ⟨g2, e2⟩ => ?_
    step as ⟨s', es⟩
    refine ⟨_, rfl, ?_⟩
    have := holdsIn_set (k := k.val) hs g2
    rw [show s'.val = s.val.set k.val t2 by simp [es]]
    refine ⟨this.1, this.2.trans (List.map_congr_left fun i _ => ?_)⟩
    rw [Function.update_apply, e2, et, et1, a1.2, a2.2]
    split_ifs <;> first | omega | simp_all
  · intro it it' s e hs
    simp only [wire.add_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, holdsIn_iff.2 ⟨hs.1, hs.2.trans (List.map_congr_left fun k hk => ?_)⟩⟩
    rw [if_pos (by simpa [l1] using hk), Pi.add_apply, map_add]
theorem skip_sum (a : ℕ × ℕ) (x y : Vals) : skip a (x + y) = skip a x + skip a y := rfl
theorem shapeSize_inl (M : Form) : shapeSize (M.map .inl) = Form.size M := by simp [shapeSize, Form.size, Function.comp_def]
theorem place_at {t : MoulinMajority.Task G} {ps : List Usize} {ls : List (Party G)} (e : nats ps = placesOf t ls) {i : ℕ} (hi : i < ps.length) :
    ∃ h : i < ls.length, ps[i].val = placeOf t ls[i] := by
  have l : ps.length = ls.length := by simpa [placesOf] using congrArg List.length e
  refine ⟨l ▸ hi, ?_⟩
  have := congrArg (·[i]?) e
  simpa [placesOf, nats, hi, l ▸ hi] using this
/-- The sum over the senders of vector number v in field n, whose form is M. -/
theorem sum_spec (S : Side L b) (ok : RoundOk l) {cuts : Slice wire.Cut} (hc : CutsAre l cuts.val m) {n : ℕ} {f : MoulinMajority.Field G}
    (hf : l.fields[n]? = some f) (hv' : isValued f) {M : Form} (hM : ∀ j, valueForm l.task j f = M)
    {places : Slice Usize} (e : nats places.val = placesOf l.task (f.senders l.task)) {i start : Usize} (hi : i.val = 2 * n) {v cnt : ℕ}
    (hv : M[v]? = some (b, cnt)) (hs : start.val = Form.size (M.take v)) {vec : pack.Vector} (hvec : FormIs vec (b, cnt)) :
    wire.sum I cuts places i start vec ⦃ r => HoldsIn L b r.val cnt
      (skip (Form.span (M.take v)) ((f.senders l.task).map fun j => MoulinMajority.unpack M (entryOf (m j) n)).sum) ⦄ := by
  have hw := ok.sound.max
  have hm := List.mem_of_getElem? hf
  have hn := (List.getElem?_eq_some_iff.1 hf).1
  have big : Form.size M ≤ 2 ^ 32 := by
    have := (ok.small f hm l.party).2.1
    rwa [shape_valued hv', hM, shapeSize_inl] at this
  have len : places.val.length = (f.senders l.task).length := by simpa [placesOf] using congrArg List.length e
  unfold wire.sum wire.sum_loop
  refine spec_bind L.zero fun o ⟨g0, e0⟩ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ o vec.count (L.clone o)) fun s0 h0 => ?_
  refine index_loop _ (fun k (s : alloc.vec.Vec F) => HoldsIn L b s.val cnt
    (skip (Form.span (M.take v)) (((f.senders l.task).take k).map fun j => MoulinMajority.unpack M (entryOf (m j) n)).sum)) _ 0#usize places.len _ (by simp) ?_ ?_ ?_
  · refine holdsIn_iff.2 ⟨fun x hx => ?_, ?_⟩
    · rw [h0.1] at hx; rw [List.eq_of_mem_replicate hx]; exact g0
    · rw [h0.1, hvec.1, List.map_replicate, e0]
      refine List.ext_getElem (by simp) fun i _ _ => by simp [half_skip]
  · intro k it it' s hk en hs'
    obtain ⟨hk', ek⟩ := place_at e (by simpa using hk)
    have hj := List.getElem_mem hk'
    obtain ⟨hp, hmsg⟩ := hc.at ((ok.senders f hm).2 hj)
    obtain ⟨⟨z, ez⟩, -⟩ := hmsg.1.entry_values hf hj hv'
    rw [hM] at ez
    have sl := pack_slice hv z
    simp only [wire.sum_loop.body, en, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step as ⟨p, ep⟩
    step as ⟨c, ec⟩
    have ec' : c = cuts.val[placeOf l.task (f.senders l.task)[k.val]] := by simp only [ec, ep, ek]
    refine spec_bind ((ec' ▸ hmsg).entry_spec hn hi) fun y hy => ?_
    have ly : y.val.length = Form.size M := by rw [← bytes_length, hy, ez, Byte.pack_length]
    refine spec_bind (show pack.Vector.len vec ⦃ r => r.val = Form.size [(b, cnt)] ⦄ from Bits.form_len_spec hvec (by omega)) fun w hw' => ?_
    step as ⟨w1, e1⟩
    step as ⟨y1, ey1, ey2⟩
    have by1 : bytes y1.val = MoulinMajority.pack [(b, cnt)] (skip (Form.span (M.take v)) z) := by
      rw [ey1, List.slice, bytes_take, bytes_drop, hy, ez, hs, show w1.val - Form.size (M.take v) = Form.size [(b, cnt)] by omega, sl.1]
    refine spec_bind (add_spec S hw (sums := s.slice) hs' y1 (by rw [← bytes_length, by1, Byte.pack_length])
      (by rw [← bytes_length, by1, Byte.pack_length]; omega)) fun s3 h3 => ?_
    refine (spec_ok _).2 ⟨_, rfl, h3.congr fun k' hk'' => ?_⟩
    rw [List.take_succ_eq_append_getElem hk', List.map_append, List.sum_append, skip_sum, Pi.add_apply, Pi.add_apply, map_add, map_add, by1,
      half_slice hv z hk'', List.map_singleton, List.sum_singleton, ez]
  · intro it it' s en hs'
    simp only [wire.sum_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show places.len.val = (f.senders l.task).length by simpa using len, List.take_length] at hs'
end Refine.Moulin.Coordinator
