import Refine.MoulinHelped.Proof.Wire.Cuts
import Refine.MoulinHelped.Proof.Wire.Field
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # Cuts and replies of wire.rs -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {g : group.Group} {l : Link G} {f : MoulinHelped.Field G} {j : Party G} {role : Role} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)}

theorem sizeOf_append (a c : List (Form × ℕ)) : sizeOf' (a ++ c) = sizeOf' a + sizeOf' c := by simp [sizeOf']
theorem sizeOf_flatten (ls : List (List (Form × ℕ))) : sizeOf' ls.flatten = (ls.map sizeOf').sum := by
  induction ls with
  | nil => rfl
  | cons a ls ih => rw [List.flatten_cons, sizeOf_append, ih]; rfl
theorem sum_take_le (s : List ℕ) (n : ℕ) : (s.take n).sum ≤ s.sum := by
  conv_rhs => rw [← List.take_append_drop n s]
  rw [List.sum_append]; omega
theorem sum_take_succ {s : List ℕ} {n : ℕ} (h : n < s.length) : (s.take (n + 1)).sum = (s.take n).sum + s.getD n 0 := by
  rw [List.take_succ_eq_append_getElem h, List.sum_append, List.getD_eq_getElem _ _ h]; simp
theorem bytes_slice (v : List U8) (a c : ℕ) : bytes (v.slice a c) = ((bytes v).drop a).take (c - a) := by
  rw [List.slice, bytes_take, bytes_drop]
/-- Cut::of takes the bytes just when they fit the forms, piece by piece. -/
theorem of_spec (hw : Usize.max = 2 ^ 64 - 1) (forms : Slice (alloc.vec.Vec pack.Vector)) {ls : List (List (Form × ℕ))}
    (h : List.Forall₂ (fun (v : alloc.vec.Vec pack.Vector) m => Shaped v.val m ∧ v.val.length ≤ 2 ^ 20) forms.val ls) (hn : ls.length ≤ 2 ^ 10)
    (hs : sizeOf' ls.flatten ≤ 2 ^ 56) (y : Slice U8) : wire.Cut.of forms y ⦃ r =>
      if (cutBy ls.flatten (bytes y.val)).isSome then ∃ c, r = some c ∧ CutIs c (ls.map sizeOf') (bytes y.val) else r = none ⦄ := by
  have n := h.length_eq
  unfold wire.Cut.of wire.Cut.of_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (to_vec' _ (fun _ => rfl) _) fun s0 h0 => ?_
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec pack.Vector × alloc.vec.Vec Usize) => Shaped s.1.val (ls.take k).flatten ∧
      s.1.val.length ≤ 2 ^ 20 * k ∧ nats s.2.val = (List.range (k + 1)).map fun m => ((ls.map sizeOf').take m).sum)
    (fun s => Shaped s.1.val ls.flatten ∧ nats s.2.val = (List.range (ls.length + 1)).map fun m => ((ls.map sizeOf').take m).sum)
    0#usize forms.len _ (by simp) ⟨shaped_nil, by simp, by rw [h0]; rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a, s⟩ hi e ⟨h1, h2, h3⟩
    have hi' : i.val < forms.val.length := by simpa using hi
    have ⟨f1, f2⟩ := h.get hi' (n ▸ hi')
    simp only [List.get_eq_getElem] at f1 f2
    have sl : s.val.length = i.val + 1 := by simpa using congrArg List.length h3
    have t : (ls.take (i.val + 1)).flatten = (ls.take i.val).flatten ++ ls[i.val] := by
      rw [List.take_succ_eq_append_getElem (n ▸ hi'), List.flatten_append]; simp
    have le : sizeOf' (ls.take (i.val + 1)).flatten ≤ 2 ^ 56 := by
      rw [sizeOf_flatten, List.map_take]; exact (sum_take_le _ _).trans (sizeOf_flatten ls ▸ hs)
    simp only [wire.Cut.of_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    dsimp only at h1 h2 h3
    refine spec_bind (forms_extend _ _ (by rw [deref_val, hv]; omega)) fun a' ha => ?_
    have sh : Shaped a'.val (ls.take (i.val + 1)).flatten := by rw [ha, t, deref_val, hv]; exact h1.append f1
    refine spec_bind (Shaped.len_spec (s := a'.deref) (by rwa [deref_val]) (by omega)) fun m hm => ?_
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, sh, by rw [ha, deref_val, hv, List.length_append]; omega, ?_⟩
    rw [hs', nats_append, h3, List.range_succ (n := i.val + 1), List.map_append]
    simp [nats, hm, sizeOf_flatten, List.map_take]
  · rintro it it' ⟨a, s⟩ e ⟨h1, -, h3⟩
    simp only [wire.Cut.of_loop.body, e, bind_tc_ok]
    rw [show forms.len.val = ls.length by simp [n], List.take_length] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1, by simpa [n] using h3⟩
  · rintro ⟨a, s⟩ ⟨h1, h3⟩
    refine spec_bind (Shaped.fits_spec (s := a.deref) (by rwa [deref_val]) (by omega) y) fun c hc => ?_
    split
    · step as ⟨v, hv⟩
      rw [secret_new, bind_tc_ok, spec_ok, if_pos (hc.1 ‹_›)]
      exact ⟨_, rfl, by rw [← hv], by simpa using h3, by rw [cutBy_length (hc.1 ‹_›), sizeOf_flatten]⟩
    · rw [spec_ok, if_neg (mt hc.2 ‹_›)]
theorem CutIs.at_spec {c : wire.Cut} {sizes : List ℕ} {y : Bytes} (h : CutIs c sizes y) {n : Usize} (hn : n.val < sizes.length) :
    c.at n ⦃ r => bytes r.val = sliceAt sizes n.val y ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  have sl : c.starts.val.length = sizes.length + 1 := by simpa using congrArg List.length h2
  have st (k : ℕ) (hk : k < c.starts.val.length) : c.starts.val[k].val = (sizes.take k).sum := by
    have := congrArg (·[k]?) h2
    simpa [nats_at hk, show k < sizes.length + 1 by omega] using this
  have := c.starts.property
  have bl : (show alloc.vec.Vec U8 from c.bytes).val.length = sizes.sum := by rw [← h3, ← h1, bytes_length]
  have a := sum_take_succ hn; have := sum_take_le sizes (n.val + 1)
  unfold wire.Cut.at
  simp only [secret_deref, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  step as ⟨k, hk⟩
  have e1 : i.val = (sizes.take n.val).sum := by rw [hi, st]
  have e2 : k.val = (sizes.take (n.val + 1)).sum := by rw [hk, st, hm]
  step as ⟨r, hr, _⟩
  rw [hr, bytes_slice, sliceAt, ← h1, e1, e2, a, Nat.add_sub_cancel_left]
theorem CutIs.all_spec {c : wire.Cut} {sizes : List ℕ} {y : Bytes} (h : CutIs c sizes y) : c.all ⦃ r => bytes r.val = y ⦄ := by
  unfold wire.Cut.all
  simp only [secret_deref, bind_tc_ok, spec_ok, deref_val]; exact h.1
theorem integer_eq (y : Bytes) : integer y = number y := by
  induction y with
  | nil => rfl
  | cons a y ih => rw [number_cons, ← ih]; rfl
theorem parts_spec (y : Slice U8) (hw : Usize.max = 2 ^ 64 - 1) : wire.parts y ⦃ r => ∃ a c : Usize, r.val = [a, c] ∧
    a.val = min y.val.length 4 ∧ c.val = a.val + min (integer ((bytes y.val).take 4)) (y.val.length - a.val) ⦄ := by
  have hd : wire.HEAD.val = 4 := by simp [wire.HEAD]
  unfold wire.parts
  step as ⟨a, ha⟩
  have ha : a.val = min y.val.length 4 := by rw [ha, ← hd]; simp
  step as ⟨s, back, hs, _, hb⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨s2, hs2⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have e5 : i5.val = min i2.val i4.val := by rw [hi5]; simp
  step as ⟨i6, hi6⟩
  refine ⟨a, i6, rfl, ha, ?_⟩
  have e1 : i1.val = integer ((bytes y.val).take 4) := by
    have e0 : (back s2).val = y.val.take 4 ++ List.replicate (4 - a.val) 0#u8 := by
      rw [hb, hs2, hs1, List.slice_zero_j, ha]
      simp only [List.setSlice!, List.take_take, min_comm, Array.repeat_val, List.drop_replicate, List.take_zero, List.nil_append,
        List.length_replicate, List.length_take, Nat.zero_add, Nat.sub_zero]
      congr 1
      · rw [List.take_eq_take_iff]; simp
      · congr 1; simp
    have e2 : i1 = core.num.U32.from_le_bytes (back s2) := UScalar.eq_of_val_eq (by show i1.bv.toNat = _; rw [hi1]; rfl)
    rw [e2, u32_from_le, e0, bytes_append, integer_eq, bytes_take, ← number_zeros ((bytes y.val).take 4) (4 - a.val)]
    simp [bytes, byte]
  rw [hi6, e5, hi4, ← e1, show i2.val = i1.val by scalar_tac]; simp
theorem fit_common {fs} (ok : Fit l fs) (hf : f ∈ fs) : sizeOf' (f.common l.task) ≤ 2 ^ 40 := by
  have n := ((List.subperm_of_subset (ok.senders f hf).1 (ok.senders f hf).2).length_le).trans ok.sound.size_le
  have s (j) := (ok.small f hf j).2.1
  have o := ok.sound.olds_pos
  have j₀ : Party G := l.party
  by_cases hl : isListed f
  · rw [common_listed hl, sizeOf', List.map_map]
    refine (List.sum_le_card_nsmul _ (2 ^ 32) fun x hx => ?_).trans (by simp; omega)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    have := s j
    cases f <;> first | exact this | exact (shapeSize_form _).symm.trans_le this | cases hl
  · have := s j₀
    refine le_trans ?_ (this.trans (by norm_num))
    cases f <;> first | exact absurd rfl hl | exact Nat.zero_le _ | exact (shapeSize_form _).ge | simp [Field.common, sizeOf', entryShape, shapeSize, Form.size]
theorem fit_private {fs} (ok : Fit l fs) (hf : f ∈ fs) (j : Party G) : sizeOf' ((f.sources l.task j).map (f.pieceAt l.task ·)) ≤ 2 ^ 40 := by
  have n := ((List.subperm_of_subset (ok.senders f hf).1 (ok.senders f hf).2).length_le).trans ok.sound.size_le
  have m : (f.sources l.task j).length ≤ 256 := by
    unfold Field.sources; split
    · simp
    · exact (List.length_filter_le ..).trans n
  rw [sizeOf', List.map_map]
  refine (List.sum_le_card_nsmul _ (2 ^ 32) fun x hx => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact (ok.small f hf i).2.2.2
theorem fit_flat {fs} (ok : Fit l fs) {φ : MoulinHelped.Field G → List (Form × ℕ)} (h : ∀ f ∈ fs, sizeOf' (φ f) ≤ 2 ^ 40) :
    sizeOf' (fs.map φ).flatten ≤ 2 ^ 56 := by
  rw [sizeOf_flatten, List.map_map]
  have := ok.few
  refine (List.sum_le_card_nsmul _ (2 ^ 40) fun x hx => ?_).trans (by simp; omega)
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  exact h f hf
theorem size_common (ok : RoundOk l) (hf : f ∈ l.fields) : sizeOf' (f.common l.task) ≤ 2 ^ 40 := fit_common ok.toFit hf
theorem size_private (ok : RoundOk l) (hf : f ∈ l.fields) (j : Party G) : sizeOf' ((f.sources l.task j).map (f.pieceAt l.task ·)) ≤ 2 ^ 40 :=
  fit_private ok.toFit hf j
theorem size_flat (ok : RoundOk l) {φ : MoulinHelped.Field G → List (Form × ℕ)} (h : ∀ f ∈ l.fields, sizeOf' (φ f) ≤ 2 ^ 40) :
    sizeOf' (l.fields.map φ).flatten ≤ 2 ^ 56 := fit_flat ok.toFit h
/-- What Landed::cut gives a party or a replay, and what it gives a follower, which takes no private part. -/
def CutsAs (role : Role) (l : Link G) (y : Bytes × Bytes) (r : Option wire.Landed) : Prop :=
  if role = .follower then
    if (cutBy (l.fields.flatMap (·.common l.task)) y.1).isSome ∧ y.2 = [] then
      ∃ d, r = some d ∧ ∀ p x, l.cut y.1 p = some x → LandedIs role l d x y.1 else r = none
  else match l.cut y.1 y.2 with | some x => ∃ d, r = some d ∧ LandedIs role l d x y.1 | none => r = none
theorem cut_spec (ok : RoundOk l) (hg : GroupIs g l.task) (hs : l.party ∈ partyList l.task) {fields : alloc.vec.Vec wire.Field}
    (hf : FieldsAre l fields.val) {p : Usize} (hp : p.val = if role = .follower then (partyList l.task).length else placeOf l.task l.party)
    (incoming : Slice U8) : wire.Landed.cut fields g p incoming ⦃ r =>
      CutsAs role l ((bytes incoming.val |>.drop 4).take (integer ((bytes incoming.val).take 4)),
        (bytes incoming.val |>.drop 4).drop (integer ((bytes incoming.val).take 4))) r ⦄ := by
  have mx := ok.sound.max; have n := hf.length_eq; have few := ok.few
  let φ (f : MoulinHelped.Field G) : List (Form × ℕ) := if role = .follower then [] else (f.sources l.task l.party).map (f.pieceAt l.task ·)
  let P (v : alloc.vec.Vec pack.Vector) (m : List (Form × ℕ)) := Shaped v.val m ∧ v.val.length ≤ 2 ^ 20
  unfold wire.Landed.cut wire.Landed.cut_loop
  refine spec_bind (parts_spec incoming mx) fun a ⟨s, e, ha, hs', he⟩ => ?_
  step as ⟨s1, h1⟩
  step as ⟨e1, h2⟩
  have h1 : s1 = s := by simpa [ha] using h1
  have h2 : e1 = e := by simpa [ha] using h2
  subst h1 h2
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec pack.Vector) × alloc.vec.Vec (alloc.vec.Vec pack.Vector)) =>
      List.Forall₂ P z.1.val ((l.fields.take k).map (·.common l.task)) ∧ List.Forall₂ P z.2.val ((l.fields.take k).map φ))
    (fun z => List.Forall₂ P z.1.val (l.fields.map (·.common l.task)) ∧ List.Forall₂ P z.2.val (l.fields.map φ))
    0#usize fields.len _ (by simp) ⟨.nil, .nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨u, v⟩ hi w ⟨h1, h2⟩
    have hi' : i.val < fields.val.length := by simpa using hi
    have F := hf.get hi' (n ▸ hi')
    simp only [List.get_eq_getElem] at F
    have m := List.getElem_mem (n ▸ hi' : i.val < l.fields.length)
    have l1 := h1.length_eq; have l2 := h2.length_eq
    simp at l1 l2
    simp only [wire.Landed.cut_loop.body, w, bind_tc_ok]
    step as ⟨c, hc⟩
    subst hc
    refine spec_bind (F.common_spec ok m) fun o ho => ?_
    step as ⟨u', hu⟩
    refine spec_bind hg.size_spec fun z hz => ?_
    simp only [List.take_succ_eq_append_getElem (n ▸ hi'), List.map_append]
    have q1 : List.Forall₂ P u'.val ((l.fields.take i.val).map (·.common l.task) ++ [l.fields[i.val].common l.task]) :=
      hu ▸ List.rel_append h1 (.cons ⟨ho.1, by omega⟩ .nil)
    split
    · have r : role ≠ .follower := fun r => by rw [if_pos r] at hp; scalar_tac
      step as ⟨c, hc⟩
      subst hc
      refine spec_bind (F.private_spec ok m hg hs (by rw [hp, if_neg r])) fun o' ho' => ?_
      step as ⟨v', hv⟩
      exact ⟨_, rfl, q1, hv ▸ List.rel_append h2 (.cons ⟨by simpa only [φ, if_neg r] using ho'.1, by omega⟩ .nil)⟩
    · have r : role = .follower := by_contra fun r => by rw [if_neg r] at hp; have := placeOf_lt hs; scalar_tac
      step as ⟨v', hv⟩
      exact ⟨_, rfl, q1, hv ▸ List.rel_append h2 (.cons ⟨by simp only [φ, if_pos r]; exact shaped_nil, by simp⟩ .nil)⟩
  · rintro it it' ⟨u, v⟩ w hz
    simp only [wire.Landed.cut_loop.body, w, bind_tc_ok]
    rw [List.take_of_length_le (by simp [n])] at hz
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
  rintro ⟨u, v⟩ ⟨h1, h2⟩
  set k := integer ((bytes incoming.val).take 4)
  have k32 : k < 2 ^ 32 := by
    have := number_lt ((bytes incoming.val).take 4)
    rw [← integer_eq] at this
    exact this.trans_le ((Nat.pow_le_pow_right (by norm_num) (List.length_take_le 4 _)).trans (by norm_num))
  step as ⟨y1, hy1, _⟩
  have c1 : bytes y1.val = ((bytes incoming.val).drop 4).take k := by
    rw [hy1, bytes_slice, he, hs', Nat.add_sub_cancel_left]
    rcases le_total incoming.val.length 4 with c | c
    · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simpa)]; simp
    · rw [min_eq_right c, List.take_eq_take_iff]; simp
  refine spec_bind (of_spec mx u.deref (by rwa [deref_val]) (by simp; omega) (size_flat ok fun f m => size_common ok m) y1) fun o1 ho1 => ?_
  rw [c1, ← List.flatMap_def] at ho1
  have sh : (((bytes incoming.val).drop 4).take k).length < 2 ^ 32 := (List.length_take_le ..).trans_lt k32
  split at ho1
  swap
  · rename_i no
    subst ho1
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    unfold CutsAs
    split
    · rw [if_neg fun z => no z.1]
    · cases hc : l.cut _ _
      · rfl
      · exact absurd ((cut_isSome l _ _).1 (by rw [hc]; rfl)).1 no
  rename_i yes
  obtain ⟨c, rfl, hc⟩ := ho1
  simp only [branch_some, bind_tc_ok]
  step as ⟨y2, hy2, _⟩
  have c2 : bytes y2.val = ((bytes incoming.val).drop 4).drop k := by
    rw [hy2, bytes_drop, he, hs', List.drop_drop]
    rcases le_total incoming.val.length 4 with c | c
    · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
    · rw [min_eq_right c]
      rcases le_total k (incoming.val.length - 4) with c' | c'
      · rw [min_eq_left c']
      · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
  refine spec_bind (of_spec mx v.deref (by rwa [deref_val]) (by simp; omega) (size_flat ok fun f m => ?_) y2) fun o2 ho2 => ?_
  · simp only [φ]; split
    · simp [sizeOf']
    · exact size_private ok m _
  rw [c2] at ho2
  rw [List.map_map] at hc
  unfold CutsAs
  by_cases r : role = .follower
  · have e0 : (l.fields.map φ).flatten = [] := by simp [φ, r]
    have nil (z : Bytes) : (cutBy [] z).isSome ↔ z = [] := ⟨fun u => List.length_eq_zero_iff.1 (cutBy_length u), by rintro rfl; rfl⟩
    rw [e0] at ho2
    simp only [if_pos r]
    split at ho2
    · rename_i z
      obtain ⟨c', rfl, hc'⟩ := ho2
      simp only [branch_some, bind_tc_ok, spec_ok]
      rw [if_pos ⟨yes, (nil _).1 z⟩]
      refine ⟨_, rfl, fun p x hx => ⟨ok, hf, hc, ⟨p, hx, fun u => absurd r u⟩, sh, fun _ => ?_⟩⟩
      rw [(nil _).1 z] at hc'
      simpa [φ, r, sizeOf', Function.comp_def] using hc'
    · rename_i z
      subst ho2
      simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
      rw [if_neg fun u => z ((nil _).2 u.2)]; trivial
  · have e0 : φ = fun f => (f.sources l.task l.party).map (f.pieceAt l.task ·) := funext fun f => if_neg r
    rw [e0, ← List.flatMap_def] at ho2
    simp only [if_neg r]
    split at ho2
    · rename_i z
      obtain ⟨c', rfl, hc'⟩ := ho2
      simp only [branch_some, bind_tc_ok, spec_ok]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((cut_isSome l _ _).2 ⟨yes, z⟩)
      rw [hx]
      exact ⟨_, rfl, ok, hf, hc, ⟨_, hx, fun _ => by rwa [List.map_map] at hc'⟩, sh, fun u => absurd u r⟩
    · rename_i z
      subst ho2
      simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
      cases hx : l.cut _ _
      · trivial
      · exact absurd ((cut_isSome l _ _).1 (by rw [hx]; rfl)).2 z

theorem flat_at {α : Type} (y : α → Bytes) : ∀ (ls : List α) (i : ℕ) (hi : i < ls.length),
    ((ls.flatMap y).drop ((ls.take i).map fun a => (y a).length).sum).take (y ls[i]).length = y ls[i]
  | a :: ls, 0, _ => by simp
  | a :: ls, i + 1, hi => by
    simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    rw [← List.drop_drop, List.drop_left]; exact flat_at y ls i _
theorem flat_le {α : Type} (y : α → Bytes) (ls : List α) (i : ℕ) (hi : i < ls.length) :
    ((ls.take i).map fun a => (y a).length).sum + (y ls[i]).length ≤ (ls.flatMap y).length := by
  have := sum_take_le (ls.map fun a => (y a).length) (i + 1)
  rw [sum_take_succ (by simpa), List.getD_eq_getElem _ _ (by simpa)] at this
  simpa [List.length_flatMap, List.map_take] using this
theorem skip_skip (a c : ℕ × ℕ) (z : Vals) : skip c (skip a z) = skip (a + c) z := by funext i; simp [skip, add_assoc]
theorem pack_at : ∀ (M : Form) (z : Vals) (v : ℕ) {y : Bool × ℕ}, M[v]? = some y →
    ((MoulinHelped.pack M z).drop (Form.size (M.take v))).take (Form.size [y]) = MoulinHelped.pack [y] (skip (Form.span (M.take v)) z) ∧
      Form.size (M.take v) + Form.size [y] ≤ M.size ∧ ∀ k < y.2, half y.1 (skip (Form.span (M.take v)) (cut M.span z) k) =
        half y.1 (skip (Form.span (M.take v)) z k)
  | a :: M, z, 0, y, e => by
    obtain rfl : a = y := by simpa using e
    have : MoulinHelped.pack (a :: M) z = MoulinHelped.pack [a] z ++ MoulinHelped.pack M (skip (span a) z) := by simp [MoulinHelped.pack]
    refine ⟨?_, by rw [Byte.size_cons a M]; simp [Form.size], fun k hk => ?_⟩
    · rw [this, ← Byte.pack_length [a] z]; simp [Form.size, Form.span, show skip 0 z = z from funext fun i => by simp [skip]]
    · rw [half_skip, half_skip, half_cut, if_pos]
      rw [Byte.span_cons]; rcases a with ⟨_ | _, n⟩ <;> simp [Form.span, span] at hk ⊢ <;> omega
  | a :: M, z, v + 1, y, e => by
    obtain ⟨h1, h2, h3⟩ := pack_at M (skip (span a) z) v (y := y) (by simpa using e)
    have : MoulinHelped.pack (a :: M) z = MoulinHelped.pack [a] z ++ MoulinHelped.pack M (skip (span a) z) := by simp [MoulinHelped.pack]
    rw [List.take_succ_cons, Byte.size_cons a (M.take v), Byte.size_cons a M, Byte.span_cons, Byte.span_cons, ← skip_skip, ← skip_skip]
    refine ⟨by rw [this, ← List.drop_drop, ← Byte.pack_length [a] z, List.drop_left, h1], by omega, fun k hk => ?_⟩
    rw [← h3 k hk]; congr 2; funext i; simp [skip, cut]
/-- Vector v of an entry in the form M, as both rows and values read it. -/
theorem vector_at (mx : Usize.max = 2 ^ 64 - 1) {form : alloc.vec.Vec pack.Vector} {M : Form} (hf : List.Forall₂ FormIs form.val M)
    (hM : M.size ≤ 2 ^ 32) {v : Usize} {cnt : ℕ} (hv : M[v.val]? = some (b, cnt)) {β : Type} {y : Result (Slice U8)} {z : Vals}
    (hy : y ⦃ s => bytes s.val = MoulinHelped.pack M z ⦄) {k : Slice U8 → Result β} {post : β → Prop}
    (hk : ∀ s : Slice U8, s.val.length = Form.size [(b, cnt)] → s.val.length ≤ 2 ^ 32 →
      (∀ {o : List F}, HoldsIn L b o cnt (MoulinHelped.unpack [(b, cnt)] (bytes s.val)) → HoldsIn L b o cnt (skip (Form.span (M.take v.val)) (MoulinHelped.unpack M (MoulinHelped.pack M z)))) →
      k s ⦃ post ⦄) :
    (do let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice pack.Vector) form { «end» := v }
        let start ← pack.len s
        let s1 ← y
        let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pack.Vector) form v
        let i ← pack.Vector.len v1
        let i1 ← start + i
        let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s1 { start, «end» := i1 }
        k s2) ⦃ post ⦄ := by
  obtain ⟨hq, ev⟩ := forall₂_at hf hv
  obtain ⟨p1, p2, p3⟩ := pack_at M z v.val hv
  step as ⟨s, hs, _⟩
  have sh : ShapesAre s.val ((M.take v.val).map .inl) := shapes_form.2 (by rw [hs, List.slice_zero_j]; exact List.forall₂_take _ hf)
  refine spec_bind (sh.len_spec (by rw [shapeSize_form]; omega)) fun a ha => spec_bind hy fun s1 h1 => ?_
  rw [shapeSize_form] at ha
  step as ⟨v1, hv1⟩
  refine spec_bind (Bits.form_len_spec (hv1 ▸ ev) (by omega)) fun i hi => ?_
  have l1 : s1.val.length = M.size := by rw [← bytes_length, h1, Byte.pack_length]
  step as ⟨i1, hi1⟩
  step as ⟨s2, hs2, _⟩
  have e2 : bytes s2.val = MoulinHelped.pack [(b, cnt)] (skip (Form.span (M.take v.val)) z) := by
    rw [hs2, bytes_slice, h1, hi1, Nat.add_sub_cancel_left, ha, hi, p1]
  have l2 : s2.val.length = Form.size [(b, cnt)] := by rw [← bytes_length, e2, Byte.pack_length]
  refine hk s2 l2 (by omega) fun ho => ho.congr fun m hm => ?_
  rw [e2, Byte.unpack_pack, Byte.unpack_pack, p3 m hm, half_cut, if_pos (by clear hk; cases b <;> simpa [Form.span, span] using hm)]
theorem count_le {cnt : ℕ} (h : Form.size [(b, cnt)] ≤ 2 ^ 32) : cnt ≤ 2 ^ 35 := by
  have : cnt * width b ≥ cnt := Nat.le_mul_of_pos_right _ (width_le b).1
  simp [Form.size] at h; omega

namespace LandedIs
variable (h : LandedIs role l d x common)
include h
theorem count : d.fields.val.length = l.fields.length := h.fields.length_eq
theorem all_spec : d.common.all ⦃ r => bytes r.val = common ⦄ := h.shared.all_spec
theorem at_spec {n : Usize} (hn : n.val < l.fields.length) : d.common.at n ⦃ r => bytes r.val = sliceAt (commonSizes l) n.val common ⦄ := h.shared.at_spec (by simpa using hn)
theorem word_spec {n : Usize} {m} (hf : l.fields[n.val]? = some (.word m)) : d.common.at n ⦃ r => bytes r.val = x.word ∧ r.val.length = m ⦄ := by
  obtain ⟨p, hc, -⟩ := h.cut
  obtain ⟨a, b⟩ := word_slice h.ok hc hf
  exact spec_mono (h.at_spec (List.getElem?_eq_some_iff.1 hf).1) fun r e => ⟨e.trans a, by rw [← bytes_length, e, a, b]⟩
theorem field_at {n : ℕ} (hf : l.fields[n]? = some f) : ∃ hn : n < d.fields.val.length, FieldIs l d.fields.val[n] f ∧ f ∈ l.fields :=
  let ⟨a, c⟩ := forall₂_at h.fields hf; ⟨a, c, List.mem_of_getElem? hf⟩
theorem entry_spec {n p : Usize} (hf : l.fields[n.val]? = some f) (hl : isListed f) (hj : j ∈ f.senders l.task) (e : p.val = placeOf l.task j) :
    d.entry n p ⦃ r => bytes r.val = x.bytes j ⦄ := by
  obtain ⟨hn, F, m⟩ := h.field_at hf
  obtain ⟨q, hc, -⟩ := h.cut
  have ok := h.ok; have mx := ok.sound.max
  obtain ⟨n1, n2⟩ := F.from_length ok m
  obtain ⟨s1, s2⟩ := ok.senders f m
  have hi := List.idxOf_lt_length_of_mem hj
  have sz (i) (hi : i ∈ f.senders l.task) := bytes_size ok hc m hl hi
  unfold wire.Landed.entry wire.Landed.entry_loop
  step as ⟨c, ec⟩
  subst ec
  refine spec_bind (position_spec _ _ (by rw [deref_val, F.senders]; exact placesOf_nodup s2 s1)) fun i ei => ?_
  rw [deref_val, F.senders, e, idxOf_places (s2 hj)] at ei
  refine spec_bind (index_loop _ (fun k (a : Usize) => a.val = (((f.senders l.task).take k).map fun i => (x.bytes i).length).sum ∧ a.val ≤ k * 2 ^ 32)
    (fun a => a.val = (((f.senders l.task).take i.val).map fun i => (x.bytes i).length).sum ∧ a.val ≤ i.val * 2 ^ 32) 0#usize i _ (by simp) (by simp) ?_ ?_) ?_
  · rintro k it it' a hk w ⟨h1, h2⟩
    obtain ⟨hk2, mk, ek⟩ := F.from_at ok m (i := k.val) (by omega)
    obtain ⟨hp, ee⟩ := F.entry_at mk ek
    have := (ok.small f m (f.senders l.task)[k.val]).2.1
    simp only [wire.Landed.entry_loop.body, w, bind_tc_ok]
    step as ⟨y, hy⟩
    subst hy
    step as ⟨u, hu⟩
    refine spec_bind (ShapesAre.len_spec (v := u.deref) (by rw [deref_val, hu]; exact ee) (by omega)) fun z hz => ?_
    step as ⟨a', ha⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [ha, h1, hz, List.take_succ_eq_append_getElem hk2, List.map_append, List.sum_append, ← sz _ (List.getElem_mem _)]; simp
  · intro it it' a w ha
    simp only [wire.Landed.entry_loop.body, w, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ha⟩
  rintro a ⟨h1, h2⟩
  refine spec_bind (h.at_spec (List.getElem?_eq_some_iff.1 hf).1) fun s hs => ?_
  rw [listed_slice ok hc hf hl] at hs
  obtain ⟨hp, ee⟩ := F.entry_at (s2 hj) e
  have := (ok.small f m j).2.1
  step as ⟨u, hu⟩
  refine spec_bind (ShapesAre.len_spec (v := u.deref) (by rw [deref_val, hu]; exact ee) (by omega)) fun z hz => ?_
  have a1 := flat_at x.bytes (f.senders l.task) _ hi; have a2 := flat_le x.bytes (f.senders l.task) _ hi
  rw [List.getElem_idxOf, ← ei, ← h1] at a1 a2
  rw [← hs, bytes_length, sz j hj] at a2
  step as ⟨z', hz'⟩
  step as ⟨r, hr, _⟩
  rw [hr, bytes_slice, hs, hz', Nat.add_sub_cancel_left, hz, ← sz j hj, a1]
/-- Vector v of the entries of the parties ls, one row for each. -/
theorem rows_spec (S : Side L b) {n v : Usize} (hf : l.fields[n.val]? = some f) (hl : isListed f) {ls : List (Party G)}
    (hs : ls ⊆ f.senders l.task) (hn : ls.length ≤ 256) {places : Slice Usize} (e : nats places.val = placesOf l.task ls) {cnt : ℕ}
    (hv : ∀ j ∈ ls, (f.entry l.task j)[v.val]? = some (b, cnt)) {l' : Link G} (ht : l'.task = l.task) (s a c) :
    wire.Landed.rows I d n v places ⦃ r => Goods L r.val ∧ r.val.map L.val =
      rowsL b ls cnt fun j => skip (Form.span ((f.entry l.task j).take v.val)) ((l'.common x s a c).list j) ⦄ := by
  obtain ⟨hn', F', m⟩ := h.field_at hf
  obtain ⟨q, hc, -⟩ := h.cut
  have ok := h.ok; have mx := ok.sound.max
  have pl : places.val.length = ls.length := by simpa [placesOf] using congrArg List.length e
  unfold wire.Landed.rows wire.Landed.rows_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec F) => Goods L o.val ∧ o.val.map L.val = rowsL b (ls.take k) cnt
    fun j => skip (Form.span ((f.entry l.task j).take v.val)) ((l'.common x s a c).list j)) _ 0#usize places.len _ (by simp)
    ⟨by simp [Goods], rfl⟩ ?_ ?_
  · rintro i it it' o hi w ⟨h1, h2⟩
    have hi' : i.val < places.val.length := by simpa using hi
    have ey : places.val[i.val].val = placeOf l.task ls[i.val] := by
      have := congrArg (·[i.val]?) e
      simpa only [nats_at hi', placesOf, List.getElem?_map, List.getElem?_eq_getElem (pl ▸ hi'), Option.map_some, Option.some.injEq] using this
    have mj := List.getElem_mem (pl ▸ hi' : i.val < ls.length)
    have nn : f ≠ .nonces := by rintro rfl; simpa [Field.entry] using hv _ mj
    obtain ⟨hp, ee⟩ := F'.entry_at ((ok.senders f m).2 (hs mj)) ey
    have es : entryShape l.task l.n ls[i.val] f = (f.entry l.task ls[i.val]).map .inl := by cases f <;> first | rfl | exact absurd rfl nn | cases hl
    have sm := (ok.small f m ls[i.val]).2.1
    rw [es] at ee sm; rw [shapeSize_form] at sm
    obtain ⟨z, hz⟩ := bytes_pack ok hc m hl nn (hs mj)
    have ol : o.val.length = cnt * (ls.take i.val).length := by rw [← rowsL_length, ← h2, List.length_map]
    simp only [wire.Landed.rows_loop.body, w, bind_tc_ok]
    step as ⟨c', hc'⟩
    subst hc'
    step as ⟨y, hy⟩
    subst hy
    step as ⟨form, hform⟩
    have idx : Slice.index_usize places i = .ok places.val[i.val] := by
      obtain ⟨_, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec places i hi'); rw [e1, e2]
    simp only [idx, bind_tc_ok]
    refine vector_at (L := L) mx (hform ▸ shapes_form.1 ee) sm (hv _ mj) (spec_mono (h.entry_spec hf hl (hs mj) ey) fun _ u => u.trans hz)
      fun s2 l2 l3 ho => ?_
    have := count_le (l2 ▸ l3)
    have : cnt * (ls.take i.val).length ≤ 2 ^ 35 * 256 := Nat.mul_le_mul this ((List.length_take_le' ..).trans hn)
    refine spec_bind (S.into_spec s2 l2 o (by omega) (by omega)) fun o' ⟨t', e1, e2⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    obtain ⟨g1, g2⟩ := holdsIn_iff.1 (ho e2)
    rw [e1, List.take_succ_eq_append_getElem (pl ▸ hi'), List.map_append, h2, g2]
    refine ⟨fun u hu => (List.mem_append.1 hu).elim (h1 u) (g1 u), ?_⟩
    simp only [rowsL, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, list_eq ok hc ht s a c m hl (hs mj), hz]
  · intro it it' o w ho
    simp only [wire.Landed.rows_loop.body, w, bind_tc_ok]
    rw [List.take_of_length_le (by simp [pl])] at ho
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem values_at (S : Side L b) {n v : Usize} (hf : l.fields[n.val]? = some f) {M : Form} (hM : ∀ j, entryShape l.task l.n j f = M.map .inl)
    {cnt : ℕ} (hv : M[v.val]? = some (b, cnt)) {z : Vals} (hz : sliceAt (commonSizes l) n.val common = MoulinHelped.pack M z) :
    wire.Landed.values I d n v ⦃ r => HoldsIn L b r.val cnt (skip (Form.span (M.take v.val)) (MoulinHelped.unpack M (MoulinHelped.pack M z))) ⦄ := by
  obtain ⟨hn', F', m⟩ := h.field_at hf
  have mx := h.ok.sound.max
  obtain ⟨j, hj, hp, ee⟩ := F'.entry_zero h.ok
  have sm := (h.ok.small f m j).2.1
  rw [hM] at ee sm; rw [shapeSize_form] at sm
  unfold wire.Landed.values
  step as ⟨c', hc'⟩
  subst hc'
  step as ⟨form, hform⟩
  have hform : form = d.fields.val[n.val].entry.val[0] := hform
  exact vector_at (L := L) mx (hform ▸ shapes_form.1 ee) sm hv (spec_mono (h.at_spec (List.getElem?_eq_some_iff.1 hf).1) fun _ u => u.trans hz)
    fun s2 l2 l3 ho => spec_mono (S.read_spec s2 l2 (by omega)) fun _ u => ho u
theorem values_sum (S : Side L b) {n v : Usize} {by' M} (hf : l.fields[n.val]? = some (.sum by' M)) {cnt : ℕ} (hv : M[v.val]? = some (b, cnt))
    (l' : Link G) (s a c) : wire.Landed.values I d n v ⦃ r =>
      HoldsIn L b r.val cnt (skip (Form.span (M.take v.val)) (l'.common x s a c).sum) ⦄ := by
  obtain ⟨q, hc, -⟩ := h.cut
  obtain ⟨e, z, hz⟩ := sum_eq h.ok hc l' s a c hf
  rw [e, hz]; exact h.values_at S hf (fun _ => rfl) hv hz
theorem values_word (S : Side L b) {n : Usize} {m} (hf : l.fields[n.val]? = some (if b then .image m else .clear m))
    (l' : Link G) (s a c) : wire.Landed.values I d n 0#usize ⦃ r => HoldsIn L b r.val m (l'.common x s a c).word ⦄ := by
  obtain ⟨q, hc, -⟩ := h.cut
  have sk (z : Vals) : skip (Form.span (([(b, m)] : Form).take (0#usize).val)) z = z := by funext i; simp [skip, Form.span]
  cases b
  · obtain ⟨e, z, hz⟩ := clear_eq h.ok hc l' s a c hf
    rw [e, hz, ← sk (MoulinHelped.unpack _ _)]; exact h.values_at S hf (M := [(false, m)]) (fun _ => rfl) rfl hz
  · obtain ⟨e, z, hz⟩ := image_eq h.ok hc l' s a c hf
    rw [e, hz, ← sk (MoulinHelped.unpack _ _)]; exact h.values_at S hf (M := [(true, m)]) (fun _ => rfl) rfl hz
theorem private_at (hr : role ≠ .follower) {n : Usize} (hf : l.fields[n.val]? = some f) :
    d.private.at n ⦃ r => bytes r.val = (f.sources l.task l.party).flatMap (x.pieceOf f) ⦄ := by
  obtain ⟨p, hc, hp⟩ := h.cut
  exact spec_mono ((hp hr).at_spec (by simpa using (List.getElem?_eq_some_iff.1 hf).1)) fun r e => e.trans (private_slice h.ok hc hf)
theorem private_follower (hr : role = .follower) {n : Usize} (hn : n.val < l.fields.length) : d.private.at n ⦃ r => r.val = [] ⦄ :=
  spec_mono ((h.bare hr).at_spec (by simpa using hn)) fun r e => by simpa [sliceAt, ← List.length_eq_zero_iff] using congrArg List.length e
theorem piece_spec (hr : role ≠ .follower) {n s size : Usize} (hf : l.fields[n.val]? = some f) (hp : ∀ m, f ≠ .packed m)
    (hj : (f.sources l.task l.party)[s.val]? = some j) (e : size.val = (f.piece l.task).1.size + (f.piece l.task).2) :
    d.piece n s size ⦃ r => bytes r.val = x.pieceOf f j ⦄ := by
  obtain ⟨q, hc, -⟩ := h.cut
  have m := List.mem_of_getElem? hf
  have mx := h.ok.sound.max
  obtain ⟨hs, ej⟩ := List.getElem?_eq_some_iff.1 hj
  have e2 (i) : f.pieceAt l.task i = f.piece l.task := by cases f <;> first | exact absurd rfl (hp _) | rfl
  have sz (i) (hi : i ∈ f.sources l.task l.party) : (x.pieceOf f i).length = size.val := by rw [(piece_fits h.ok hc m hi).length, e2, e]
  have a1 := flat_at (x.pieceOf f) _ _ hs; have a2 := flat_le (x.pieceOf f) _ _ hs
  have a3 : (((f.sources l.task l.party).take s.val).map fun i => (x.pieceOf f i).length).sum = size.val * s.val := by
    rw [List.map_congr_left fun i hi => sz i (List.mem_of_mem_take hi)]; simp [min_eq_left hs.le, mul_comm]
  rw [a3, sz _ (List.getElem_mem _)] at a1 a2
  unfold wire.Landed.piece
  refine spec_bind (h.private_at hr hf) fun y hy => ?_
  rw [← hy, bytes_length] at a2
  have := y.property
  have sl : s.val < Usize.max := by
    have : (f.sources l.task l.party).length ≤ 256 := by
      rw [sources_plain hp]
      exact (List.length_filter_le ..).trans (((List.subperm_of_subset (h.ok.senders f m).1 (h.ok.senders f m).2).length_le).trans h.ok.sound.size_le)
    omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have b1 : size.val * i1.val = size.val * s.val + size.val := by rw [hi1]; ring
  step as ⟨i2, hi2⟩
  step as ⟨r, hr', _⟩
  rw [hr', bytes_slice, hy, hi2, hi, b1, Nat.add_sub_cancel_left, a1, ej]
end LandedIs
end Refine.Helped
