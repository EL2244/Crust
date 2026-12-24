import Refine.MoulinHelpedSealed.Inner.Quiet
open Common MoulinMajority MoulinHelped
/-! # The tests on the first reply, whose one field holds the nonces -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep Refine.Helped.Circ
variable {G : Setup} {X : Tables} {H : Here G} {ch : channel.Channel} {l : Link G} {g : group.Group} {x : Cut G} {R : List (Party G)}

/-- The reply cut by the one field c. -/
structure OneCut (l : Link G) (c : wire.Field) (d : wire.Landed) (common : Bytes) : Prop where
  fields : d.fields.val = [c]
  shared : CutIs d.common [sizeOf' ((Field.nonces : MoulinHelped.Field G).common l.task)] common
theorem cut_one (ok : RoundOk l) (hg : GroupIs g l.task) (hs : l.party ∈ partyList l.task) (fs : l.fields = [.nonces, .octets R])
    {fields : alloc.vec.Vec wire.Field} {c : wire.Field} (hf : fields.val = [c]) (F : FieldIs l c .nonces) {p : Usize}
    (hp : p.val = placeOf l.task l.party) (incoming : Slice U8) : wire.Landed.cut fields g p incoming ⦃ r =>
      match l.cut ((bytes incoming.val |>.drop 4).take (integer ((bytes incoming.val).take 4)))
        ((bytes incoming.val |>.drop 4).drop (integer ((bytes incoming.val).take 4))) with
      | some _ => ∃ d, r = some d ∧ OneCut l c d ((bytes incoming.val |>.drop 4).take (integer ((bytes incoming.val).take 4)))
      | none => r = none ⦄ := by
  have mx := ok.sound.max
  have m : (Field.nonces : MoulinHelped.Field G) ∈ l.fields := by simp [fs]
  let A : List (Form × ℕ) := (Field.nonces : MoulinHelped.Field G).common l.task
  let B : List (Form × ℕ) := ((Field.nonces : MoulinHelped.Field G).sources l.task l.party).map ((Field.nonces : MoulinHelped.Field G).pieceAt l.task ·)
  have eA : l.fields.flatMap (·.common l.task) = [A].flatten := by simp [fs, A, Field.common]
  have eB : (l.fields.flatMap fun f => (f.sources l.task l.party).map (f.pieceAt l.task ·)) = [B].flatten := by
    simp [fs, B, Field.sources, Field.targets]
  let P (v : alloc.vec.Vec pack.Vector) (m : List (Form × ℕ)) := Shaped v.val m ∧ v.val.length ≤ 2 ^ 20
  unfold wire.Landed.cut wire.Landed.cut_loop
  refine spec_bind (parts_spec incoming mx) fun a ⟨s, e, ha, hs', he⟩ => ?_
  step as ⟨s1, h1⟩
  step as ⟨e1, h2⟩
  have h1 : s1 = s := by simpa [ha] using h1
  have h2 : e1 = e := by simpa [ha] using h2
  subst h1 h2
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec pack.Vector) × alloc.vec.Vec (alloc.vec.Vec pack.Vector)) =>
      List.Forall₂ P z.1.val ([A].take k) ∧ List.Forall₂ P z.2.val ([B].take k))
    (fun z => List.Forall₂ P z.1.val [A] ∧ List.Forall₂ P z.2.val [B])
    0#usize fields.len _ (by simp) ⟨.nil, .nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨u, v⟩ hi w ⟨h1, h2⟩
    have hi' : i.val < fields.val.length := by simpa using hi
    have i0 : i.val = 0 := by simpa [hf] using hi'
    have ec : fields.val[i.val] = c := by simp [hf]
    rw [i0] at h1 h2
    have l1 : u.val = [] := by simpa using h1
    have l2 : v.val = [] := by simpa using h2
    simp only [wire.Landed.cut_loop.body, w, bind_tc_ok, Std.uncurry_apply_pair]
    rw [vec_at fields i hi', ec]
    simp only [bind_tc_ok]
    refine spec_bind (F.common_spec ok m) fun o ho => spec_bind (push_eq _ _ (by simp [l1])) fun u' hu => spec_bind hg.size_spec fun z hz => ?_
    have := placeOf_lt hs
    rw [if_pos (by scalar_tac)]
    refine spec_bind (F.private_spec ok m hg hs hp) fun o' ho' => spec_bind (push_eq _ _ (by simp [l2])) fun v' hv => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hu, l1, i0]; exact .cons ⟨ho.1, by omega⟩ .nil
    · rw [hv, l2, i0]; exact .cons ⟨ho'.1, by omega⟩ .nil
  · rintro it it' ⟨u, v⟩ w hz
    simp only [wire.Landed.cut_loop.body, w, bind_tc_ok]
    rw [List.take_of_length_le (by simp [hf]), List.take_of_length_le (by simp [hf])] at hz
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
  rintro ⟨u, v⟩ ⟨h1, h2⟩
  set k := integer ((bytes incoming.val).take 4)
  step as ⟨y1, hy1, _⟩
  have c1 : bytes y1.val = ((bytes incoming.val).drop 4).take k := by
    rw [hy1, bytes_slice, he, hs', Nat.add_sub_cancel_left]
    rcases le_total incoming.val.length 4 with c | c
    · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simpa)]; simp
    · rw [min_eq_right c, List.take_eq_take_iff]; simp
  have sA := size_common ok m; have sB := size_private ok m l.party
  refine spec_bind (of_spec mx u.deref (ls := [A]) (by rwa [deref_val]) (by simp) (by simp only [List.flatten_singleton]; exact sA.trans (by norm_num)) y1)
    fun o1 ho1 => ?_
  rw [c1, ← eA] at ho1
  split at ho1
  swap
  · rename_i no
    subst ho1
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    cases hc : l.cut _ _
    · trivial
    · exact absurd ((cut_isSome l _ _).1 (by rw [hc]; rfl)).1 no
  rename_i yes
  obtain ⟨c0, rfl, hc⟩ := ho1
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
  refine spec_bind (of_spec mx v.deref (ls := [B]) (by rwa [deref_val]) (by simp) (by simp only [List.flatten_singleton]; exact sB.trans (by norm_num)) y2)
    fun o2 ho2 => ?_
  rw [c2, ← eB] at ho2
  split at ho2
  · rename_i z
    obtain ⟨c', rfl, -⟩ := ho2
    simp only [branch_some, bind_tc_ok, spec_ok]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((cut_isSome l _ _).2 ⟨yes, z⟩)
    rw [hx]
    exact ⟨_, rfl, hf, hc⟩
  · rename_i z
    subst ho2
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    cases hx : l.cut _ _
    · trivial
    · exact absurd ((cut_isSome l _ _).1 (by rw [hx]; rfl)).2 z
variable {c : wire.Field} {d : wire.Landed} {common q : Bytes}
theorem OneCut.at (h : OneCut l c d common) (ok : RoundOk l) (fs : l.fields = [.nonces, .octets R]) (hc : l.cut common q = some x) {n : Usize} (hn : n.val = 0) :
    d.common.at n ⦃ r => bytes r.val = ((partyList l.task).map x.bytes).flatten ⦄ := by
  refine spec_mono (h.shared.at_spec (by simp [hn])) fun r e => ?_
  have := listed_slice ok hc (n := 0) (f := .nonces) (by simp [fs]) rfl
  rw [e, hn]
  refine Eq.trans ?_ this
  simp [sliceAt, commonSizes, fs]
theorem OneCut.entry (h : OneCut l c d common) (ok : RoundOk l) (fs : l.fields = [.nonces, .octets R]) (F : FieldIs l c .nonces) (hc : l.cut common q = some x)
    {n p : Usize} (hn : n.val = 0) {j : Party G} (hj : j ∈ partyList l.task) (e : p.val = placeOf l.task j) : d.entry n p ⦃ r => bytes r.val = x.bytes j ⦄ := by
  have m : (Field.nonces : MoulinHelped.Field G) ∈ l.fields := by simp [fs]
  have hat := h.at ok fs hc hn
  have hl : isListed (Field.nonces : MoulinHelped.Field G) := rfl
  have sd : (Field.nonces : MoulinHelped.Field G).senders l.task = partyList l.task := rfl
  generalize (Field.nonces : MoulinHelped.Field G) = f at m F hl sd
  rw [← sd] at hj hat
  have mx := ok.sound.max
  obtain ⟨n1, n2⟩ := F.from_length ok m
  obtain ⟨s1, s2⟩ := ok.senders f m
  have hi := List.idxOf_lt_length_of_mem hj
  have sz (i) (hi : i ∈ f.senders l.task) := bytes_size ok hc m hl hi
  have ec : d.fields.val[n.val]'(by simp [h.fields, hn]) = c := by simp [h.fields]
  unfold wire.Landed.entry wire.Landed.entry_loop
  rw [vec_at d.fields n (by simp [h.fields, hn]), ec, bind_tc_ok]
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
  refine spec_bind hat fun s hs => ?_
  rw [← List.flatMap_def] at hs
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
/-- The tests leave the channel as it was, but closed. -/
theorem test_first (h : ChannelIs .live false 0 (bareCh ch) H) (fl : Flies .live H) (fs : H.l.fields = [.nonces, .octets R]) {e : alloc.vec.Vec U8}
    (hf : ch.fields.val = [c]) (he : ch.listed.val = [e]) (F : FieldIs H.l c .nonces) (ee : bytes e.val = H.l.nonce) (incoming : Slice U8) :
    channel.Channel.test (X := X.ext) ch incoming ⦃ r => r.2 = { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } ∧
      match H.testAt X (unframe (bytes incoming.val)).1 (unframe (bytes incoming.val)).2 with
      | .error (a, w) => ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok _ => ∃ d, r.1 = .Ok d ∧ OneCut H.l c d (unframe (bytes incoming.val)).1 ⦄ := by
  have ok := fl.ok; have S := ok.sound
  have hg : GroupIs ch.group H.l.task := h.group
  have me : ch.me.val = placeOf H.l.task H.l.party := h.me_eq (by simp)
  unfold channel.Channel.test
  simp only [take_vec, bind_tc_ok]
  step as ⟨b, hb⟩
  have : b = false := by simp [hb, hf]
  simp only [this, require_eq, bind_tc_ok, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (cut_one ok hg h.member fs hf F me incoming) fun o ho => ?_
  change (match H.l.cut (unframe (bytes incoming.val)).1 (unframe (bytes incoming.val)).2 with
    | some _ => ∃ d, o = some d ∧ OneCut H.l c d (unframe (bytes incoming.val)).1 | none => o = none) at ho
  generalize unframe (bytes incoming.val) = y at ho ⊢
  cases hc : H.l.cut y.1 y.2 with
  | none =>
    rw [hc] at ho; subst ho
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    simp only [Here.testAt, hc]; exact ⟨_, rfl, fun _ => rfl⟩
  | some x =>
  rw [hc] at ho
  obtain ⟨d, rfl, D⟩ := ho
  dsimp only
  refine spec_bind hg.size_spec fun z hz => ?_
  unfold channel.Channel.pair_keys_due
  simp only [Moulin.secret_deref, bind_tc_ok]
  step as ⟨u, hu⟩
  have k := h.keys
  have := placeOf_lt h.member
  rw [if_pos rfl] at k
  have k1 : ch.pair_keys.val.length = 64 * (partyList H.l.task).length := k.1
  have : u = false := by rw [hu, decide_eq_false_iff_not, ← ne_eq, ← List.length_pos_iff]; omega
  simp only [this, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, bind_tc_ok]
  have none' (j) : j ∉ H.spoiledAt X x := fun hj => by
    obtain ⟨f, m, -, b⟩ := (mem_spoiled ok hc).1 hj
    rw [fs] at m; simp at m; rcases m with rfl | rfl <;> exact b
  have least : Least H.l.task (· ∈ H.spoiledAt X x) z.val := ⟨.inl hz, hz.le, fun j hj => absurd hj (none' j)⟩
  have own : (∀ f ∈ H.l.fields, isListed f → H.l.party ∈ f.senders H.l.task → x.bytes H.l.party = H.entryAt X H.l.last f) ↔ x.bytes H.l.party = H.l.nonce := by
    have all : H.l.party ∈ (Field.nonces : MoulinHelped.Field G).senders H.l.task := h.member
    simp [fs, isListed, all, Here.entryAt]
  unfold channel.Channel.test_loop
  refine spec_bind (index_loop _ (fun k (s : Bool × Usize) => (s.1 = true ↔ (k ≠ 0 → x.bytes H.l.party = H.l.nonce)) ∧ s.2 = z)
    (fun r : wire.Landed × Bool × Usize => r.1 = d ∧ (r.2.1 = true ↔ x.bytes H.l.party = H.l.nonce) ∧ r.2.2 = z) 0#usize d.fields.len _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨kept, b⟩ hi w ⟨h1, h2⟩
    have hi' : i.val < d.fields.val.length := by simpa using hi
    have i0 : i.val = 0 := by simpa [D.fields] using hi'
    have ec : d.fields.val[i.val] = c := by simp [D.fields]
    have hl : i.val < ch.listed.val.length := by simp [he, i0]
    have ie : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (secret.Secret (alloc.vec.Vec U8))) ch.listed i = .ok e :=
      (vec_at ch.listed i hl).trans (by simp [he])
    obtain rfl : kept = true := by simpa [i0] using h1
    dsimp only at h2; subst h2
    simp only [channel.Channel.test_loop.body, w, Moulin.secret_deref, bind_tc_ok, Std.uncurry_apply_pair]
    rw [vec_at d.fields i hi', ec, ie]
    simp only [bind_tc_ok, route_eq, F.route, routeOf, reduceCtorEq,
      decide_true, decide_false, if_true, if_false, Bool.false_eq_true, bind_assoc_eq]
    refine spec_bind (show channel.Channel.among _ c.from.deref ⦃ _ ⦄ from
      h.among (ls := partyList H.l.task) (fun _ m => m) (by rw [deref_val]; exact F.senders)) fun b1 hb1 => ?_
    rw [if_pos (by rw [hb1]; exact decide_eq_true ⟨by simp, h.member⟩)]
    simp only [bind_assoc_eq, bind_tc_ok]
    refine spec_bind (D.entry ok fs F hc i0 h.member me) fun s hs => spec_bind (same_spec _ _) fun b2 hb2 => ?_
    simp only [Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hb2, hs, deref_val, ee]; simp, rfl⟩
  · rintro it it' ⟨kept, b⟩ w ⟨h1, h2⟩
    simp only [channel.Channel.test_loop.body, w, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [D.fields] using h1, h2⟩
  rintro ⟨_, kept, bl⟩ ⟨rfl, h1, h2⟩
  obtain rfl : bl = z := h2
  simp only [uncurry_apply_pair, testAt_cases fl hc least, own, ← h1]
  cases kept
  · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Names]
  simp only [if_true, not_true_eq_false, if_false, bind_tc_ok]
  refine spec_bind hg.size_spec fun z' hz' => ?_
  rw [if_pos (UScalar.eq_of_val_eq (hz.trans hz'.symm)), spec_ok, List.getElem?_eq_none hz.ge]
  exact ⟨rfl, _, rfl, D⟩
end Refine.Helped.Shut
