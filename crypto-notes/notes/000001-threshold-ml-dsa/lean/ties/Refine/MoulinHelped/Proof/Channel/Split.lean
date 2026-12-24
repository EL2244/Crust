import Refine.MoulinHelped.Proof.Channel.Take
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # Round 4 of resharing, whose sums stand in two fields

The old parties send the first vectors of the sum, and the new parties the last. The model has one field for them, and the
code one for each side. The bytes are the same. -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {early : Bool} {skew : ℕ} {ch : channel.Channel} {H : Here G} {l : Link G} {g : group.Group}
  {A B : Form} {s : List (Party G)} {x : Cut G} {common : Bytes} {d : wire.Landed}

theorem pack_join : ∀ (A B : Form) (z : Vals), MoulinHelped.pack (A ++ B) z = MoulinHelped.pack A z ++ MoulinHelped.pack B (skip A.span z)
  | [], B, z => by rw [show skip (Form.span []) z = z from funext fun i => by simp [skip, Form.span]]; rfl
  | a :: A, B, z => by rw [List.cons_append, MoulinHelped.pack, MoulinHelped.pack, pack_join A B, List.append_assoc, skip_skip, Byte.span_cons]
/-- The reply to fields that hand no piece to a party. -/
theorem cut_quiet {fs : List (MoulinHelped.Field G)} (ok : Fit l fs) (quiet : ∀ f ∈ fs, f.sources l.task l.party = []) (hg : GroupIs g l.task)
    (hs : l.party ∈ partyList l.task) {fields : alloc.vec.Vec wire.Field} (hf : List.Forall₂ (FieldIs l) fields.val fs) {p : Usize}
    (hp : p.val = if role = .follower then (partyList l.task).length else placeOf l.task l.party) (incoming : Slice U8) :
    wire.Landed.cut fields g p incoming ⦃ r => let y := unframe (bytes incoming.val)
      if (cutBy (fs.flatMap (·.common l.task)) y.1).isSome ∧ y.2 = [] then
        ∃ d, r = some d ∧ d.fields = fields ∧ CutIs d.common (fs.map fun f => sizeOf' (f.common l.task)) y.1 else r = none ⦄ := by
  have mx := ok.sound.max; have n := hf.length_eq; have few := ok.few
  let φ (f : MoulinHelped.Field G) : List (Form × ℕ) := []
  let P (v : alloc.vec.Vec pack.Vector) (m : List (Form × ℕ)) := Shaped v.val m ∧ v.val.length ≤ 2 ^ 20
  unfold wire.Landed.cut wire.Landed.cut_loop
  refine spec_bind (parts_spec incoming mx) fun a ⟨s, e, ha, hs', he⟩ => ?_
  step as ⟨s1, h1⟩
  step as ⟨e1, h2⟩
  have h1 : s1 = s := by simpa [ha] using h1
  have h2 : e1 = e := by simpa [ha] using h2
  subst h1 h2
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec pack.Vector) × alloc.vec.Vec (alloc.vec.Vec pack.Vector)) =>
      List.Forall₂ P z.1.val ((fs.take k).map (·.common l.task)) ∧ List.Forall₂ P z.2.val ((fs.take k).map φ))
    (fun z => List.Forall₂ P z.1.val (fs.map (·.common l.task)) ∧ List.Forall₂ P z.2.val (fs.map φ))
    0#usize fields.len _ (by simp) ⟨.nil, .nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨u, v⟩ hi w ⟨h1, h2⟩
    have hi' : i.val < fields.val.length := by simpa using hi
    have F := hf.get hi' (n ▸ hi')
    simp only [List.get_eq_getElem] at F
    have m := List.getElem_mem (n ▸ hi' : i.val < fs.length)
    have l1 := h1.length_eq; have l2 := h2.length_eq
    simp at l1 l2
    simp only [wire.Landed.cut_loop.body, w, bind_tc_ok]
    step as ⟨c, hc⟩
    subst hc
    refine spec_bind (F.common_spec ok m) fun o ho => ?_
    step as ⟨u', hu⟩
    refine spec_bind hg.size_spec fun z hz => ?_
    simp only [List.take_succ_eq_append_getElem (n ▸ hi'), List.map_append]
    have q1 : List.Forall₂ P u'.val ((fs.take i.val).map (·.common l.task) ++ [fs[i.val].common l.task]) :=
      hu ▸ List.rel_append h1 (.cons ⟨ho.1, by omega⟩ .nil)
    split
    · have r : role ≠ .follower := fun r => by rw [if_pos r] at hp; scalar_tac
      step as ⟨c, hc⟩
      subst hc
      refine spec_bind (F.private_spec ok m hg hs (by rw [hp, if_neg r])) fun o' ho' => ?_
      step as ⟨v', hv⟩
      exact ⟨_, rfl, q1, hv ▸ List.rel_append h2 (.cons ⟨by simpa only [φ, quiet _ m, List.map_nil] using ho'.1, by omega⟩ .nil)⟩
    · have r : role = .follower := by_contra fun r => by rw [if_neg r] at hp; have := placeOf_lt hs; scalar_tac
      step as ⟨v', hv⟩
      exact ⟨_, rfl, q1, hv ▸ List.rel_append h2 (.cons ⟨shaped_nil, by simp⟩ .nil)⟩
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
  refine spec_bind (of_spec mx u.deref (by rwa [deref_val]) (by simp; omega) (fit_flat ok fun f m => fit_common ok m) y1) fun o1 ho1 => ?_
  rw [c1, ← List.flatMap_def] at ho1
  have sh : (((bytes incoming.val).drop 4).take k).length < 2 ^ 32 := (List.length_take_le ..).trans_lt k32
  show _ ⦃ r => if (cutBy (fs.flatMap (·.common l.task)) (((bytes incoming.val).drop 4).take k)).isSome ∧ ((bytes incoming.val).drop 4).drop k = [] then
    ∃ d : wire.Landed, r = some d ∧ d.fields = fields ∧ CutIs d.common (fs.map fun f => sizeOf' (f.common l.task)) (((bytes incoming.val).drop 4).take k) else r = none ⦄
  split at ho1
  swap
  · rename_i no
    subst ho1
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    rw [if_neg fun z => no z.1]; trivial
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
  refine spec_bind (of_spec mx v.deref (by rwa [deref_val]) (by simp; omega) (fit_flat ok fun f m => by simp [φ, sizeOf']) y2) fun o2 ho2 => ?_
  have nil (z : Bytes) : (cutBy [] z).isSome ↔ z = [] := ⟨fun u => List.length_eq_zero_iff.1 (cutBy_length u), by rintro rfl; rfl⟩
  rw [c2, show (fs.map φ).flatten = [] by simp [φ]] at ho2
  rw [List.map_map] at hc
  split at ho2
  · rename_i z
    obtain ⟨c', rfl, -⟩ := ho2
    simp only [branch_some, bind_tc_ok, spec_ok]
    rw [if_pos ⟨yes, (nil _).1 z⟩]; exact ⟨_, rfl, rfl, hc⟩
  · rename_i z
    subst ho2
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    rw [if_neg fun u => z ((nil _).2 u.2)]; trivial
/-- The two fields of the code. -/
def twoSums (t : MoulinHelped.Task G) (A B : Form) : List (MoulinHelped.Field G) := [.sum t.partyList A, .sum t.receiverList B]
theorem fit_two (h : Sound l.task) (a : Slim A) (b : Slim B) : Fit l (twoSums l.task A B) := by
  have one {s F} (c : Good l.task s) (e : Slim F) : ((Field.sum s F).senders l.task).Nodup ∧ (Field.sum s F).senders l.task ⊆ partyList l.task := c
  refine ⟨h, by simp [twoSums], ?_, ?_, ?_⟩ <;> simp only [twoSums, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exacts [⟨good_olds, good_news⟩, ⟨none_to, none_to⟩, ⟨fun _ => ⟨a.shape.1, a.shape.2, no_piece⟩, fun _ => ⟨b.shape.1, b.shape.2, no_piece⟩⟩]
/-- The model cuts such a reply just when it has no private part and its common part holds values of the form. -/
theorem cut_one (e : l.fields = [.sum s A]) {c p : Bytes} : (l.cut c p).isSome ↔ (cutBy [(A, 0)] c).isSome ∧ p = [] := by
  rw [cut_isSome, e]
  exact and_congr Iff.rfl ⟨fun u => List.length_eq_zero_iff.1 (by simpa [Field.sources, Field.targets, sizeOf'] using cutBy_length u),
    by rintro rfl; simp [Field.sources, Field.targets]; rfl⟩
theorem cut_one_eq (e : l.fields = [.sum s A]) {c p : Bytes} (hc : l.cut c p = some x) :
    (∃ k, x = ⟨[((.sum s A, k), c)], []⟩) ∧ ∃ z, c = MoulinHelped.pack A z := by
  rw [cut_eq, e, Option.bind_eq_some_iff] at hc
  obtain ⟨q, h1, hc⟩ := hc
  obtain ⟨q', -, rfl⟩ := Option.map_eq_some_iff.1 hc
  have h1 : cutBy [(A, 0)] c = some q := h1
  obtain ⟨q₀, rfl, f⟩ := (cut_isSome_iff _ _).1 (show (cutBy [(A, 0)] c).isSome by rw [h1]; rfl)
  cases f with | cons a r =>
  cases r
  obtain ⟨z, rfl⟩ := FitsPiece.pack a
  rw [cutBy_eq (by rw [h1]; rfl)] at h1
  cases h1
  refine ⟨?_, z, by simp⟩
  cases s <;> simp [keysOf, Field.senders, Field.common, Field.sources, Field.targets, pieces, ← Byte.pack_length A z]
/-- A reply to this round that is cut passes all tests. -/
theorem testAt_one (e : H.l.fields = [.sum s A]) {c p : Bytes} (hc : H.l.cut c p = some x) : H.testAt X c p = .ok x := by
  obtain ⟨⟨k, rfl⟩, -⟩ := cut_one_eq e hc
  simp [Here.testAt, hc, Cut.listed, Here.spoiledAt]
/-- The code's reply holds the common part in two pieces. -/
structure SplitIs (l : Link G) (d : wire.Landed) (A B : Form) (common : Bytes) : Prop where
  fit : Fit l (twoSums l.task A B)
  fields : List.Forall₂ (FieldIs l) d.fields.val (twoSums l.task A B)
  shared : CutIs d.common [A.size, B.size] common
/-- A reply past the first, to the two fields. Each role tests its form alone. -/
theorem ChannelIs.take_split (h : ChannelIs role early skew ch H) (e : H.l.fields = [.sum s (A ++ B)]) (a : Slim A) (b : Slim B)
    (hf : List.Forall₂ (FieldIs H.l) ch.fields.val (twoSums H.l.task A B)) (hn : H.l.n ≠ 0) (hr : H.l.n ≤ H.l.start + 32) (incoming : Slice U8) :
    channel.Channel.take (X := X.ext) ch incoming ⦃ r => let y := unframe (bytes incoming.val)
      (match H.l.cut y.1 y.2 with
        | some x => ∃ d, r.1 = .Ok d ∧ SplitIs H.l d A B y.1 ∧ ChannelIs role early skew r.2 { H with l := H.linkAt X x y.1 }
        | none => r.1 = .Err .Malformed ∧ r.2.round = ch.round) ∧
      Closed r.2 ∧ r.2.session = ch.session ∧ r.2.me = ch.me ∧ r.2.group = ch.group ⦄ := by
  have S := h.group.sound; have ok := fit_two (l := H.l) S a b; have mx := S.max
  have same (y : Bytes) : (cutBy ((twoSums H.l.task A B).flatMap (·.common H.l.task)) y).isSome = (cutBy [(A ++ B, 0)] y).isSome := by
    generalize ch.fields.val = cs at hf
    cases hf with | cons u r => cases r with | cons v r =>
    obtain ⟨_, -, _, eu⟩ := u.entry_zero ok; obtain ⟨_, -, _, ev⟩ := v.entry_zero ok
    have eu := shapes_form.1 eu; have ev := shapes_form.1 ev
    exact (((shaped_form eu).append (shaped_form ev)).2.2 y).symm.trans ((shaped_form (List.rel_append eu ev)).2.2 y)
  have test : channel.Channel.test (X := X.ext) ch incoming ⦃ r => let y := unframe (bytes incoming.val)
      (if (H.l.cut y.1 y.2).isSome then ∃ d, r.1 = .Ok d ∧ SplitIs H.l d A B y.1 else r.1 = .Err .Malformed) ∧
      r.2 = { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } ⦄ := by
    unfold channel.Channel.test
    simp only [take_vec, bind_tc_ok]
    step as ⟨c, hc⟩
    have : c = false := by rw [hc, List.isEmpty_eq_false_iff, ← List.length_pos_iff, hf.length_eq]; simp [twoSums]
    simp only [this, require_eq, bind_tc_ok, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind (cut_quiet (role := role) ok (by simp [twoSums, Field.sources, Field.targets]) h.group h.member hf h.me incoming) fun o ho => ?_
    dsimp only at ho ⊢
    simp only [same, ← cut_one e] at ho
    split at ho
    swap
    · subst ho; exact (spec_ok _).2 ⟨if_neg ‹_› ▸ rfl, rfl⟩
    rename_i yes
    obtain ⟨d, rfl, e1, e2⟩ := ho
    have D : SplitIs H.l d A B (unframe (bytes incoming.val)).1 := ⟨ok, e1 ▸ hf, by simpa [twoSums, Field.common, sizeOf'] using e2⟩
    dsimp only
    refine spec_bind h.group.size_spec fun z hz => ?_
    unfold channel.Channel.pair_keys_due
    simp only [secret_deref, bind_tc_ok]
    step as ⟨k, hk⟩
    refine spec_bind (Pₘ := fun r : wire.Landed × Usize => d = r.1 ∧ r.2.val ≤ d.fields.val.length) (by split <;> simp) ?_
    rintro ⟨d', n⟩ ⟨e', hn'⟩
    obtain rfl : d = d' := e'
    simp only [uncurry_apply_pair] at hn' ⊢
    unfold channel.Channel.test_loop
    refine spec_bind (index_loop _ (fun _ s => s = (true, z)) (fun s => s = (d, true, z)) 0#usize n _ (by simp) rfl ?_ ?_) ?_
    · rintro i it it' _ hi u rfl
      have hi' : i.val < d.fields.val.length := by omega
      have rt : d.fields.val[i.val].route = .Sum := by
        obtain ⟨f, m, F⟩ := forall₂_left D.fields _ (List.getElem_mem hi')
        rw [F.route]; simp only [twoSums, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> rfl
      simp only [channel.Channel.test_loop.body, u, secret_deref, bind_tc_ok]
      step as ⟨f, hf'⟩
      subst hf'
      simp only [route_eq, rt, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair]
      simp
    · rintro it it' _ u rfl
      simp only [channel.Channel.test_loop.body, u, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    rintro _ rfl
    simp only [uncurry_apply_pair, if_true, bind_tc_ok]
    refine spec_bind h.group.size_spec fun z' hz' => ?_
    rw [if_pos (UScalar.eq_of_val_eq (hz.trans hz'.symm)), spec_ok]
    exact ⟨by rw [if_pos yes]; exact ⟨_, rfl, D⟩, rfl⟩
  unfold channel.Channel.take
  refine spec_bind test ?_
  rintro ⟨r, _⟩ ⟨h1, rfl⟩
  dsimp only at h1 ⊢
  cases hc : H.l.cut (unframe (bytes incoming.val)).1 (unframe (bytes incoming.val)).2 with
  | none =>
    obtain rfl : r = .Err .Malformed := by simpa [hc] using h1
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, err_residual]
    exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  | some x =>
    obtain ⟨d, rfl, D⟩ : ∃ d, r = .Ok d ∧ SplitIs H.l d A B _ := by simpa [hc] using h1
    have := h.round; have := h.small
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind D.shared.all_spec fun s hs => spec_bind (chained_spec _ _ (by rw [deref_val]; exact h.tail)) fun v hv => ?_
    step as ⟨i, hi⟩
    refine ⟨⟨_, rfl, D, h.group, h.member, h.me, fun _ => (h.session hn).trans (if_neg hn).symm,
      fun _ => (hv.trans (by rw [hs, h.view hn])).trans (by simp [Here.linkAt, hn]), by show i.val + H.l.start = H.l.n + 1 + 1 + skew; omega,
      h.small, h.keys, h.own, h.runs, h.erased, h.tail⟩, rfl⟩
/-- Vector v of the old parties' sum (n = 0) or of the new parties' sum (n = 1). -/
theorem SplitIs.values {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)} (S : Side L b) (D : SplitIs l d A B common)
    (e : l.fields = [.sum s (A ++ B)]) {p} (hc : l.cut common p = some x) {n v : Usize} {cnt : ℕ} (hn : n.val < 2)
    (hv : (if n.val = 0 then A else B)[v.val]? = some (b, cnt)) (l' : Link G) (w a c) : wire.Landed.values I d n v ⦃ r => HoldsIn L b r.val cnt
      (skip ((if n.val = 0 then 0 else A.span) + Form.span ((if n.val = 0 then A else B).take v.val)) (l'.common x w a c).sum) ⦄ := by
  obtain ⟨⟨k, rfl⟩, z, rfl⟩ := cut_one_eq e hc
  have mx := D.fit.sound.max
  have sum : (l'.common ⟨[((.sum s (A ++ B), k), MoulinHelped.pack (A ++ B) z)], []⟩ w a c).sum = cut (A ++ B).span z := by
    rw [← Byte.unpack_pack]; rfl
  obtain ⟨M, o, f, hM, ho, hf, hs⟩ : ∃ M o f, M = (if n.val = 0 then A else B) ∧ o = (if n.val = 0 then 0 else A.span) ∧
      (twoSums l.task A B)[n.val]? = some (.sum f M) ∧ sliceAt [A.size, B.size] n.val (MoulinHelped.pack (A ++ B) z) = MoulinHelped.pack M (skip o z) := by
    rcases (show n.val = 0 ∨ n.val = 1 by omega) with u | u <;> rw [u, pack_join]
    · exact ⟨A, 0, _, rfl, rfl, rfl, by simp [sliceAt, ← Byte.pack_length A z, show skip 0 z = z from funext fun i => by simp [skip]]⟩
    · exact ⟨B, _, _, rfl, rfl, rfl, by simp [sliceAt, ← Byte.pack_length A z, ← Byte.pack_length B (skip A.span z)]⟩
  rw [← hM] at hv
  rw [← hM, ← ho, sum]
  obtain ⟨hn', F'⟩ := forall₂_at D.fields hf
  obtain ⟨j, -, hp, ee⟩ := F'.entry_zero D.fit
  have sm := (D.fit.small _ (List.mem_of_getElem? hf) j).2.1
  rw [show entryShape l.task l.n j (.sum f M) = M.map .inl from rfl, shapeSize_form] at sm
  unfold wire.Landed.values
  step as ⟨c', hc'⟩
  subst hc'
  step as ⟨form, hform⟩
  have hform : form = d.fields.val[n.val].entry.val[0] := hform
  refine vector_at (L := L) mx (hform ▸ shapes_form.1 ee) sm hv (spec_mono (D.shared.at_spec (by simpa using hn)) fun _ u => u.trans hs)
    fun s2 l2 l3 hq => spec_mono (S.read_spec s2 l2 (by omega)) fun _ u => (hq u).congr fun m hm => ?_
  have big : (A ++ B)[(if n.val = 0 then 0 else A.length) + v.val]? = some (b, cnt) ∧
      Form.span ((A ++ B).take ((if n.val = 0 then 0 else A.length) + v.val)) = o + Form.span (M.take v.val) := by
    have lt := (List.getElem?_eq_some_iff.1 hv).1
    subst hM ho
    split_ifs at * <;> simp_all [List.getElem?_append_left, List.take_append, Form.span, List.take_of_length_le, lt.le]
  rw [Byte.unpack_pack, (pack_at M _ v.val hv).2.2 m hm, skip_skip, ← big.2, (pack_at _ z _ big.1).2.2 m hm]
/-- send gives the entry of the party's side. -/
theorem ChannelIs.send_split (h : ChannelIs role early skew ch H) (a : Slim A) (b : Slim B) {c₀ c₁ : wire.Field} {e₀ e₁ : alloc.vec.Vec U8}
    {m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)} (h1 : m.1.val = [c₀, c₁]) (h2 : m.2.val = [e₀, e₁])
    (hf : List.Forall₂ (FieldIs H.l) m.1.val (twoSums H.l.task A B)) (h0 : role ≠ .follower → if H.l.party ∈ H.l.task.parties then e₀.val.length = A.size
      else e₁.val.length = B.size) : channel.Channel.send (X := X.ext) ch m ⦃ r =>
      bytes r.1.val = (if role = .follower then [] else if H.l.party ∈ H.l.task.parties then bytes e₀.val else bytes e₁.val) ∧
        r.2 = { ch with fields := m.1, listed := m.2 } ⦄ := by
  obtain ⟨fields, entries⟩ := m
  dsimp only at h1 h2 hf
  have S := h.group.sound; have ok := fit_two (l := H.l) S a b; have mx := S.max
  have sa := a.size; have sb := b.size
  have side : H.l.party ∈ H.l.task.receiverList ↔ H.l.party ∉ H.l.task.parties := ⟨fun u v => disjoint_left.1 (disjoint_old_new S.task) v (mem_news.1 u),
    fun u => mem_news.2 ((mem_partiesOf.1 h.member).resolve_left u)⟩
  let σ (i : ℕ) : Bytes := if role ≠ .follower ∧ (H.l.party ∈ H.l.task.parties ↔ i = 0) then bytes (if i = 0 then e₀ else e₁).val else []
  unfold channel.Channel.send channel.Channel.send_loop
  simp only [secret_new, secret_deref, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U8) => z.val.length ≤ k * 2 ^ 41 ∧ bytes z.val = (List.range k).flatMap σ)
    (fun r : channel.Channel × alloc.vec.Vec U8 => r.1 = ch ∧ bytes r.2.val = (List.range 2).flatMap σ) 0#usize fields.len _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' z hi u ⟨j1, j2⟩
    have hi' : i.val < fields.val.length := by simpa using hi
    have i2 : i.val < 2 := by simpa [h1] using hi'
    obtain ⟨f, M, hfi, side', len⟩ : ∃ f M, (twoSums H.l.task A B)[i.val]? = some (.sum f M) ∧ (H.l.party ∈ f ↔ (H.l.party ∈ H.l.task.parties ↔ i.val = 0)) ∧
        (role ≠ .follower → H.l.party ∈ f → (if i.val = 0 then e₀ else e₁).val.length = M.size ∧ M.size ≤ 2 ^ 32) := by
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with v | v <;> rw [v]
      · exact ⟨_, A, rfl, by simp [mem_olds], fun r o => ⟨by simpa [mem_olds.1 o] using h0 r, by omega⟩⟩
      · exact ⟨_, B, rfl, by simp [side], fun r o => ⟨by simpa [side.1 o] using h0 r, by omega⟩⟩
    obtain ⟨_, F⟩ := forall₂_at hf hfi
    have m := List.mem_of_getElem? hfi
    have ee : entries.val[i.val]'(by simpa [h2] using i2) = if i.val = 0 then e₀ else e₁ := by
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with v | v <;> simp [h2, v]
    simp only [channel.Channel.send_loop.body, u, secret_deref, bind_tc_ok]
    step as ⟨c, hc⟩
    subst hc
    have ie : alloc.vec.Vec.index_usize (α := secret.Secret (alloc.vec.Vec U8)) entries i = .ok (if i.val = 0 then e₀ else e₁) :=
      ee ▸ vec_at' entries i (by simpa [h2] using i2)
    simp only [vec_at' fields i hi', ie, bind_tc_ok]
    clear ie
    generalize fields.val[i.val] = c at F
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [σ, ← side']
    generalize (if i.val = 0 then e₀ else e₁) = e at len
    refine spec_bind (h.among (ok.senders _ m).2 (by rw [deref_val]; exact F.senders)) fun q hq => ?_
    split
    · have r : role ≠ .follower ∧ H.l.party ∈ f := of_decide_eq_true (hq ▸ ‹q = true›)
      obtain ⟨el, sm⟩ := len r.1 r.2
      refine spec_bind (F.sent_spec ok m h.member (h.me_eq r.1)) fun v hv => ?_
      rw [if_pos (show H.l.party ∈ (Field.sum f M).senders H.l.task from r.2)] at hv
      have sz : shapeSize (List.replicate (if routeOf (Field.sum f M) = .Hand then ((Field.sum f M).targets H.l.task H.l.party).length else 1)
        (entryShape H.l.task H.l.n H.l.party (.sum f M))).flatten = M.size := by simp [routeOf, entryShape, shapeSize_form]
      refine spec_bind (ShapesAre.len_spec (v := v.deref) (by rwa [deref_val]) (by omega)) fun k hk => ?_
      have : alloc.vec.Vec.len e = k := UScalar.eq_of_val_eq (by rw [hk, sz, ← el]; simp)
      simp only [massert, this, if_true, bind_tc_ok]
      refine spec_bind (Code.secret_extend_spec z _ (by rw [deref_val]; omega)) fun z1 hz1 => ?_
      rw [deref_val] at hz1
      refine spec_bind (F.tags_spec ok m h.member (h.me_eq r.1)) fun k' hk' => ?_
      rw [if_neg (by simp [isTagged])] at hk'
      rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hz1]; simp; omega, by rw [hz1, bytes_append, j2, if_pos r]⟩
    · have r : ¬ (role ≠ .follower ∧ H.l.party ∈ f) := fun w => ‹¬ q = true› (hq ▸ decide_eq_true w)
      exact (spec_ok _).2 ⟨_, rfl, j1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), by rw [j2, if_neg r, List.append_nil]⟩
  · rintro it it' z u ⟨-, j2⟩
    simp only [channel.Channel.send_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [h1] using j2⟩
  · rintro ⟨c, z⟩ ⟨rfl, j2⟩
    step as ⟨v, hv⟩
    rw [hv, deref_val, j2]
    by_cases r : role = .follower <;> by_cases o : H.l.party ∈ H.l.task.parties <;> simp [σ, r, o, List.range_succ]
end Refine.Helped
