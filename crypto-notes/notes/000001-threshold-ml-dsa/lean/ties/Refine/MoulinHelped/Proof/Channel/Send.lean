import Refine.MoulinHelped.Proof.Channel.Keys
open Common Refine.Moulin MoulinHelped
/-! # Sending a message -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {early : Bool} {skew : ℕ} {ch : channel.Channel} {H : Here G}

/-- The message of a role: a replay has zeros for tags, and a follower sends nothing. -/
def sentAt (X : Tables) (role : Role) (H : Here G) (b : Message G) : Bytes := match role with
  | .live => H.messageAt X b
  | .replay => (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap fun f =>
      H.entryAt X b f ++ List.replicate (if isTagged f then 32 * (f.targets H.l.task H.l.party).length else 0) 0
  | .follower => []
/-- The entries of bytes have the lengths of their forms: the nonce, the ciphertexts and the seeds. Entries of values always do. -/
def Here.Sized (X : Tables) (H : Here G) : Prop := ∀ f ∈ H.l.fields, H.l.party ∈ f.senders H.l.task → (f matches .nonces | .ciphertexts .. | .octets _) →
  (H.entryAt X H.l.last f).length = (if routeOf f = .Hand then (f.targets H.l.task H.l.party).length else 1) * shapeSize (entryShape H.l.task H.l.n H.l.party f)
theorem sized_of_values (h : ∀ f ∈ H.l.fields, ¬ (f matches .nonces | .ciphertexts .. | .octets _)) : H.Sized X := fun f hf _ hm => absurd hm (h f hf)
theorem ChannelIs.tag_spec (h : ChannelIs .live early skew ch H) (hn : H.l.n ≠ 0) (hk : H.Keyed) {w : String} {called : Slice U8}
    (hw : bytes called.val = text w ++ H.l.picks) {i j : Party G} (hi : i ∈ partyList H.l.task) (hj : j ∈ partyList H.l.task) (hne : i ≠ j)
    (hs : i = H.l.party ∨ j = H.l.party) {p q : Usize} (ep : p.val = placeOf H.l.task i) (eq : q.val = placeOf H.l.task j) (y : Slice U8) :
    channel.Channel.tag (X := X.ext) ch called p q y ⦃ r => bytes r.val = H.tagAt X w i j (bytes y.val) ⦄ := by
  have k := h.keys; have := placeOf_lt h.member
  rw [if_pos rfl] at k
  have me := h.me_eq (by simp)
  unfold channel.Channel.tag
  simp only [secret_deref, bind_tc_ok]
  step as ⟨c, hc⟩
  rw [if_neg (by rw [hc, List.isEmpty_iff, ← List.length_eq_zero_iff]; omega)]
  refine spec_bind (Pₘ := fun o : Usize => o.val = placeOf H.l.task (if i = H.l.party then j else i)) ?_ fun o ho => ?_
  · by_cases e : i = H.l.party
    · rw [if_pos (UScalar.eq_of_val_eq (by rw [ep, me, e])), spec_ok, if_pos e, eq]
    · rw [if_neg fun u => e (placeOf_inj hi (by rw [← ep, u, me])), spec_ok, if_neg e, ep]
  refine spec_bind (h.group.part_spec hi ep) fun u hu => spec_bind (h.group.part_spec hj eq) fun v hv => ?_
  have m : (if i = H.l.party then j else i) ∈ partyList H.l.task ∧ (if i = H.l.party then j else i) ≠ H.l.party := by
    split
    · exact ⟨hj, fun u => hne (by rw [u]; assumption)⟩
    · exact ⟨hi, ‹_›⟩
  have _ := hs
  refine spec_bind (h.pair_key_spec m.1 m.2 (hk _ m.1 m.2) ho) fun z ez => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (X.prf_spec z label_echo _) fun s hs => spec_bind (hs.at.bytes 32#usize (by simp)) fun a ha => (spec_ok _).2 ?_
  rw [Here.tagAt, Link.tagged]
  simpa [parts, ez, hu, hv, hw, h.view hn] using ha.1
theorem tag_zero (hk : (show alloc.vec.Vec U8 from ch.pair_keys).val = []) (called p q y) :
    channel.Channel.tag (X := X.ext) ch called p q y ⦃ r => bytes r.val = List.replicate 32 0 ⦄ := by
  unfold channel.Channel.tag
  simp only [secret_deref, bind_tc_ok]
  step as ⟨c, hc⟩
  rw [if_pos (by simp [hc, hk]), spec_ok]; simp [bytes, byte]
/-- The tags of a role on the field f. -/
def tagsAs (X : Tables) (role : Role) (H : Here G) (f : MoulinHelped.Field G) : Bytes :=
  if role = .live then H.tagsAt X H.l.last f else List.replicate (if isTagged f then 32 * (f.targets H.l.task H.l.party).length else 0) 0
theorem entry_size (hz : H.Sized X) {f : MoulinHelped.Field G} (hf : f ∈ H.l.fields) (hs : H.l.party ∈ f.senders H.l.task)
    (hn : ∀ s F, .sum s F ∈ H.l.fields → H.l.task.receivers = ∅) : (H.entryAt X H.l.last f).length = shapeSize (List.replicate (if routeOf f = .Hand then (f.targets H.l.task H.l.party).length else 1)
      (entryShape H.l.task H.l.n H.l.party f)).flatten := by
  have rep (n : ℕ) (s : List Shape) : shapeSize (List.replicate n s).flatten = n * shapeSize s := by
    induction n with
    | zero => simp [shapeSize]
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, shapeSize_append, ih]; ring
  rw [rep]
  cases f
  case nonces => exact hz _ hf hs rfl
  case ciphertexts => exact hz _ hf hs rfl
  case octets => exact hz _ hf hs rfl
  case word => cases hs
  case image => cases hs
  case clear => cases hs
  case deal => simp [Here.entryAt, routeOf, entryShape, shapeSize_form, List.length_flatMap, Byte.pack_length _ _]
  case packed => simp [Here.entryAt, routeOf, entryShape, shapeSize, List.length_flatMap, Byte.pack_length _ _, packing, Function.comp_def]; split <;> simp [Function.comp_def]
  case batched => simp [Here.entryAt, routeOf, entryShape, shapeSize, Byte.pack_length _ _]
  case sum => simp [Here.entryAt, routeOf, entryShape, shapeSize_form, Byte.pack_length _ _, hn _ _ hf]
  all_goals simp [Here.entryAt, routeOf, entryShape, shapeSize_form, Byte.pack_length _ _]
theorem vec_at {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val] ⦄ := by step as ⟨x, hx⟩; exact hx
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this
  exact e
theorem vec_at' {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val] := by
  rw [← vec_at v i h, alloc.vec.Vec.index_slice_index]
theorem row_slice (rows : alloc.vec.Vec U8) («to» : alloc.vec.Vec Usize) (row k : Usize) (hq : k.val < «to».val.length)
    (h : row.val * («to».val[k.val].val + 1) ≤ rows.val.length) : (do
      let i6 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) «to» k
      let i7 ← row * i6
      let i8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) «to» k
      let i9 ← i8 + 1#usize
      let i10 ← row * i9
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) rows { start := i7, «end» := i10 }) ⦃ s =>
        bytes s.val = ((bytes rows.val).drop (row.val * «to».val[k.val].val)).take row.val ⦄ ∨ «to».val[k.val].val = Usize.max := by
  by_cases c : «to».val[k.val].val = Usize.max
  · exact .inr c
  left
  have := rows.property
  simp only [vec_at _ _ hq, bind_tc_ok]
  generalize «to».val[k.val] = p at *
  rw [Nat.mul_succ] at h
  step as ⟨i7, h7⟩
  step as ⟨i9, h9⟩
  have b9 : row.val * i9.val = row.val * p.val + row.val := by rw [h9]; ring
  step as ⟨i10, h10⟩
  step as ⟨s, hs, _⟩
  rw [hs, bytes_slice, h10, h7, b9, Nat.add_sub_cancel_left]
theorem ChannelIs.tags_spec (h : ChannelIs role early skew ch H) (hf : Flies role H) (hr : role ≠ .follower) {c : wire.Field} {f : MoulinHelped.Field G}
    (m : f ∈ H.l.fields) (F : FieldIs H.l c f) (ht : isTagged f) {e : Slice U8} (he : bytes e.val = H.entryAt X H.l.last f)
    (msg : alloc.vec.Vec U8) (hl : msg.val.length ≤ 2 ^ 60) :
    channel.Channel.tags (X := X.ext) ch c e msg ⦃ r => bytes (show alloc.vec.Vec U8 from r).val = bytes msg.val ++ tagsAs X role H f ⦄ := by
  have ok := hf.ok; have S := ok.sound; have mx := S.max; have me := h.me_eq hr
  obtain ⟨hq, et⟩ := F.to_at h.member me
  obtain ⟨t1, t2, t3⟩ := ok.targets f m H.l.party
  have tl := FieldIs.targets_le ok m H.l.party
  have lt : c.to.val[ch.me.val].val.length = (f.targets H.l.task H.l.party).length := by simpa [placesOf] using congrArg List.length et
  have ol := h.group.old_length; have o1 := S.olds_pos; have o2 := S.olds_le
  let y (j : Party G) : Bytes := match f with
    | .batched _ x => MoulinHelped.pack [(x.1, H.l.task.groups x.2)] (codeword H.l.task.f (MoulinMajority.cut (span x) H.l.last.toCoordinator) (G.point j)) | _ => H.entryAt X H.l.last f
  let w : String := match f with | .echo w .. | .batched w _ => w | _ => ""
  have called : bytes c.name.val = text w ++ H.l.picks := by have := F.called; cases f <;> first | exact this | cases ht
  let τ (j : Party G) : Bytes := if role = .live then H.tagAt X w H.l.party j (y j) else List.replicate 32 0
  have all : tagsAs X role H f = (f.targets H.l.task H.l.party).flatMap τ := by
    unfold tagsAs
    by_cases r : role = .live
    · simp only [τ, if_pos r]
      cases f <;> first | rfl | cases ht
      refine List.flatMap_congr fun j hj => ?_
      simp only [y, w]
      rw [← hf.spread r _ _ m j (mem_olds.1 (List.mem_of_mem_erase hj))]; rfl
    · simp only [τ, if_neg r, if_pos ht]
      induction f.targets H.l.task H.l.party with
      | nil => rfl
      | cons a l ih => rw [List.flatMap_cons, ← ih, List.length_cons, Nat.mul_succ, add_comm, List.replicate_add]
  unfold channel.Channel.tags channel.Channel.tags_loop
  step as ⟨«to», hto⟩
  rw [route_eq, F.route, bind_tc_ok]
  refine spec_bind (Pₘ := fun rows : alloc.vec.Vec U8 => ∃ n, rows.val.length = n * H.l.task.partyList.length ∧ (routeOf f = .Spread →
    ∀ j ∈ f.targets H.l.task H.l.party, placeOf H.l.task j < H.l.task.partyList.length ∧ ((bytes rows.val).drop (n * placeOf H.l.task j)).take n = y j)) ?_ ?_
  · by_cases r : routeOf f = .Spread
    · obtain ⟨v, x, rfl⟩ : ∃ v x, f = .batched v x := by cases f <;> first | exact ⟨_, _, rfl⟩ | cases r
      rw [if_pos (by simpa using r)]
      refine spec_mono (field_spread_spec ok m F h.group he) fun rows hrows => ⟨Form.size [(x.1, H.l.task.groups x.2)], ?_, fun _ j hj => ?_⟩
      · rw [← bytes_length, hrows, List.length_flatMap]; simp [Byte.pack_length _ _, mul_comm]
      · have mj := mem_olds.1 (List.mem_of_mem_erase hj)
        have pj := (S.place_old (t2 hj)).2 mj
        have a := flat_at y H.l.task.partyList _ pj
        have ej : H.l.task.partyList[placeOf H.l.task j] = j := by
          have := party_at (t2 hj)
          rw [partyList, List.getElem?_append_left pj] at this
          exact (List.getElem?_eq_some_iff.1 this).2
        simp only [ej, y, Byte.pack_length _ _, List.map_const', List.sum_replicate, List.length_take, min_eq_left pj.le, smul_eq_mul] at a
        exact ⟨pj, by rw [hrows, mul_comm]; exact a⟩
    · rw [if_neg (by simpa using r)]; exact (spec_ok _).2 ⟨0, by simp, fun u => absurd u r⟩
  rintro rows ⟨n, r1, r2⟩
  simp only [secret_deref, bind_tc_ok]
  step as ⟨row, hrow⟩
  have erow : row.val = n := by rw [hrow]; simp [r1, ol, Nat.mul_div_cancel _ (show 0 < H.l.task.partyList.length by omega)]
  refine index_loop _ (fun k (z : alloc.vec.Vec U8) => z.val.length = msg.val.length + 32 * k ∧
    bytes z.val = bytes msg.val ++ ((f.targets H.l.task H.l.party).take k).flatMap τ) _ 0#usize «to».len _ (by simp) (by simp) ?_ ?_
  · rintro k it it' z hk u ⟨h1, h2⟩
    have hq : k.val < «to».val.length := by simpa using hk
    have hq' : k.val < (f.targets H.l.task H.l.party).length := by rw [← lt, ← hto]; exact hq
    have ey : «to».val[k.val].val = placeOf H.l.task (f.targets H.l.task H.l.party)[k.val] := by
      have := congrArg (·[k.val]?) (hto ▸ et)
      simpa only [nats_at hq, placesOf, List.getElem?_map, List.getElem?_eq_getElem hq', Option.map_some, Option.some.injEq] using this
    have mk := List.getElem_mem hq'
    simp only [channel.Channel.tags_loop.body, u, secret_deref, bind_tc_ok]
    refine spec_bind (Pₘ := fun x : Slice U8 => bytes x.val = y (f.targets H.l.task H.l.party)[k.val]) ?_ fun x hx => ?_
    · by_cases r : routeOf f = .Spread
      · obtain ⟨a1, a2⟩ := r2 r _ mk
        rw [if_pos (by simpa using r), ← a2, ← ey, ← erow]
        exact (row_slice rows «to» row k hq (by rw [r1, erow, ey]; exact Nat.mul_le_mul_left _ a1)).resolve_right (by omega)
      · rw [if_neg (by simpa using r), spec_ok, he]
        cases f <;> first | rfl | exact absurd rfl r
    rw [vec_at _ _ hq, bind_tc_ok]
    refine spec_bind (Pₘ := fun a : Array U8 32#usize => bytes a.val = τ (f.targets H.l.task H.l.party)[k.val]) ?_ fun a ha => ?_
    · by_cases r : role = .live
      · subst r
        obtain ⟨n0, ky⟩ := hf.keyed rfl ⟨f, m, ht⟩
        simp only [τ, if_true, ← hx]
        exact h.tag_spec n0 ky (by rwa [deref_val]) h.member (t2 mk) (fun u => t3 (by rw [← u] at mk; exact mk)) (.inl rfl) me ey x
      · have k := h.keys
        rw [if_neg r] at k
        simp only [τ, if_neg r]; exact tag_zero k ..
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (Code.secret_extend_spec z _ (by simp; omega)) fun z' hz => (spec_ok _).2 ⟨_, rfl, by rw [hz]; simp; omega, ?_⟩
    rw [hz, bytes_append, h2, List.take_succ_eq_append_getElem hq', List.flatMap_append, to_slice_val, ha]; simp
  · rintro it it' z u ⟨-, h2⟩
    simp only [channel.Channel.tags_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [all]; rwa [List.take_of_length_le (by simp [hto, lt])] at h2⟩
/-- send gives the message of the last body of H, and then waits for its reply. -/
theorem ChannelIs.send_spec (h : ChannelIs role early skew ch H) (hf : Flies role H) (hz : role ≠ .follower → H.Sized X)
    {m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)} (hm : MessageIs X role H H.l.last m) :
    channel.Channel.send (X := X.ext) ch m ⦃ r => bytes r.1.val = sentAt X role H H.l.last ∧ r.2 = { ch with fields := m.1, listed := m.2 } ⦄ := by
  obtain ⟨fields, entries⟩ := m
  have ok := hf.ok; have S := ok.sound; have mx := S.max; have few := ok.few
  have n1 := hm.fields.length_eq; have n2 := hm.entries.length_eq
  dsimp only at n1 n2
  let σ (f : MoulinHelped.Field G) : Bytes := if role ≠ .follower ∧ H.l.party ∈ f.senders H.l.task then H.entryAt X H.l.last f ++ tagsAs X role H f else []
  have all : sentAt X role H H.l.last = H.l.fields.flatMap σ := by
    have filt (φ : MoulinHelped.Field G → Bytes) : (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap φ =
        H.l.fields.flatMap fun f => if H.l.party ∈ f.senders H.l.task then φ f else [] := by
      induction H.l.fields with
      | nil => rfl
      | cons f l ih => by_cases c : H.l.party ∈ f.senders H.l.task <;> simp [c, ih]
    cases role <;> simp [sentAt, σ, tagsAs, Here.messageAt, filt]
  unfold channel.Channel.send channel.Channel.send_loop
  simp only [secret_new, secret_deref, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U8) => z.val.length ≤ k * 2 ^ 41 ∧ bytes z.val = (H.l.fields.take k).flatMap σ)
    (fun r : channel.Channel × alloc.vec.Vec U8 => r.1 = ch ∧ bytes r.2.val = H.l.fields.flatMap σ) 0#usize fields.len _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' z hi u ⟨h1, h2⟩
    have hi' : i.val < fields.val.length := by simpa using hi
    have F := hm.fields.get hi' (n1 ▸ hi'); have E := hm.entries.get (n2 ▸ n1 ▸ hi') (n1 ▸ hi')
    simp only [List.get_eq_getElem] at F E
    have m := List.getElem_mem (n1 ▸ hi' : i.val < H.l.fields.length)
    generalize hf' : H.l.fields[i.val] = f at F E m
    have t : (H.l.fields.take (i.val + 1)).flatMap σ = (H.l.fields.take i.val).flatMap σ ++ σ f := by
      rw [List.take_succ_eq_append_getElem (n1 ▸ hi'), List.flatMap_append, hf']; simp
    have i8 : i.val < 8 := by omega
    simp only [channel.Channel.send_loop.body, u, secret_deref, bind_tc_ok]
    step as ⟨c, hc⟩
    subst hc
    have ie : alloc.vec.Vec.index_usize (α := secret.Secret (alloc.vec.Vec U8)) entries i = .ok entries.val[i.val] :=
      vec_at' entries i (n2 ▸ n1 ▸ hi')
    simp only [vec_at' fields i hi', ie, bind_tc_ok]
    clear ie
    generalize fields.val[i.val] = c at F
    generalize entries.val[i.val] = e at E
    refine spec_bind (h.among (ok.senders f m).2 (by rw [deref_val]; exact F.senders)) fun b hb => ?_
    split
    · have c : role ≠ .follower ∧ H.l.party ∈ f.senders H.l.task := of_decide_eq_true (hb ▸ ‹b = true›)
      have me := h.me_eq c.1
      have ee := E c.1 c.2
      have sz := entry_size (hz c.1) m c.2 ok.sums
      have tl := FieldIs.targets_le ok m H.l.party
      have bd : (H.entryAt X H.l.last f).length ≤ 2 ^ 40 := by
        rw [sz]
        have := (ok.small f m H.l.party).2.1
        have rep (n : ℕ) (s : List Shape) : shapeSize (List.replicate n s).flatten = n * shapeSize s := by
          induction n with
          | zero => simp [shapeSize]
          | succ n ih => rw [List.replicate_succ, List.flatten_cons, shapeSize_append, ih]; ring
        rw [rep]; exact (Nat.mul_le_mul (show _ ≤ 256 by split <;> omega) this).trans (by norm_num)
      have el : e.val.length = (H.entryAt X H.l.last f).length := by rw [← ee, bytes_length]
      refine spec_bind (F.sent_spec ok m h.member me) fun v hv => ?_
      rw [if_pos c.2] at hv
      refine spec_bind (ShapesAre.len_spec (v := v.deref) (by rwa [deref_val]) (by omega)) fun k hk => ?_
      have : alloc.vec.Vec.len e = k := UScalar.eq_of_val_eq (by rw [hk, ← sz, ← el]; simp)
      simp only [massert, this, if_true, bind_tc_ok]
      refine spec_bind (Code.secret_extend_spec z _ (by rw [deref_val]; omega)) fun z1 hz1 => ?_
      rw [deref_val] at hz1
      refine spec_bind (F.tags_spec ok m h.member me) fun k' hk' => ?_
      split
      · have tg : isTagged f := by_contra fun w => by rw [if_neg fun u => w u.1] at hk'; scalar_tac
        refine spec_bind (h.tags_spec hf c.1 m F tg (by rwa [deref_val]) z1 (by rw [hz1]; simp; omega)) fun z2 hz2 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
        · have : (tagsAs X role H f).length ≤ 32 * 256 := by
            unfold tagsAs; split
            · cases f <;> simp [Here.tagsAt, List.length_flatMap, Here.tagAt, read_length] at tl ⊢ <;> omega
            · simp; omega
          rw [← bytes_length, hz2, hz1]; simp; omega
        · rw [hz2, hz1, t, bytes_append, h2, ee, List.append_assoc]; simp only [σ, if_pos c]
      · have e0 : tagsAs X role H f = [] := by
          have : isTagged f → f.targets H.l.task H.l.party = [] := fun w => List.length_eq_zero_iff.1 (by rw [if_pos ⟨w, c.2⟩] at hk'; scalar_tac)
          unfold tagsAs; split
          · cases f <;> first | rfl | simp [Here.tagsAt, this rfl]
          · split <;> simp [*]
        refine (spec_ok _).2 ⟨_, rfl, by rw [hz1]; simp; omega, ?_⟩
        rw [hz1, t, bytes_append, h2, ee]; simp only [σ, if_pos c, e0, List.append_nil]
    · have c : ¬ (role ≠ .follower ∧ H.l.party ∈ f.senders H.l.task) := fun w => ‹¬ b = true› (hb ▸ decide_eq_true w)
      exact (spec_ok _).2 ⟨_, rfl, h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), by rw [t, h2]; simp only [σ, if_neg c, List.append_nil]⟩
  · rintro it it' z u ⟨-, h2⟩
    simp only [channel.Channel.send_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [n1])] at h2⟩
  · rintro ⟨c, z⟩ ⟨rfl, h2⟩
    step as ⟨v, hv⟩
    rw [hv, deref_val, all]; exact h2
end Refine.Helped
