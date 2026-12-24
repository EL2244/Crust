import Refine.ChainBoard.Proof.EntriesProved
import Refine.Seed.Proof.Setup

/-! # Entries, records, and the tests of signatures -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Refine.Seed Rust

theorem dig_inj {a b : Array U8 48#usize} (h : dig a = dig b) : a = b := Log.Proof.dig_inj.1 h

theorem place_spec (e : board.Entry) :
    board.Entry.place e ⦃ x => x.map (fun y => (y.1.val, stage y.2.1, y.2.2.val)) = (entry e).place ⦄ := by
  cases e <;> exact ret rfl

/-! ## Sizes -/

theorem shift7 (x : Usize) : x >>> 7#i32 ⦃ z => z.val = x.val / 128 ⦄ :=
  spec_mono (Usize.ShiftRight_IScalar_spec x 7#i32 (by decide)
    (by have := System.Platform.numBits_eq; simp; omega)) fun _ h => by rw [h.1, Nat.shiftRight_eq_div_pow]; rfl

theorem counted_spec (len : Usize) (h : counted len.val ≤ Usize.max) :
    board.counted len ⦃ x => x.val = counted len.val ⦄ := by
  unfold counted at *
  unfold board.counted
  refine spec_bind (shift7 len) fun r hr => ?_
  have digits (x : ℕ) : Nat.log 128 x = if x / 128 = 0 then 0 else Nat.log 128 (x / 128) + 1 := by
    split
    · exact Nat.log_of_lt (by omega)
    · exact Nat.log_of_one_lt_of_le (by norm_num) (by omega)
  have loop : board.counted_loop 1#usize r ⦃ b => b.val = Nat.log 128 len.val + 1 ⦄ := by
    unfold board.counted_loop
    refine loop.spec_decr_nat (fun x => x.2.val) (fun x => x.1.val +
      (if x.2.val = 0 then 0 else Nat.log 128 x.2.val + 1) = Nat.log 128 len.val + 1) _ _ _ ?_
      (by rw [digits len.val, ← hr]; simp; omega)
    rintro ⟨b, y⟩ hi
    dsimp only at hi
    unfold board.counted_loop.body
    dsimp only
    split
    · rename_i c
      have c : 0 < y.val := by simpa using c
      rw [if_neg (by omega), digits y.val] at hi
      step as ⟨b', hb⟩
      refine spec_bind (shift7 y) fun y' hy => ret ?_
      rw [← hy] at hi
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rename_i c
      have c : y.val = 0 := by simpa using c
      rw [if_pos c] at hi
      exact ret (by simpa using hi)
  refine spec_bind loop fun b hb => ?_
  step as ⟨x, hx⟩
  omega

theorem size_spec (hw : Wide) (e : board.Entry) (h : (entry e).size < 2 ^ 64) :
    board.Entry.size e ⦃ x => x.val = (entry e).size ⦄ := by
  have k := consts.1
  have hw' := hw
  unfold Wide at hw'
  have tail (s : Slice U8) (f : Usize) (hf : f.val + counted s.val.length < 2 ^ 64) :
      (do let i1 ← board.counted s.len; f + i1) ⦃ x => x.val = f.val + counted s.val.length ⦄ :=
    spec_bind (counted_spec s.len (by simp; omega)) fun i hi =>
      spec_mono (uadd hw (by simp at hi; omega)) fun x hx => by simp at hi; omega
  cases e <;> simp only [entry, Entry.size, nats_length] at h ⊢ <;>
    simp only [board.Entry.size, board.Entry.signature, bytes.bytes.Bytes.len, bind_tc_ok]
  · refine spec_bind (uadd hw (by simp [k])) fun f hf => ?_
    have : f.val = 58 := by simp [hf, k]
    exact this ▸ tail _ f (by omega)
  · exact tail _ 37#usize h
  · refine spec_bind (uadd hw (by simp [k])) fun f hf => ?_
    have : f.val = 57 := by simp [hf, k]
    exact this ▸ tail _ f (by omega)
  · exact tail _ 21#usize h
  · rename_i r c p
    have one : (do let i ← 1#usize + varve.wire.DIGEST; let i2 ← board.counted (Slice.len c); i + i2)
        ⦃ x => x.val = 49 + counted c.val.length ⦄ := by
      refine spec_bind (uadd hw (by simp [k])) fun f hf => ?_
      have : f.val = 49 := by simp [hf, k]
      exact this ▸ tail _ f (by omega)
    exact spec_bind one fun f hf => hf ▸ tail _ f (by omega)

theorem entry_clone (e : board.Entry) : board.Entry.Insts.CoreCloneClone.clone e = ok e := by
  cases e <;> simp [board.Entry.Insts.CoreCloneClone.clone, board.Post.Insts.CoreCloneClone.clone,
    bytes.bytes.Bytes.Insts.CoreCloneClone.clone, lift, array_clone]

/-! ## The readings lose nothing -/

theorem slice_inj {a b : Slice U8} (h : nats a.val = nats b.val) : a = b :=
  (Slice.eq_iff ..).2 (Refine.Seed.Proof.nats_injective h)

theorem dig_injective : Function.Injective dig := fun _ _ => dig_inj

theorem post_inj : Function.Injective post := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [post, Post.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2.1, dig_inj h.2.2]

theorem place_inj : Function.Injective place := by
  rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
  simp only [place, Place.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have pair : Function.Injective fun x : U32 × Array U8 48#usize => (x.1.val, dig x.2) := fun x y g =>
    Prod.ext (UScalar.eq_of_val_eq (Prod.mk.inj g).1) (dig_inj (Prod.mk.inj g).2)
  have : d = d' := Option.map_injective pair h4
  rw [post_inj h1, parties_inj h2, parties_inj h3, this, parties_inj h5]

theorem roots_inj : Function.Injective roots := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [roots, Roots.mk.injEq] at h
  rw [Option.map_injective dig_injective h.1, UScalar.eq_of_val_eq h.2.1, Option.map_injective dig_injective h.2.2]

theorem entry_inj : Function.Injective entry := by
  intro e e' h
  cases e <;> cases e' <;> simp only [entry, reduceCtorEq, Entry.post.injEq, Entry.heads.injEq, Entry.shows.injEq,
    Entry.bundles.injEq, Entry.root.injEq] at h
  · rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2.1, post_inj h.2.2.1, slice_inj h.2.2.2]
  · rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2.1, parties_inj h.2.2.1, parties_inj h.2.2.2.1,
      slice_inj h.2.2.2.2]
  · rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2.1, UScalar.eq_of_val_eq h.2.2.1, dig_inj h.2.2.2.1,
      slice_inj h.2.2.2.2]
  · rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2.1, parties_inj h.2.2.1, slice_inj h.2.2.2]
  · rw [dig_inj h.1, slice_inj h.2.1, slice_inj h.2.2]

theorem stage_inj : Function.Injective stage := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

theorem vec_ext {T : Type} {a b : alloc.vec.Vec T} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr; exact (Slice.eq_iff ..).2 h

theorem places_inj {a b : List (Option board.Place)} (hl : a.length = b.length) (h : places a = places b) : a = b := by
  refine List.ext_getElem hl fun i h1 h2 => Option.map_injective place_inj ?_
  simpa [places, h1, h2] using congrFun h (i + 1)

theorem roots_eq (a b : board.Roots) :
    board.Roots.Insts.CoreCmpPartialEqRoots.eq a b ⦃ y => y = true ↔ roots a = roots b ⦄ := by
  classical
  have opt (x y : Option (Array U8 48#usize)) := core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec
    (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8) (fun u v => by convert array_eq u v) x y
  rw [roots_inj.eq_iff]
  obtain ⟨t, s, k⟩ := a
  obtain ⟨t', s', k'⟩ := b
  unfold board.Roots.Insts.CoreCmpPartialEqRoots.eq
  dsimp only
  split
  · refine spec_bind (opt t t') fun y hy => ?_
    split
    · exact spec_mono (opt k k') fun z hz => by simp_all
    · exact ret (by simp_all)
  · exact ret (by simp_all)

theorem binding : Binding := by
  refine ⟨entry_inj, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
    simp only [record, Record.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rw [UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2, roots_inj h4,
      vec_ext (List.map_injective_iff.2 (fun _ _ => key_inj) h3), vec_ext (List.map_injective_iff.2 entry_inj h5)]
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [journal, Journal.mk.injEq] at h
    rw [UScalar.eq_of_val_eq h.1, vec_ext (Refine.Seed.Proof.nats_injective h.2.1), UScalar.eq_of_val_eq h.2.2]
  · rintro H ⟨st, r, g, s, p, v, w, x, n, o, c⟩ ⟨st', r', g', s', p', v', w', x', n', o', c'⟩ ⟨-, l1, l2, l3⟩
      ⟨-, m1, m2, m3⟩ (rfl : st = st') h
    simp only [session, Session.mk.injEq, true_and] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    dsimp only at l1 l2 l3 m1 m2 m3
    have ev : v = v' := vec_ext (List.ext_getElem (l1.trans m1.symm) fun i a b => UScalar.eq_of_val_eq (by
      simpa [nats, a, b] using congrFun h5 (i + 1)))
    have ec : c = c' := by
      rcases c with _ | ⟨c⟩ <;> rcases c' with _ | ⟨c'⟩ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h10 ⊢
      have := vec_ext (places_inj ((l3 _ rfl).trans (m3 _ rfl).symm) h10)
      cases c; cases c'; congr
    rw [UScalar.eq_of_val_eq h1, stage_inj h2, UScalar.eq_of_val_eq h3, parties_inj h4, ev,
      vec_ext (places_inj (l2.trans m2.symm) h6), parties_inj h7, UScalar.eq_of_val_eq h8, roots_inj h9, ec]

/-! ## The signed message -/

theorem named_spec (out : alloc.vec.Vec U8) (h : out.val.length ≤ 100) (kind : U8) (r j : U16) :
    board.named out kind r j ⦃ v => nats v.val = nats out.val ++ kind.val :: (be 2 r.val ++ be 2 j.val) ∧
      v.val.length = out.val.length + 5 ⦄ := by
  have big := usize_big
  unfold board.named
  simp only [lift, bind_tc_ok]
  refine spec_bind (push_nats _ _ (by omega)) fun a ⟨a1, a2⟩ => ?_
  refine spec_bind (extend_nats _ _ (by simp; omega)) fun b ⟨b1, b2⟩ => ?_
  simp only [to_slice_val, be16] at b1
  simp at b2
  refine spec_mono (extend_nats _ _ (by simp; omega)) fun c ⟨c1, c2⟩ => ?_
  simp only [to_slice_val, be16] at c1
  simp at c2
  exact ⟨by simp [c1, b1, a1], by omega⟩

theorem fields_spec (e : board.Entry) (out : alloc.vec.Vec U8) (h : out.val.length ≤ 100) :
    board.Entry.fields e out ⦃ v => nats v.val = nats out.val ++ (entry e).fields ⦄ := by
  have big := usize_big
  have d := Log.Proof.bytesOf_dig
  cases e <;> simp only [board.Entry.fields, lift, bind_tc_ok, entry, Entry.fields, post, d, bitmap_parties]
  · refine spec_bind (named_spec _ h ..) fun a ⟨a1, a2⟩ => spec_bind (push_nats _ _ (by omega)) fun b ⟨b1, b2⟩ => ?_
    refine spec_bind (extend_nats _ _ (by simp; omega)) fun c ⟨c1, c2⟩ => ?_
    simp at c2
    refine spec_mono (extend_nats _ _ (by simp; omega)) fun x ⟨x1, _⟩ => ?_
    simp [x1, c1, b1, a1, be32]
  · refine spec_bind (named_spec _ h ..) fun a ⟨a1, a2⟩ => ?_
    refine spec_bind (extend_nats _ _ (by simp; omega)) fun c ⟨c1, c2⟩ => ?_
    simp at c2
    refine spec_mono (extend_nats _ _ (by simp; omega)) fun x ⟨x1, _⟩ => ?_
    simp [x1, c1, a1, low128]
  · refine spec_bind (named_spec _ h ..) fun a ⟨a1, a2⟩ => ?_
    refine spec_bind (extend_nats _ _ (by simp; omega)) fun c ⟨c1, c2⟩ => ?_
    simp at c2
    refine spec_mono (extend_nats _ _ (by simp; omega)) fun x ⟨x1, _⟩ => ?_
    simp [x1, c1, a1, be32]
  · refine spec_bind (named_spec _ h ..) fun a ⟨a1, a2⟩ => ?_
    refine spec_mono (extend_nats _ _ (by simp; omega)) fun x ⟨x1, _⟩ => ?_
    simp [x1, a1, low128]
  · refine spec_bind (push_nats _ _ (by omega)) fun b ⟨b1, b2⟩ => ?_
    refine spec_mono (extend_nats _ _ (by simp; omega)) fun x ⟨x1, _⟩ => ?_
    simp [x1, b1]

theorem signed_spec (e : board.Entry) (st : varve.setup.Setup) :
    board.Entry.signed e st ⦃ x => x.map (fun y => (y.1.val, nats y.2.val)) =
      (entry e).place.map fun y => (y.2.2, message st (entry e)) ⦄ := by
  have f := fields_spec e ⟨st.sid.to_slice⟩ (by simp)
  unfold board.Entry.signed
  cases e <;> simp only [board.Entry.place, bind_tc_ok, branch_some, branch_none, from_residual_eq, lift, to_vec_eq]
  iterate 4 exact spec_bind f fun m hm => ret (by simp [entry, Entry.place, message, hm])
  exact ret rfl

theorem message_parts {e e' : Entry} {st st'} (h : message st e = message st' e') :
    st.sid = st'.sid ∧ e.fields = e'.fields := by
  obtain ⟨a, b⟩ := List.append_inj h (by simp)
  exact ⟨Std.Array.ext _ _ (Refine.Seed.Proof.nats_injective a), b⟩

theorem fields_bind (e e' : board.Entry) (h : (entry e).fields = (entry e').fields) :
    (entry e).place.isSome → (entry e).under [] = (entry e').under [] := by
  have b16 {x y : U16} (g : be 2 x.val = be 2 y.val) : x.val = y.val :=
    be_inj (by scalar_tac) (by scalar_tac) g
  have b32 {x y : U32} (g : be 4 x.val = be 4 y.val) : x.val = y.val :=
    be_inj (by scalar_tac) (by scalar_tac) g
  cases e <;> cases e' <;> simp only [entry, Entry.fields, List.cons.injEq, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
    zero_ne_one, one_ne_zero, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, Nat.reduceEqDiff, false_and, true_and,
    List.append_assoc] at h <;> intro hp <;> simp only [entry, Entry.under]
  · obtain ⟨h1, h⟩ := List.append_inj h (by simp)
    obtain ⟨h2, h⟩ := List.append_inj h (by simp)
    obtain ⟨h3, h⟩ := List.cons.inj h
    obtain ⟨h4, h⟩ := List.append_inj h (by simp)
    simp only [post] at h3 h4 h ⊢
    rw [b16 h1, b16 h2, h3, b32 h4, bytesOf_inj h]
  · obtain ⟨h1, h⟩ := List.append_inj h (by simp)
    obtain ⟨h2, h⟩ := List.append_inj h (by simp)
    obtain ⟨h3, h⟩ := List.append_inj h (by simp)
    rw [b16 h1, b16 h2, bitmap_inj h3, bitmap_inj h]
  · obtain ⟨h1, h⟩ := List.append_inj h (by simp)
    obtain ⟨h2, h⟩ := List.append_inj h (by simp)
    obtain ⟨h3, h⟩ := List.append_inj h (by simp)
    rw [b16 h1, b16 h2, b32 h3, bytesOf_inj h]
  · obtain ⟨h1, h⟩ := List.append_inj h (by simp)
    obtain ⟨h2, h⟩ := List.append_inj h (by simp)
    rw [b16 h1, b16 h2, bitmap_inj h]
  · simp [entry, Entry.place] at hp

section
variable [chain_prepared.Ext]

theorem authentic_spec {H st} (hH : CallsAre H) (hs : SetUp st) (e : board.Entry) :
    board.Entry.authentic e st ⦃ b => b = true ↔ (rulesOf st H).Authentic (entry e) ⦄ := by
  unfold board.Entry.authentic
  refine spec_bind (signed_spec e st) fun o ho => ?_
  have sg : board.Entry.signature e ⦃ s => nats s.val = (entry e).sig ⦄ := by cases e <;> exact ret rfl
  show _ ⦃ b => b = true ↔ ∀ x ∈ (entry e).place, _ ⦄
  rcases o with _ | ⟨j, m⟩ <;> rcases hp : (entry e).place with _ | x <;> simp only [hp, Option.map_none,
    Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ho
  · exact ret (by simp)
  · refine spec_bind sg fun s hs' => ?_
    simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
    refine spec_mono (Log.Proof.signed_spec H.toCalls hH.1 st.keys hs.2 j _ _ s) fun y hy => ?_
    simp [hy, context_nats, ho.1, ho.2, hs']

theorem table_signed {H st} (hH : CallsAre H) (hs : SetUp st) (root proof) :
    varve.session.certified st root proof ⦃ b =>
      b = true ↔ (rulesOf st H).TableSigned (dig root) (nats proof.val) ⦄ := by
  unfold varve.session.certified
  simp only [sums, casts, lift, bind_tc_ok]
  exact proved_spec hH.1 hs.1 hs.2 10#u8 root proof

theorem keys_signed {H st} (hH : CallsAre H) (hs : SetUp st) (table root proof) :
    varve_keys.batch.certified st table root proof ⦃ b =>
      b = true ↔ (rulesOf st H).KeysSigned (dig table) (dig root) (nats proof.val) ⦄ := by
  unfold varve_keys.batch.certified
  simp only [sums, casts, lift, bind_tc_ok]
  refine spec_bind (hH.2.2 table root) fun a ha => ?_
  show _ ⦃ b => b = true ↔ Proves st H.toCalls 27 (H.shown (dig table) (dig root)) _ ⦄
  exact ha ▸ proved_spec hH.1 hs.1 hs.2 27#u8 a proof

theorem identity_sign {H : Log.Calls} (hH : Log.CallsAre H) (id : varve.setup.Identity) (m rnd)
    (hk : Log.SigningOk id.signing) : varve.setup.Identity.sign id board.CONTEXT m rnd ⦃ s =>
      s.map (fun y => nats y.val) = H.sign id.signing context (nats m.val) (key rnd) ⦄ := by
  have sign := hH.2.2.1 id.signing board.CONTEXT m rnd hk
  rw [context_nats] at sign
  have len : board.CONTEXT.val.length = 22 := by rw [← nats_length, context_nats]; decide
  unfold varve.setup.Identity.sign
  dsimp only
  split
  · step as ⟨s, hs⟩
    simp only [lift, bind_tc_ok]
    refine spec_bind (Log.Proof.same_spec _ _) fun b hb => ?_
    split
    · have e := congrArg nats (hb.1 ‹_›)
      have t : nats s.val = context.take 6 := by rw [hs, ← context_nats]; simp [nats, List.map_take]
      rw [t] at e
      exact absurd e (by decide)
    · exact sign
  · exact sign

theorem sign_spec {H : Log.Calls} (hH : Log.CallsAre H) (e : board.Entry) (st id coins)
    (hk : Log.SigningOk id.signing) : board.Entry.sign e st id coins ⦃ x => x.map entry =
      if (entry e).place.isSome then
        (H.sign id.signing context (message st (entry e)) (key coins)).map (entry e).under else none ⦄ := by
  unfold board.Entry.sign
  refine spec_bind (signed_spec e st) fun o ho => ?_
  rcases o with _ | ⟨j, m⟩ <;> rcases hp : (entry e).place with _ | x <;> simp only [hp, Option.map_none,
    Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at ho
  · simp [spec_ok]
  · simp only [branch_some, bind_tc_ok, Option.isSome_some, if_true]
    refine spec_bind (identity_sign hH id _ coins hk) fun s hs => ?_
    rw [deref_val, ho.2] at hs
    rw [← hs]
    rcases s with _ | s
    · simp [spec_ok]
    · simp only [branch_some, bind_tc_ok, bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from]
      cases e
      iterate 4 exact ret rfl
      cases hp

theorem entries_claim : Entries := fun hw =>
  ⟨place_spec, size_spec hw, signed_spec, fun e e' _ _ hp h => ⟨(message_parts h).1, fields_bind e e' (message_parts h).2 hp⟩,
    fun _ e st id coins hH hk => sign_spec hH e st id coins hk, fun _ e _ hH hs => authentic_spec hH hs e⟩
end

/-! ## Records -/

theorem views_spec (r : board.Record) (h : r.parent.val + 1 < 2 ^ 64) :
    board.Record.views r ⦃ v => nats v.val = (record r).views ⦄ := by
  have big := usize_big
  have k : board.SKIPPED.val = 16 := consts.2.2.2.2.2.2.2.2.2.2.1
  unfold board.Record.views
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  have pick : (if n > core.num.U64.saturating_sub r.view board.SKIPPED then ok n
      else ok (core.num.U64.saturating_sub r.view board.SKIPPED) : Result U64)
      ⦃ i => i.val = max (r.parent.val + 1) (r.view.val - 16) ⦄ := by
    have : (core.num.U64.saturating_sub r.view board.SKIPPED).val = r.view.val - 16 := by
      show (BitVec.ofNat 64 (max 0 (r.view.val - board.SKIPPED.val))).toNat = _
      have := r.view.hBounds
      rw [BitVec.toNat_ofNat, k, Nat.zero_max, Nat.mod_eq_of_lt (by scalar_tac)]
    split <;> refine ret ?_ <;> scalar_tac
  refine spec_bind pick fun i hi => ?_
  unfold board.Record.views_loop
  refine span_loop core.iter.range.IteratorRange.next_U64_spec _
    (fun k (v : alloc.vec.Vec U64) => nats v.val = r.parent.val :: List.range' i.val (k - i.val)) _ _ _ _
    (by simp [nats, alloc.slice.Slice.into_vec]) ?_ ?_
  · intro u it it' v h1 h2 e hv
    unfold board.Record.views_loop.body
    simp only [e, bind_tc_ok]
    have l : v.val.length = u.val - i.val + 1 := by simpa using congrArg List.length hv
    refine spec_bind (alloc.vec.Vec.push_spec v u (by omega)) fun v' hv' => ret (.inl ⟨_, rfl, ?_⟩)
    rw [hv', nats_append, hv, show u.val + 1 - i.val = u.val - i.val + 1 by omega, List.range'_concat]
    simp [nats]; omega
  · intro it it' v e hv
    unfold board.Record.views_loop.body
    simp only [e, bind_tc_ok]
    refine ret ⟨_, rfl, ?_⟩
    rw [hv, show max i.val r.view.val - i.val = r.view.val - i.val by omega, hi]
    rfl

theorem seeded_spec (r : board.Record) (h : r.parent.val + 1 < 2 ^ 64) {pl} (hp : PlanOk pl) :
    board.Record.seeded r pl ⦃ v => nats v.val = (record r).views.filter fun u => (rowOfView pl u).isSome ⦄ := by
  unfold board.Record.seeded
  refine spec_bind (views_spec r h) fun w hw => ?_
  rw [← hw]
  unfold board.Record.seeded_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) =>
    nats v.val = ((nats w.val).take k).filter fun u => (rowOfView pl u).isSome) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < w.val.length := by simpa using hi
    have l : v.val.length ≤ i.val := by
      have := congrArg List.length hv
      rw [nats_length] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp)
    have t : (nats w.val).take (i.val + 1) = (nats w.val).take i.val ++ [w.val[i.val].val] := by
      rw [List.take_add_one]; simp [nats, hi]
    unfold board.Record.seeded_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨u, hu⟩
    refine spec_bind ((Refine.Seed.Proof.plans.2.2 pl hp).2.1 u) fun o ho => ?_
    have so : o.isSome = (rowOfView pl w.val[i.val].val).isSome := by rw [← hu, ← ho]; simp
    split
    · rename_i c
      step as ⟨u', hu'⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_⟩
      have c : (rowOfView pl w.val[i.val].val).isSome := so ▸ (by simpa using c)
      rw [hv', nats_append, hv, t, List.filter_append, hu']
      simp [nats, c]
    · rename_i c
      have c : ¬ (rowOfView pl w.val[i.val].val).isSome := so ▸ (by simpa using c)
      exact ret ⟨_, rfl, by rw [hv, t, List.filter_append]; simp [c]⟩
  · intro it it' v e hv
    unfold board.Record.seeded_loop.body
    simp only [e, bind_tc_ok]
    exact ret ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩

theorem seeds_eq (v w : alloc.vec.Vec (Array U8 32#usize)) : alloc.vec.partial_eq.PartialEqVec.eq
    (Array.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8) v w ⦃ b => b = true ↔ v.val = w.val ⦄ := by
  classical
  have all : ∀ a b : List (Array U8 32#usize), a.length = b.length → List.allM (fun x : _ × _ =>
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x.1 x.2) (a.zip b) = ok (decide (a = b)) := by
    intro a
    induction a with
    | nil =>
      rintro (_ | _) h
      · simp; rfl
      · cases h
    | cons x a ih =>
      rintro (_ | ⟨y, b⟩) h
      · cases h
      · rw [List.zip_cons_cons, List.allM, array_eq]
        by_cases c : x = y
        · simp [c, ih b (by simpa using h)]
        · simp [c]; rfl
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · rename_i h
    exact (all _ _ h).symm ▸ ret (by simp)
  · rename_i h
    exact ret ⟨by simp, fun e => absurd (congrArg List.length e) h⟩

theorem shows_spec (r due : board.Record) : board.Record.shows r due ⦃ b => b = true ↔
    (record r).view = (record due).view ∧ (record r).parent = (record due).parent ∧
      (record r).seeds = (record due).seeds ⦄ := by
  simp only [record, ← UScalar.eq_equiv, (List.map_injective_iff.2 fun _ _ => key_inj).eq_iff]
  unfold board.Record.shows
  split
  · split
    · exact spec_mono (seeds_eq r.seeds due.seeds) fun b hb => by simp [*]
    · exact ret (by simp [*])
  · exact ret (by simp [*])

theorem sizes : Sizes := fun hw =>
  ⟨only_parties, fun _ step hs => ⟨max_part_spec hw hs step, max_head_spec hw hs step⟩,
    fun _ size hs => max_stored_spec hw hs size, max_entry_spec hw,
    fun r h => ⟨views_spec r h, fun _ hp => seeded_spec r h hp⟩, shows_spec,
    consts.2.2.2.2.2.2.2.2.2.2.2, consts.2.2.2.2.2.2.2.2.2.2.1⟩

end Refine.ChainBoard.Proof
