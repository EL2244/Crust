import Refine.ChainBoard.Proof.Entries
import Refine.ChainBoard.Proof.Tests
import Refine.ChainBoard.Proof.Simulate

/-! # The writers of entries, records and stored boards -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Refine.Seed Finset Rust Classical

/-! ## Lengths -/

theorem length_length (n : ℕ) : (Spec.length n).length = Nat.log 128 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Spec.length]
    split_ifs with h
    · simp [Nat.log_of_lt h]
    · rw [List.length_cons, ih _ (Nat.div_lt_self (by omega) (by norm_num)),
        Nat.log_of_one_lt_of_le (n := n) (by norm_num) (by omega)]

theorem string_length (b : Bytes) : (Spec.string b).length = counted b.length := by
  simp [Spec.string, counted, length_length]

theorem digest_length (d : Spec.Dig) : (Log.bytesOf d).length = 48 := by simp [Log.bytesOf]

theorem entry_length (e : Entry) : e.bytes.length = e.size := by
  cases e <;> simp [Entry.bytes, Entry.fields, Entry.size, Entry.sig, string_length, digest_length] <;> omega

theorem roots_length (r : Roots) : r.bytes.length ≤ 102 := by
  obtain ⟨_ | _, _, _ | _⟩ := r <;> simp [Roots.bytes, flagged, digest_length]

theorem place_length (a : Place) : a.bytes.length ≤ 154 := by
  obtain ⟨_, _, _, _ | _, _⟩ := a <;> simp [Place.bytes, flagged, digest_length]

theorem session_length (s : Session) : s.bytes.length ≤ 147 + 156 * s.rules.n := by
  have a := roots_length s.roots
  have b : ∀ l : List ℕ, (l.flatMap fun j => s.steps j :: flagged Place.bytes (s.posts j)).length ≤ 156 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      have : (flagged Place.bytes (s.posts j)).length ≤ 155 := by
        cases s.posts j with
        | none => simp [flagged]
        | some x => have := place_length x; simp only [flagged, List.length_cons]; omega
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have := b (List.range' 1 s.rules.n)
  simp only [Session.bytes, List.length_append, be_length, List.length_reverse, bitmap_length, List.length_range',
    List.length_singleton] at this ⊢
  omega

/-! ## Calls that append -/

/-- The call appends x to the vector, if the result fits in memory. -/
def Puts (f : alloc.vec.Vec U8 → Result (alloc.vec.Vec U8)) (x : Bytes) : Prop :=
  ∀ out, out.val.length + x.length ≤ Usize.max → f out ⦃ v => nats v.val = nats out.val ++ x ⦄

theorem Puts.then {f g x y} (hf : Puts f x) (hg : Puts g y) : Puts (fun o => f o >>= g) (x ++ y) := by
  intro out h
  rw [List.length_append] at h
  refine spec_bind (hf out (by omega)) fun v hv => ?_
  have l := congrArg List.length hv
  simp only [nats_length, List.length_append] at l
  exact spec_mono (hg v (by omega)) fun _ e => by rw [e, hv, List.append_assoc]

theorem Puts.as {f x y} (h : Puts f x) (e : x = y) : Puts f y := e ▸ h

theorem Puts.is {f g x y} (h : Puts f x) (e : ∀ o, g o = f o) (e' : x = y) : Puts g y :=
  fun out l => e out ▸ (h.as e') out l

theorem puts_none : Puts ok [] := fun _ _ => ret (by simp)

theorem puts_byte (b : U8) : Puts (alloc.vec.Vec.push · b) [b.val] :=
  fun out h => spec_mono (push_nats out b (by simpa using h)) fun _ e => e.1

theorem puts_slice (s : Slice U8) : Puts (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 · s) (nats s.val) :=
  fun out h => spec_mono (extend_nats out s (by simpa using h)) fun _ e => e.1

theorem puts_array {N : Usize} (a : Array U8 N) {x : Bytes} (h : nats a.val = x) :
    Puts (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 · a.to_slice) x :=
  (puts_slice _).as (by rw [to_slice_val, h])

theorem be64 (x : U64) : nats (core.num.U64.to_be_bytes x).val = be 8 x.val := by
  simpa [core.num.U64.to_be_bytes] using be_nats 8 x.bv

theorem be128 (x : U128) : nats (core.num.U128.to_be_bytes x).val = (bitmap (parties x)).reverse := by
  rw [bitmap_parties, ← be_low]
  simpa [core.num.U128.to_be_bytes] using be_nats 16 x.bv

theorem le128 (x : U128) : nats (core.num.U128.to_le_bytes x).val = bitmap (parties x) := by
  rw [bitmap_parties, low128]

theorem dig_nats (a : Array U8 48#usize) : nats a.val = Log.bytesOf (dig a) := (Log.Proof.bytesOf_dig a).symm

theorem key_nats (a : Array U8 32#usize) : nats a.val = List.ofFn fun i => (key a i).val := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have l : i < a.val.length := by simpa using h1
  simp only [nats, key, List.getElem_map, List.getElem_ofFn, getElem!_pos a.val i l, byte_val]

/-- A loop over the places 0 to n - 1 that appends g i at place i. -/
theorem puts_loop (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (n : Usize) (g : ℕ → Bytes)
    (hs : ∀ (i : Usize) it it', i.val < n.val → nextOf it = ok (some i, it') →
      ∃ f, Puts f (g i.val) ∧ ∀ out, body (it, out) = do let v ← f out; ok (cont (it', v)))
    (hd : ∀ it it' out, nextOf it = ok (none, it') → body (it, out) = ok (done out)) :
    Puts (fun out => loop body (⟨0#usize, n⟩, out)) ((List.range n.val).flatMap g) := by
  intro out h
  refine index_loop body (fun k v => nats v.val = nats out.val ++ (List.range k).flatMap g) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e hv
    obtain ⟨f, hf, hb⟩ := hs i it it' hi e
    have l := congrArg List.length hv
    have le : ((List.range (i.val + 1)).flatMap g).length ≤ ((List.range n.val).flatMap g).length :=
      ((List.range_sublist.2 hi).flatMap g).length_le
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at le
    simp only [nats_length, List.length_append] at l le
    rw [hb]
    refine spec_bind (hf v (by omega)) fun v' e' => ret ⟨_, rfl, ?_⟩
    rw [e', hv, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  · intro it it' v e hv
    rw [hd it it' v e]
    exact ret ⟨_, rfl, hv⟩

theorem range_flatMap {α : Type} (l : List α) (g : α → Bytes) :
    (List.range l.length).flatMap (fun i => (l[i]?.map g).getD []) = l.flatMap g := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, List.flatMap_append, ← ih]
    congr 1
    · exact List.flatMap_congr fun i hi => by rw [List.getElem?_append_left (List.mem_range.1 hi)]
    · simp

theorem index_ok {T : Type} (s : Slice T) (i : Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h); exact e

/-! ## The writers -/

theorem high_bit : ∀ z < 256, z ||| 128 = z % 128 + 128 := by decide +kernel

theorem put_length_puts (n : Usize) : Puts (form.put_length · n) (Spec.length n.val) := by
  intro out h
  unfold form.put_length form.put_length_loop
  refine cut (fun x : alloc.vec.Vec U8 × Usize => x.2.val < 128 ∧
    nats x.1.val ++ Spec.length x.2.val = nats out.val ++ Spec.length n.val) ?_ ?_
  · refine loop.spec_decr_nat (fun x => x.2.val)
      (fun x => nats x.1.val ++ Spec.length x.2.val = nats out.val ++ Spec.length n.val) _ _ _ ?_ rfl
    rintro ⟨v, r⟩ hv
    dsimp only at hv ⊢
    unfold form.put_length_loop.body
    split_ifs with k
    · have k : 128 ≤ r.val := by scalar_tac
      rw [Spec.length, if_neg (by omega)] at hv
      have l := congrArg List.length hv
      simp only [nats_length, List.length_append, List.length_cons] at l
      simp only [lift, bind_tc_ok]
      refine spec_bind (push_nats v _ (by omega)) fun v' e => spec_bind (shift7 r) fun r' hr => ret ⟨?_, by
        dsimp only; omega⟩
      have b : (UScalar.cast .U8 r ||| 128#u8).val = r.val % 128 + 128 := by
        rw [UScalar.val_or, UScalar.cast_val_eq]
        exact (high_bit _ (Nat.mod_lt _ (by norm_num))).trans (by show r.val % 2 ^ 8 % 128 + 128 = _; omega)
      dsimp only
      rw [e.1, b, hr, ← hv, List.append_assoc]
      rfl
    · exact ret ⟨by scalar_tac, hv⟩
  · rintro ⟨v, r⟩ ⟨k, hv⟩
    dsimp only at k hv
    rw [Spec.length, if_pos k] at hv
    have l := congrArg List.length hv
    simp only [nats_length, List.length_append, List.length_singleton] at l
    simp only [lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_mono (push_nats v _ (by omega)) fun v' e => ?_
    rw [e.1, ← hv, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show r.val < 2 ^ 8; omega)]

theorem put_string_puts (s : Slice U8) : Puts (form.put_string · s) (Spec.string (nats s.val)) :=
  ((put_length_puts s.len).then (puts_slice s)).as (by simp [Spec.string])

theorem put_digest_puts (d : Option (Array U8 48#usize)) : Puts (form.put_digest · d) (flagged Log.bytesOf (d.map dig)) := by
  cases d with
  | none => exact puts_byte 0#u8
  | some d =>
    refine ((puts_byte 1#u8).then (puts_array d (dig_nats d))).is (fun o => ?_) rfl
    simp only [form.put_digest, lift, bind_tc_ok]

theorem put_roots_puts (r : board.Roots) : Puts (form.put_roots · r) (roots r).bytes := by
  refine ((put_digest_puts r.table).then ((puts_array _ (be32 r.size)).then (put_digest_puts r.keys))).is
    (fun o => ?_) (List.append_assoc ..).symm
  simp only [form.put_roots, lift, bind_tc_ok]

theorem named_puts (kind : U8) (r j : U16) : Puts (board.named · kind r j) (kind.val :: (be 2 r.val ++ be 2 j.val)) := by
  refine ((puts_byte kind).then ((puts_array _ (be16 r)).then (puts_array _ (be16 j)))).is (fun o => ?_) rfl
  simp only [board.named, lift, bind_tc_ok]

theorem fields_puts (e : board.Entry) : Puts (board.Entry.fields e) (entry e).fields := by
  cases e with
  | Post r j p s =>
    refine ((named_puts 0#u8 r j).then ((puts_byte p.step).then ((puts_array _ (be32 p.size)).then
      (puts_array _ (dig_nats p.digest))))).is (fun o => ?_) ?_
    · simp only [board.Entry.fields, lift, bind_tc_ok]
    · simp [entry, Entry.fields, post]
  | Heads r j a b s =>
    refine ((named_puts 1#u8 r j).then ((puts_array _ (le128 a)).then (puts_array _ (le128 b)))).is (fun o => ?_) ?_
    · simp only [board.Entry.fields, lift, bind_tc_ok]
    · simp [entry, Entry.fields]
  | Show r j z d s =>
    refine ((named_puts 2#u8 r j).then ((puts_array _ (be32 z)).then (puts_array _ (dig_nats d)))).is (fun o => ?_) ?_
    · simp only [board.Entry.fields, lift, bind_tc_ok]
    · simp [entry, Entry.fields]
  | Bundles r j a s =>
    refine ((named_puts 3#u8 r j).then (puts_array _ (le128 a))).is (fun o => ?_) ?_
    · simp only [board.Entry.fields, lift, bind_tc_ok]
    · simp [entry, Entry.fields]
  | Root r c p =>
    refine ((puts_byte 4#u8).then (puts_array _ (dig_nats r))).is (fun o => ?_) rfl
    simp only [board.Entry.fields, lift, bind_tc_ok]

theorem put_entry_puts (e : board.Entry) : Puts (form.put_entry · e) (entry e).bytes := by
  have f := fields_puts e
  cases e with
  | Root r c p =>
    refine (f.then ((put_string_puts c).then (put_string_puts p))).is (fun o => ?_) (List.append_assoc ..).symm
    simp only [form.put_entry, board.Entry.signature, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
  | Post _ _ _ s | Heads _ _ _ _ s | Show _ _ _ _ s | Bundles _ _ _ s =>
    refine (f.then (put_string_puts s)).is (fun o => ?_) ?_
    · simp only [form.put_entry, board.Entry.signature, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
    · simp only [entry, Entry.bytes, Entry.sig, List.append_nil]

theorem put_seeds_puts (s : Slice (Array U8 32#usize)) : Puts (form.put_seeds · s)
    (Spec.length s.val.length ++ (s.val.map key).flatMap fun x => List.ofFn fun i => (x i).val) := by
  refine ((put_length_puts s.len).then (puts_loop _ s.len (fun i => (s.val[i]?.map fun a => nats a.val).getD [])
    ?_ ?_)).as ?_
  · intro i it it' hi e
    have hi : i.val < s.val.length := by simpa using hi
    refine ⟨_, (puts_array s.val[i.val] rfl).as (by simp [hi]), fun out => ?_⟩
    simp only [form.put_seeds_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_ok s i hi, lift]
  · intro it it' out e
    simp only [form.put_seeds_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  · rw [Slice.len_val, range_flatMap, List.flatMap_map]
    simp only [key_nats]

theorem put_entries_puts (s : Slice board.Entry) : Puts (form.put_entries · s)
    (Spec.length s.val.length ++ (s.val.map entry).flatMap Entry.bytes) := by
  refine ((put_length_puts s.len).then (puts_loop _ s.len (fun i => (s.val[i]?.map fun e => (entry e).bytes).getD [])
    ?_ ?_)).as ?_
  · intro i it it' hi e
    have hi : i.val < s.val.length := by simpa using hi
    refine ⟨_, (put_entry_puts s.val[i.val]).as (by simp [hi]), fun out => ?_⟩
    simp only [form.put_entries_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_ok s i hi]
  · intro it it' out e
    simp only [form.put_entries_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  · rw [Slice.len_val, range_flatMap, List.flatMap_map]

theorem put_place_puts (a : board.Place) : Puts (form.put_place · a) (place a).bytes := by
  obtain ⟨p, hd, ow, sh, bs⟩ := a
  have first {g y} (hg : Puts g y) := (puts_byte p.step).then ((puts_array _ (be32 p.size)).then
    ((puts_array _ (dig_nats p.digest)).then ((puts_array _ (be128 hd)).then ((puts_array _ (be128 ow)).then
      (hg.then (puts_array _ (be128 bs)))))))
  cases sh with
  | none =>
    refine (first (puts_byte 0#u8)).is (fun o => ?_) ?_
    · simp only [form.put_place, lift, bind_tc_ok]
    · simp [place, post, Place.bytes, flagged]
  | some x =>
    refine (first ((puts_byte 1#u8).then ((puts_array _ (be32 x.1)).then (puts_array _ (dig_nats x.2))))).is
      (fun o => ?_) ?_
    · obtain ⟨z, d⟩ := x
      simp only [form.put_place, lift, bind_tc_ok, uncurry_apply_pair]
    · simp [place, post, Place.bytes, flagged]

theorem put_places_puts (steps : Slice U8) (posts : Slice (Option board.Place)) (h : steps.val.length = posts.val.length) :
    Puts (form.put_places · steps posts) ((List.range posts.val.length).flatMap fun i =>
      (nats steps.val).getD i 0 :: flagged Place.bytes (places posts.val (i + 1))) := by
  refine (puts_loop _ posts.len _ ?_ ?_).as (by rw [Slice.len_val])
  · intro i it it' hi e
    have hi : i.val < posts.val.length := by simpa using hi
    have hs : i.val < steps.val.length := by omega
    have g : (nats steps.val).getD i.val 0 = steps.val[i.val].val := by simp [nats, hs]
    rw [g, places_at hi]
    simp only [form.put_places_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_ok _ i hi, index_ok _ i hs]
    cases posts.val[i.val] with
    | none => exact ⟨_, (puts_byte _).then (puts_byte 0#u8), fun out => by simp only [bind_assoc]⟩
    | some a =>
      exact ⟨_, (puts_byte _).then ((puts_byte 1#u8).then (put_place_puts a)), fun out => by simp only [bind_assoc]⟩
  · intro it it' out e
    simp only [form.put_places_loop.body, e, bind_tc_ok, uncurry_apply_pair]

theorem put_session_puts (H : Calls) {c : board.Session} (hc : Formed c) :
    Puts (form.put_session · c) (session H c).bytes := by
  have l1 : c.steps.val.length = c.setup.val.n.val := hc.2.1
  have l2 : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
  refine ((puts_array _ (be16 c.round)).then ((puts_array _ (be16 c.named)).then
    ((puts_byte (IScalar.hcast .U8 (read_discriminant c.stage : Isize))).then ((puts_array _ (be64 c.since)).then
    ((puts_array _ (be128 c.participants)).then ((puts_array _ (be128 c.readers)).then ((put_roots_puts c.roots).then
    (put_places_puts (alloc.vec.Vec.deref c.steps) (alloc.vec.Vec.deref c.posts) (by simp [l1, l2]))))))))).is
    (fun o => by simp only [form.put_session, lift, bind_tc_ok]) ?_
  simp only [Session.bytes, session, rulesOf, rank_cast, deref_val, l2, List.append_assoc, List.range'_eq_map_range,
    List.flatMap_map, Nat.add_comm 1, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]

theorem Puts.fresh {f x} (h : Puts f x) (hw : Wide) (l : x.length < 2 ^ 64) :
    f (alloc.vec.Vec.new U8) ⦃ v => nats v.val = x ⦄ :=
  spec_mono (h _ (by unfold Wide at hw; simp; omega)) fun _ e => by simpa [nats] using e

theorem entry_to_bytes (hw : Wide) (e : board.Entry) (h : (entry e).size < 2 ^ 64) :
    form.Entry.to_bytes e ⦃ v => nats v.val = (entry e).bytes ⦄ :=
  (put_entry_puts e).fresh hw (by rwa [entry_length])

theorem record_to_bytes (hw : Wide) (r : board.Record) (h : (record r).bytes.length < 2 ^ 64) :
    form.Record.to_bytes r ⦃ v => nats v.val = (record r).bytes ⦄ := by
  have rest := (puts_array _ (be64 r.parent)).then ((put_seeds_puts (alloc.vec.Vec.deref r.seeds)).then
    ((put_roots_puts r.next).then (put_entries_puts (alloc.vec.Vec.deref r.entries))))
  simp only [deref_val, List.append_assoc] at rest
  simp only [Record.bytes, record, List.append_assoc, List.length_map] at h ⊢
  unfold form.Record.to_bytes
  simp only [lift, bind_tc_ok, to_vec_eq]
  unfold Wide at hw
  refine spec_mono (rest _ (by
    rw [List.length_append, be_length] at h
    rw [vec_mk_val, to_slice_val, Std.Array.length_eq]
    exact hw ▸ Nat.le_sub_one_of_lt h)) fun v hv => ?_
  rw [hv, vec_mk_val, to_slice_val, be64]

theorem board_to_bytes (hw : Wide) (H : Calls) (x : board.Board) (h : ∀ c ∈ x.session, Formed c) :
    form.Board.to_bytes x ⦃ v => nats v.val = (boardOf H x).bytes ⦄ := by
  obtain ⟨r, s⟩ := x
  have a := roots_length (roots r)
  cases s with
  | none => exact ((put_roots_puts r).then puts_none).fresh hw (by simp; omega)
  | some c =>
    have b : (session H c).bytes.length ≤ 147 + 156 * c.setup.val.n.val := session_length _
    have n := Formed.n128 (h c rfl)
    exact ((put_roots_puts r).then (put_session_puts H (h c rfl))).fresh hw (by rw [List.length_append]; omega)

/-! ## Room -/

theorem counted_le {n : ℕ} (h : n < 128 ^ 3) : counted n ≤ n + 3 := by
  have : Nat.log 128 n < 3 := by
    rcases n with _ | n
    · simp
    · exact Nat.log_lt_of_lt_pow (by omega) h
  unfold counted; omega

theorem short_length {n : ℕ} (h : n ≤ 1024) : (Spec.length n).length ≤ 3 := by
  have := counted_le (n := n) (by omega)
  rw [length_length]; unfold counted at this; omega

theorem entries_length (l : List Entry) : (l.flatMap Entry.bytes).length = (l.map Entry.size).sum := by
  simp [List.length_flatMap, entry_length]

/-- An entry within the caps that counts takes no more than the bound on entries. -/
theorem taken_size {H st} {s : Session} {h e} (hs : SetupOk st) (hr : s.rules = rulesOf st H) (hc : e.Capped)
    (ha : (s.apply h e).isSome) : e.size ≤ 657 + st.t.val * 3310 := by
  obtain ⟨h4, h128, hf, ht, -⟩ := hs
  have sig : counted 3309 ≤ 3312 := counted_le (by norm_num)
  cases e with
  | root r c p =>
    have len : p.length = st.t.val * 3310 := by
      unfold Session.apply at ha
      split_ifs at ha
      · simp only [Session.put, Option.isSome_map, Session.name, hr] at ha
        split at ha
        · obtain ⟨_, k⟩ := Option.isSome_iff_exists.1 ha
          obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k
          split_ifs at k with g
          exact g.1
        · split_ifs at ha with g
          · exact g.2.1
          · cases ha
      · cases ha
    have a := counted_le (n := c.length) (by have := hc.1; omega)
    have b := counted_le (n := p.length) (by have := hc.2; omega)
    have := hc.1
    simp only [Entry.size]
    omega
  | post _ _ _ g | heads _ _ _ _ g | shows _ _ _ _ g | bundles _ _ _ g =>
    have e : g.length = 3309 := hc
    simp only [Entry.size, e]
    omega

theorem roots_apart {a b : Roots} {x : Bytes} (h : a.bytes ++ x = b.bytes) : x = [] := by
  have digest : ∀ {c d : Option Spec.Dig} {u v : Bytes}, flagged Log.bytesOf c ++ u = flagged Log.bytesOf d ++ v → u = v := by
    intro c d u v k
    cases c <;> cases d <;> simp only [flagged, List.cons_append, List.nil_append, List.cons.injEq] at k
    · exact k.2
    · cases k.1
    · cases k.1
    · exact (List.append_inj k.2 (by simp [digest_length])).2
  simp only [Roots.bytes, List.append_assoc] at h
  have := (List.append_inj (digest h) (by simp)).2
  exact digest (this.trans (List.append_nil _).symm)

theorem opening_changes (b b' : Board) (h : b.session = none) (k : b'.session.isSome) : b'.bytes ≠ b.bytes := by
  obtain ⟨a, _⟩ := b
  obtain ⟨a', s'⟩ := b'
  obtain rfl := h
  intro e
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 k
  simp only [Board.bytes, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, List.append_nil] at e
  have := congrArg List.length (roots_apart e)
  simp [Session.bytes] at this

theorem rooms : Rooms := by
  refine ⟨fun H st s h e hs hr hc ha => ?_, fun H st s h pool room members r hs hr hm hp h17 he => ?_, opening_changes,
    fun b w h opens r b' hb e => ?_, fun b => ?_⟩
  · have := taken_size hs hr hc ha
    obtain ⟨-, -, hf, ht, -⟩ := hs
    have q : st.t.val = Consensus.Receipts.quorum st.n.val := by rw [ht, hf]; rfl
    rw [q] at this
    exact this
  · obtain ⟨b1, b2, b3, b4, -⟩ := builds s 0 h pool room
    rw [← he] at b1 b2 b3 b4
    have q : st.t.val ≤ Consensus.Receipts.quorum members := by
      obtain ⟨-, -, hf, ht, -⟩ := hs
      unfold Consensus.Receipts.quorum Consensus.Receipts.faults
      omega
    have sum : (r.entries.map Entry.size).sum ≤ max room (16 + 48 + 593 + Consensus.Receipts.quorum members * 3310) := by
      rcases b4 with k | k
      · exact k.trans (le_max_left ..)
      · obtain ⟨e, k⟩ := List.length_eq_one_iff.1 k
        rw [k] at b1 b3 ⊢
        have a : (Session.apply { s with closed := none } h e).isSome := by
          simp only [Session.block, Option.isSome_map, List.foldlM_cons, List.foldlM_nil] at b1
          generalize Session.apply { s with closed := none } h e = o at b1 ⊢
          cases o
          · cases b1
          · rfl
        have := taken_size (s := { s with closed := none }) hs hr (hp e (b3 e List.mem_cons_self)) a
        refine le_trans ?_ (le_max_right ..)
        have m := Nat.mul_le_mul_right 3310 q
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        exact this.trans (Nat.add_le_add_left m _)
    have l1 := short_length (n := r.seeds.length) (by omega)
    have l2 := short_length b2
    have l3 := roots_length r.next
    have l4 : (r.seeds.flatMap fun s => List.ofFn fun i => (s i).val).length = 32 * r.seeds.length := by
      simp only [List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    simp only [Record.bytes, List.length_append, be_length, entries_length, l4]
    omega
  · simp only [Board.step, if_true, Option.mem_def] at hb
    split_ifs at hb with g
    obtain rfl := Option.some.inj hb
    have none' : b.session = none := by
      by_contra c
      exact opening_changes ⟨r.next, none⟩ b rfl (Option.isSome_iff_ne_none.2 c) e.symm
    rw [← e, g.2, Board.next, none']
    rfl
  · obtain ⟨a, _ | s⟩ := b
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

end Refine.ChainBoard.Proof
