import Refine.Seed.Statement.Log
import Refine.Seed.Proof.OpenCode
import Refine.Seed.Proof.Tree

/-! # Posts on the log -/

namespace Refine.Seed.Log.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow varve Refine.Seed Refine.Seed.Log Rust

/-! ## Wire -/

@[step] theorem digest_at_spec (b : Slice U8) (a : Usize) (h : a.val + 48 ≤ b.length) :
    wire.digest_at b a ⦃ r => r.val = (b.val.drop a.val).take 48 ⦄ := by
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  unfold wire.digest_at
  step*
  · simp only [Slice.length, s_post, Array.repeat_val, List.length_replicate]; scalar_tac
  · have hl : s2.val.length = (48#usize : Usize).val := by rw [s2_post]; scalar_tac
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ hl, s2_post, s1_post]
    simp [List.slice, i_post, hD]

@[step] theorem key_at_spec (b : Slice U8) (a : Usize) (h : a.val + 32 ≤ b.length) :
    wire.key_at b a ⦃ r => r.val = (b.val.drop a.val).take 32 ⦄ := by
  have hK : wire.KEY.val = 32 := by unfold wire.KEY; rfl
  unfold wire.key_at
  step*
  · simp only [Slice.length, s_post, Array.repeat_val, List.length_replicate]; scalar_tac
  · have hl : s2.val.length = (32#usize : Usize).val := by rw [s2_post]; scalar_tac
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ hl, s2_post, s1_post]
    simp [List.slice, i_post, hK]

theorem nats_getD (l : List U8) (i : ℕ) (h : i < l.length) : (nats l).getD i 0 = l[i].val := by
  simp [nats, List.getD_eq_getElem?_getD, h]

@[step] theorem length_at_spec (b : Slice U8) (a : Usize) (h : a.val + 4 ≤ b.length) :
    wire.length_at b a ⦃ r => r.val = lengthAt (nats b.val) a.val ⦄ := by
  unfold wire.length_at
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  simp only [lift, bind_tc_ok, spec_ok]
  have hc : ∀ y : U32, (UScalar.cast .Usize y).val = y.val := fun y => by simp
  rw [hc, u32_from_le]
  have hl : b.val.length = b.length := rfl
  simp only [lengthAt, number, bytes, Array.make, Array.from_val, List.map_cons, List.map_nil, Nat.ofDigits_cons,
    Nat.ofDigits_nil, byte]
  rw [nats_getD _ _ (by omega), nats_getD _ _ (by omega), nats_getD _ _ (by omega), nats_getD _ _ (by omega)]
  simp only [hi, hi2, hi4, hi6, hi1, hi3, hi5]
  push_cast
  ring

@[step] theorem same_spec (a b : Slice U8) : wire.same a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold wire.same
  rw [slice_eq]
  simp

@[step] theorem sized_spec (b : Slice U8) (a : Usize) :
    log.sized b a ⦃ r => r.map range = fieldAt (nats b.val) a.val ⦄ := by
  have hl : (nats b.val).length = b.length := by simp [nats]
  unfold log.sized
  step*
  · rw [fieldAt, if_neg (by rw [hl]; scalar_tac)]; rfl
  · rw [fieldAt, if_neg (by rw [hl]; scalar_tac)]; rfl
  · rw [fieldAt, if_neg (by rw [hl, ← len_post]; scalar_tac)]; rfl
  · rw [fieldAt, if_pos (by rw [hl, ← len_post]; scalar_tac)]
    simp [range, i6_post, i8_post, i7_post, len_post]

theorem wire : Wire := ⟨digest_at_spec, key_at_spec, length_at_spec, same_spec, sized_spec⟩

/-! ## Rings of keys -/

theorem idxOf_nats (l : List U16) (j : U16) : (nats l).idxOf? j.val = l.idxOf? j := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [nats, List.map_cons] at ih ⊢
    by_cases h : x = j
    · subst h; simp [List.idxOf?_cons]
    · have : x.val ≠ j.val := fun e => h (UScalar.eq_of_val_eq e)
      simp [List.idxOf?_cons, h, this, ih]

@[step] theorem new_spec [varve.Ext] : setup.Keyring.new ⦃ r => r.parties.val = [] ∧ r.keys.val = [] ⦄ := by
  unfold setup.Keyring.new
  simp

theorem add_spec [varve.Ext] (keys : setup.Keyring) (j : U16) (k : mldsa.verify.PublicKey)
    (hk : keys.parties.length = keys.keys.length) (hl : keys.keys.length < Usize.max) : setup.Keyring.add keys j k ⦃ r =>
      r.parties.val = keys.parties.val ++ [j] ∧ r.keys.val = keys.keys.val ++ [k] ⦄ := by
  unfold setup.Keyring.add
  step*

theorem signed_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (keys : setup.Keyring) (hk : KeysOk keys) (j : U16)
    (c m s : Slice U8) : setup.Keyring.signed keys j c m s ⦃ y =>
      y = signedBy H keys j.val (nats c.val) (nats m.val) (nats s.val) ⦄ := by
  unfold setup.Keyring.signed
  step as ⟨o, ho⟩
  have hs : signedBy H keys j.val (nats c.val) (nats m.val) (nats s.val) =
      ((keys.parties.val.idxOf? j).bind (keys.keys.val[·]?)).any (H.verify · (nats c.val) (nats m.val) (nats s.val)) := by
    unfold signedBy; rw [idxOf_nats]
  simp only [deref_val] at ho
  rcases o with _ | a
  · simp only [Option.map_none] at ho
    simp only [spec_ok, hs, ← ho, Option.bind_none, Option.any_none]
  · simp only [Option.map_some] at ho
    have ha : a.val < keys.keys.val.length := by
      have := (List.idxOf?_eq_some_iff.1 ho.symm).1
      have hk := hk.1; simp only [alloc.vec.Vec.length] at hk; omega
    step as ⟨pk, hpk⟩
    refine spec_mono (hH.2.2.2 pk c m s (hk.2 pk (hpk ▸ List.getElem_mem ha))) ?_
    intro y hy
    rw [hy, hs, ← ho]
    simp [List.getElem?_eq_getElem ha, hpk]

/-! ## Writing -/

theorem bytesOf_dig (a : Array U8 48#usize) : bytesOf (dig a) = nats a.val := by
  have hl : a.val.length = 48 := by simp
  apply List.ext_getElem (by simp [bytesOf, nats, hl])
  intro i h1 h2
  simp only [bytesOf, List.getElem_ofFn, dig, nats, List.getElem_map]
  have hi : i < a.val.length := by simpa [nats] using h2
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, byte]

@[step] theorem part_digest_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (b : Slice U8) :
    log.part_digest b ⦃ d => dig d = H.part (nats b.val) ⦄ := by
  unfold log.part_digest
  exact hH.1 b

theorem post_id_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (run : Array U8 48#usize) (j : U16) (b : Slice U8) :
    log.post_id run j b ⦃ d => dig d = H.post (dig run) (j.val % 256) (nats b.val) ⦄ := by
  unfold log.post_id
  simp only [lift, bind_tc_ok]
  refine spec_mono (hH.2.1 run _ b) ?_
  intro d hd
  rw [hd]
  congr 1

theorem head_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (step : U8) (body : Slice U8)
    (parts : Slice (alloc.vec.Vec U8)) (hb : 2 + 48 * parts.length + body.length ≤ Usize.max) :
    log.head step body parts ⦃ h => nats h.val = headOf H step.val (nats body.val) (strings parts) ∧
      h.length = 2 + 48 * parts.length + body.length ⦄ := by
  unfold log.head log.head_loop
  simp only [lift, bind_tc_ok]
  have hpl : parts.len.val = parts.length := by simp
  apply spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U8) => nats v.val =
      [step.val, parts.length % 256] ++ ((strings parts).take k).flatMap (fun p => bytesOf (H.part p)) ∧
      v.length = 2 + 48 * k) (fun v : alloc.vec.Vec U8 => nats v.val =
      [step.val, parts.length % 256] ++ (strings parts).flatMap (fun p => bytesOf (H.part p)) ∧
      v.length = 2 + 48 * parts.length) _ _ _ (by simp) ?_ ?_ ?_)
  · intro v ⟨hv1, hv2⟩
    have hvl : v.val.length = 2 + 48 * parts.length := hv2
    step*
    have hsl : (strings parts).length = parts.length := by simp [strings]
    refine ⟨?_, ?_⟩
    · rw [h_post]
      simp only [nats, List.map_append] at hv1 ⊢
      rw [hv1, headOf, hsl]
    · show (↑h : List U8).length = _
      rw [h_post, List.length_append, hvl]
  · simp [alloc.slice.Slice.into_vec, Array.make, Array.to_slice, nats, UScalar.cast_val_eq, hpl]
  · intro i it it' s hi e ⟨h1, h2⟩
    unfold log.head_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < parts.val.length := by simpa using hi
    step as ⟨v, hv⟩
    apply spec_bind (part_digest_spec H hH _)
    intro a ha
    simp only [lift, bind_tc_ok]
    have hsl : s.val.length = 2 + 48 * i.val := h2
    have hal : a.val.length = 48 := by simp
    have hbound : s.val.length + (Array.to_slice a).val.length ≤ Usize.max := by
      simp [hal, hsl]; scalar_tac
    step as ⟨s', hs'⟩
    refine ⟨s', rfl, ?_, ?_⟩
    · rw [hs']
      simp only [nats, List.map_append] at h1 ⊢
      rw [h1, List.take_add_one]
      have hget : (strings parts)[i.val]? = some (nats v.val) := by
        simp [strings, hv, hi']
      rw [hget]
      simp only [Option.toList_some, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      congr 2
      simp only [deref_val] at ha
      rw [← ha, bytesOf_dig]
      simp [nats]
    · show (↑s' : List U8).length = _
      rw [hs', List.length_append, hsl]; simp [hal]; ring
  · intro it it' s e ⟨h1, h2⟩
    unfold log.head_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨s, rfl, ?_, ?_⟩
    · rw [h1, hpl, List.take_of_length_le (by simp [strings])]
    · rw [h2, hpl]

theorem nats_append {ty : UScalarTy} (a b : List (UScalar ty)) : nats (a ++ b) = nats a ++ nats b := List.map_append
theorem nats_length {ty : UScalarTy} (a : List (UScalar ty)) : (nats a).length = a.length := List.length_map _
theorem frame_length (x : List ℕ) : (frame x).length = 4 + x.length := by simp [frame]; omega
theorem nats_bytes (l : List U8) : nats l = (bytes l).map Fin.val := by simp [nats, bytes, byte]

theorem context_val : nats log.CONTEXT.val = context := by
  have : context = [118, 97, 114, 118, 101, 45, 115, 101, 101, 100, 47, 112, 111, 115, 116] := by decide
  rw [this]
  unfold log.CONTEXT
  rw [to_slice_val]
  rfl

theorem id_of_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (run : Array U8 48#usize) (j : U16) (step : U8)
    (body : Slice U8) (parts : Slice (alloc.vec.Vec U8)) (hb : 2 + 48 * parts.length + body.length ≤ Usize.max) :
    log.id_of run j step body parts ⦃ d => dig d = idOf H (dig run) j.val step.val (nats body.val) (strings parts) ⦄ := by
  unfold log.id_of
  apply spec_bind (head_spec H hH step body parts hb)
  rintro v ⟨hv, -⟩
  refine spec_mono (post_id_spec H hH run j _) fun d hd => ?_
  rw [hd, deref_val, hv, idOf]

theorem log_signed_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (keys : setup.Keyring) (hk : KeysOk keys)
    (run : Array U8 48#usize) (step : U8) (j : U16) (body s : Slice U8) (hb : 2 + body.length ≤ Usize.max) :
    log.signed keys run step j body s ⦃ y =>
      y = signedBy H keys j.val context (bytesOf (idOf H (dig run) j.val step.val (nats body.val) [])) (nats s.val) ⦄ := by
  unfold log.signed
  simp only [lift, bind_tc_ok]
  have e : strings (Array.to_slice (Std.Array.empty (alloc.vec.Vec U8))) = [] := by simp [strings, Std.Array.empty]
  have e' : (Array.to_slice (Std.Array.empty (alloc.vec.Vec U8))).length = 0 := by simp
  apply spec_bind (id_of_spec H hH run j step body _ (by omega))
  intro a ha
  refine spec_mono (signed_spec H hH keys hk j _ _ s) fun y hy => ?_
  rw [hy, context_val, to_slice_val, ← bytesOf_dig, ha, e]

theorem keyrings [varve.Ext] : Keyrings :=
  ⟨new_spec, add_spec, fun H keys hH hk => ⟨signed_spec H hH keys hk, log_signed_spec H hH keys hk⟩⟩

@[step] theorem push_sized_spec (out : alloc.vec.Vec U8) (b : Slice U8) (h : out.length + 4 + b.length ≤ Usize.max) :
    log.push_sized out b ⦃ r => nats r.val = nats out.val ++ frame (nats b.val) ∧ r.length = out.length + 4 + b.length ⦄ := by
  unfold log.push_sized
  simp only [lift, bind_tc_ok]
  have hle := u32_to_le (UScalar.cast .U32 b.len)
  have h4 : (core.num.U32.to_le_bytes (UScalar.cast .U32 b.len)).val.length = 4 := by simp
  have hb : b.length = b.val.length := rfl
  have ho : out.length = out.val.length := rfl
  apply spec_bind (extend_spec _ _ (by rw [to_slice_val, h4]; omega))
  intro o1 h1
  rw [to_slice_val] at h1
  refine spec_mono (extend_spec _ _ (by rw [h1, List.length_append, h4]; omega)) fun r hr => ⟨?_, ?_⟩
  · rw [hr, h1, nats_append, nats_append, nats_bytes (core.num.U32.to_le_bytes _).val, hle, UScalar.cast_val_eq, frame,
      nats_length, List.append_assoc]
    congr 2
    simp only [le, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      Fin.val_ofNat, Slice.len_val, UScalarTy.numBits, List.cons.injEq, and_true]
    omega
  · show r.val.length = _
    rw [hr, h1, List.length_append, List.length_append, h4]

theorem take_succ_strings (parts : Slice (alloc.vec.Vec U8)) (i : ℕ) (h : i < parts.val.length) :
    (strings parts).take (i + 1) = (strings parts).take i ++ [nats parts.val[i].val] := by
  rw [List.take_add_one]; simp [strings, h]

theorem flatMap_take_le {α β : Type} (f : α → List β) (l : List α) (i : ℕ) :
    ((l.take i).flatMap f).length ≤ (l.flatMap f).length := by
  conv_rhs => rw [← List.take_append_drop i l, List.flatMap_append, List.length_append]
  omega

theorem framed_spec (head sig : Slice U8) (parts : Slice (alloc.vec.Vec U8))
    (h : (replyOf (nats head.val) (nats sig.val) (strings parts)).length ≤ Usize.max) :
    log.framed head sig parts ⦃ r => nats r.val = replyOf (nats head.val) (nats sig.val) (strings parts) ⦄ := by
  unfold log.framed log.framed_loop
  simp only [replyOf, List.length_append, frame_length, nats_length] at h
  have hh : head.length = head.val.length := rfl
  have hs : sig.length = sig.val.length := rfl
  apply spec_bind (push_sized_spec _ head (by simp; omega))
  rintro o1 ⟨e1, l1⟩
  apply spec_bind (push_sized_spec _ sig (by rw [l1]; simp; omega))
  rintro o2 ⟨e2, l2⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => nats v.val =
    frame (nats head.val) ++ frame (nats sig.val) ++ ((strings parts).take k).flatMap frame) _ _ _ _ (by simp)
    (by rw [e2, e1]; simp [nats]) ?_ ?_
  · intro i it it' s hi e h1
    unfold log.framed_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < parts.val.length := by simpa using hi
    step as ⟨v, hv⟩
    have hl := congrArg List.length h1
    have ht := flatMap_take_le frame (strings parts) (i.val + 1)
    rw [take_succ_strings _ _ hi', ← hv] at ht
    simp only [List.length_append, frame_length, nats_length, List.flatMap_append, List.flatMap_singleton] at hl ht
    apply spec_bind (push_sized_spec s _ (by simp only [nums]; omega))
    rintro s' ⟨e', -⟩
    refine ⟨s', rfl, ?_⟩
    rw [e', h1, take_succ_strings _ _ hi', ← hv, deref_val]
    simp
  · intro it it' s e h1
    unfold log.framed_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨s, rfl, ?_⟩
    rw [h1, List.take_of_length_le (by simp [strings]), replyOf]

theorem seal_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (run : Array U8 48#usize) (j : U16) (step : U8)
    (body : Slice U8) (parts : Slice (alloc.vec.Vec U8)) (hb : 2 + 48 * parts.length + body.length ≤ Usize.max)
    (k : ext.SigningKey) (rnd : Array U8 32#usize) (hk : SigningOk k)
    (hw : ∀ x ∈ written H k j.val (dig run) step.val (nats body.val) (strings parts) (key rnd), x.length ≤ Usize.max) :
    log.seal k j run step body parts rnd ⦃ r => outcome (fun y => nats y.val) r =
      (written H k j.val (dig run) step.val (nats body.val) (strings parts) (key rnd)).elim (.inr .Signing) .inl ⦄ := by
  unfold log.seal
  apply spec_bind (head_spec H hH step body parts hb)
  rintro v ⟨hv, -⟩
  simp only [ct.open_slice, lift, bind_tc_ok]
  apply spec_bind (post_id_spec H hH run j _)
  intro a ha
  apply spec_bind (hH.2.2.1 k _ _ rnd hk)
  intro o ho
  rw [deref_val, hv] at ha
  rw [context_val, to_slice_val, ← bytesOf_dig, ha] at ho
  have ew : written H k j.val (dig run) step.val (nats body.val) (strings parts) (key rnd) =
      (o.map fun y => nats y.val).map (replyOf (nats v.val) · (strings parts)) := by rw [written, idOf, ho, hv]
  rw [ew] at hw ⊢
  rcases o with _ | sg
  · simp [outcome]
  · apply spec_bind (framed_spec _ _ parts (by rw [deref_val, deref_val]; exact hw _ rfl))
    intro r hr
    simp only [deref_val] at hr
    simp [outcome, hr]

theorem writing [varve.Ext] : Writing := fun H hH =>
  ⟨part_digest_spec H hH, fun run j step body parts hb =>
    ⟨id_of_spec H hH run j step body parts hb, seal_spec H hH run j step body parts hb⟩⟩

/-! ## Fields -/

theorem lengthAt_drop (b : List ℕ) (a : ℕ) : lengthAt b a = lengthAt (b.drop a) 0 := by
  simp [lengthAt, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem within_eq (b : List ℕ) (x y : ℕ) : within b (x, y) = (b.drop x).take (y - x) := by
  simp [within, List.drop_take]

theorem fieldAt_some {b : List ℕ} {a : ℕ} {x : Range} (h : fieldAt b a = some x) :
    x.1 = a + 4 ∧ x.2 = a + 4 + lengthAt b a ∧ x.2 ≤ b.length := by
  unfold fieldAt at h
  split at h
  · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl, ‹_›⟩
  · cases h

/-- A short field at place a is read back. -/
theorem field_of_frame {b p rest : List ℕ} {a : ℕ} (h : b.drop a = frame p ++ rest) (hp : Short p) :
    fieldAt b a = some (a + 4, a + 4 + p.length) ∧ within b (a + 4, a + 4 + p.length) = p ∧
      b.drop (a + 4 + p.length) = rest ∧ a + 4 + p.length + rest.length = b.length := by
  have hL : lengthAt b a = p.length := by
    rw [lengthAt_drop, h]; unfold Short at hp; simp [lengthAt, frame]; omega
  have hl := congrArg List.length h
  rw [List.length_drop, List.length_append, frame_length] at hl
  have h4 : b.drop (a + 4) = p ++ rest := by rw [← List.drop_drop, h]; simp [frame]
  refine ⟨by rw [fieldAt, hL, if_pos (by omega)], ?_, ?_, by omega⟩
  · rw [within_eq, h4]; simp
  · rw [← List.drop_drop, h4]; simp

/-- The bytes from a field's place on are the field, then the rest. -/
theorem frame_of_field {b : List ℕ} {a : ℕ} {x : Range} (hb : ∀ y ∈ b, y < 256) (h : fieldAt b a = some x) :
    b.drop a = frame (within b x) ++ b.drop x.2 ∧ Short (within b x) ∧ x = (a + 4, a + 4 + (within b x).length) := by
  obtain ⟨h1, h2, h3⟩ := fieldAt_some h
  obtain ⟨x1, x2⟩ := x
  dsimp only at h1 h2 h3
  subst h1
  have hd : ∀ y ∈ b.drop a, y < 256 := fun y hy => hb y (List.mem_of_mem_drop hy)
  have hl : 4 + lengthAt b a ≤ (b.drop a).length := by rw [List.length_drop]; omega
  have e4 : b.drop (a + 4) = (b.drop a).drop 4 := by rw [List.drop_drop]
  have e5 : b.drop x2 = ((b.drop a).drop 4).drop (lengthAt b a) := by rw [List.drop_drop, List.drop_drop, h2, Nat.add_assoc]
  rw [within_eq, e4, e5, show x2 - (a + 4) = lengthAt b a by omega, h2]
  rw [lengthAt_drop] at hl ⊢
  generalize b.drop a = d at hd hl ⊢
  match d, hd, hl with
  | x0 :: x1 :: x2 :: x3 :: t, hd, hl =>
    have := hd x0 (by simp); have := hd x1 (by simp); have := hd x2 (by simp); have := hd x3 (by simp)
    have eL : lengthAt (x0 :: x1 :: x2 :: x3 :: t) 0 = x0 + 2 ^ 8 * x1 + 2 ^ 16 * x2 + 2 ^ 24 * x3 := by simp [lengthAt]
    generalize lengthAt (x0 :: x1 :: x2 :: x3 :: t) 0 = L at eL hl
    have ht : (t.take L).length = L := by simp at hl ⊢; omega
    simp only [List.drop_succ_cons, List.drop_zero, frame, ht, Short, List.cons_append, List.nil_append,
      List.take_append_drop, List.cons.injEq, and_true]
    omega
  | [], _, hl | [_], _, hl | [_, _], _, hl | [_, _, _], _, hl => simp only [List.length_cons, List.length_nil] at hl; omega

theorem nats_lt (l : List U8) : ∀ y ∈ nats l, y < 256 := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  scalar_tac

theorem nats_slice (l : List U8) (x y : ℕ) : nats (l.slice x y) = within (nats l) (x, y) := by
  simp [within_eq, nats, List.slice]

theorem dig_inj {a b : Array U8 48#usize} : dig a = dig b ↔ a = b := by
  refine ⟨fun h => Aeneas.Std.Array.ext _ _ ?_, fun h => h ▸ rfl⟩
  have := congrArg bytesOf h
  rw [bytesOf_dig, bytesOf_dig] at this
  exact List.map_injective_iff.2 (fun x y e => UScalar.eq_of_val_eq e) this

theorem dig_at (a : Array U8 48#usize) (l : List U8) (k : ℕ) (h : a.val = (l.drop k).take 48) (hk : k + 48 ≤ l.length) :
    dig a = fun i => .ofNat 256 ((nats l).getD (k + i.val) 0) := by
  funext i
  have hi := i.isLt
  rw [nats_getD _ _ (by omega)]
  apply Fin.ext
  have : l[k + i.val].val < 256 := by scalar_tac
  simp [dig, h, byte, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k + i.val < l.length by omega),
    Nat.mod_eq_of_lt this]

theorem digests_spec (head : Slice U8) (count : Usize) (h : 2 + 48 * count.val ≤ head.length) :
    log.digests head count ⦃ v => v.val.map dig = digestsIn (nats head.val) count.val ⦄ := by
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  unfold log.digests log.digests_loop
  refine Refine.Seed.Proof.Open.push_loop _ dig _ count _ (by simp) ?_ ?_
  · intro i it it' x hi e hx
    unfold log.digests_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    refine ⟨a, y, ?_, rfl, hy⟩
    rw [dig_at a head.val i1.val ha (by scalar_tac), h1, h0, hD]
  · intro it it' x e
    unfold log.digests_loop.body
    simp only [e, bind_tc_ok]
    simp

/-! ## The coordinator -/

/-- The place after the parts that have these digests, from place a on. -/
def afterFrom (H : Calls) (b : List ℕ) : List Dig → ℕ → Option ℕ
  | [], a => some a
  | d :: ds, a => ((fieldAt b a).bind fun x => if H.part (within b x) = d then some x.2 else none).bind (afterFrom H b ds)

theorem afterFrom_iff (H : Calls) {b : List ℕ} (hb : ∀ y ∈ b, y < 256) (ds : List Dig) (a : ℕ) (ha : a ≤ b.length) :
    afterFrom H b ds a = some b.length ↔
      ∃ parts : List (List ℕ), b.drop a = parts.flatMap frame ∧ (∀ p ∈ parts, Short p) ∧ parts.map H.part = ds := by
  induction ds generalizing a with
  | nil =>
    simp only [afterFrom, Option.some.injEq, List.map_eq_nil_iff]
    constructor
    · rintro rfl; exact ⟨[], by simp, by simp, rfl⟩
    · rintro ⟨_, h, -, rfl⟩
      have := congrArg List.length h
      simp at this; omega
  | cons d ds ih =>
    constructor
    · intro h
      simp only [afterFrom, Option.bind_eq_some_iff] at h
      obtain ⟨y, ⟨x, hx, hy⟩, h⟩ := h
      split at hy
      · obtain rfl := Option.some.inj hy
        obtain ⟨ps, h1, h2, h3⟩ := (ih _ (fieldAt_some hx).2.2).1 h
        obtain ⟨e1, e2, -⟩ := frame_of_field hb hx
        exact ⟨within b x :: ps, by rw [e1, h1]; simp, by simpa [e2] using h2, by simp [*]⟩
      · cases hy
    · rintro ⟨ps, h1, h2, h3⟩
      obtain ⟨p, ps, rfl, hp, hps⟩ := List.map_eq_cons_iff.1 h3
      obtain ⟨e1, e2, e3, e4⟩ := field_of_frame (rest := ps.flatMap frame) (by simpa using h1) (h2 p (by simp))
      simp only [afterFrom, e1, Option.bind_some, e2, hp, if_true]
      exact (ih _ (by omega)).2 ⟨ps, e3, fun q hq => h2 q (by simp [hq]), hps⟩

theorem range_eq {o : log.Span} {x : Range} (h : range o = x) : o.«from».val = x.1 ∧ o.«to».val = x.2 := by
  subst h; exact ⟨rfl, rfl⟩

theorem after_part_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (b : Slice U8) (a : Usize) (d : Array U8 48#usize) :
    log.after_part b a d ⦃ r => r.map (·.val) =
      (fieldAt (nats b.val) a.val).bind fun x => if H.part (within (nats b.val) x) = dig d then some x.2 else none ⦄ := by
  unfold log.after_part
  step as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | x
  · simp
  · obtain ⟨h1, h2, h3⟩ := fieldAt_some ho.symm
    simp only [range, nats_length] at h1 h2 h3
    simp only [branch_some, bind_tc_ok]
    step as ⟨s, hs⟩
    apply spec_bind (part_digest_spec H hH s)
    intro e he
    rw [hs, nats_slice] at he
    simp only [array_eq, bind_tc_ok, Option.map_some, Option.bind_some, range, ← he, dig_inj]
    by_cases c : e = d <;> simp [c]

theorem after_parts_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (b : Slice U8) (a : Usize)
    (ds : Slice (Array U8 48#usize)) :
    log.after_parts b a ds ⦃ r => r.map (·.val) = afterFrom H (nats b.val) (ds.val.map dig) a.val ⦄ := by
  unfold log.after_parts log.after_parts_loop
  refine span_loop stepsSize _ (fun k (x : Usize) => afterFrom H (nats b.val) (ds.val.map dig) a.val =
    afterFrom H (nats b.val) ((ds.val.map dig).drop k) x.val) _ _ _ _ (by simp) ?_ ?_
  · intro i it it' x _ hi e h
    unfold log.after_parts_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < ds.val.length := by simpa using hi
    step as ⟨d, hd⟩
    apply spec_bind (after_part_spec H hH b x d)
    intro o ho
    rw [List.drop_eq_getElem_cons (by simpa using hi'), List.getElem_map, ← hd, afterFrom, ← ho] at h
    rcases o with _ | y
    · simp only [branch_none, from_residual_eq, bind_tc_ok, spec_ok]
      exact .inr ⟨_, rfl, h.symm⟩
    · simp only [branch_some, bind_tc_ok, spec_ok]
      exact .inl ⟨_, rfl, h⟩
  · intro it it' x e h
    unfold log.after_parts_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h, List.drop_of_length_le (by simp)]
    rfl

/-- The head and the signature of a reply. -/
theorem reply_fields {b head sig rest : List ℕ} (h : b = frame head ++ frame sig ++ rest) (h1 : Short head) (h2 : Short sig) :
    fieldAt b 0 = some (4, 4 + head.length) ∧ within b (4, 4 + head.length) = head ∧
    fieldAt b (4 + head.length) = some (4 + head.length + 4, 4 + head.length + 4 + sig.length) ∧
    within b (4 + head.length + 4, 4 + head.length + 4 + sig.length) = sig ∧
    b.drop (4 + head.length + 4 + sig.length) = rest ∧ 4 + head.length + 4 + sig.length + rest.length = b.length := by
  obtain ⟨e1, e2, e3, -⟩ := field_of_frame (a := 0) (b := b) (rest := frame sig ++ rest) (by simp [h]) h1
  simp only [Nat.zero_add] at e1 e2 e3
  obtain ⟨f1, f2, f3, f4⟩ := field_of_frame e3 h2
  exact ⟨e1, e2, f1, f2, f3, f4⟩

theorem whole_iff (H : Calls) {b : List ℕ} (hb : ∀ y ∈ b, y < 256) {x y : Range} (hx : fieldAt b 0 = some x)
    (hy : fieldAt b x.2 = some y) : (∃ head sig parts, Whole H b head sig parts) ↔
      2 + 48 * (within b x).getD 1 0 ≤ (within b x).length ∧
      afterFrom H b (digestsIn (within b x) ((within b x).getD 1 0)) y.2 = some b.length := by
  rw [afterFrom_iff H hb _ _ (fieldAt_some hy).2.2]
  constructor
  · rintro ⟨head, sig, parts, h0, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨e1, e2, e3, -, e5, -⟩ := reply_fields h0 h1 h2
    obtain rfl : x = _ := Option.some.inj (hx.symm.trans e1)
    obtain rfl : y = _ := Option.some.inj (hy.symm.trans e3)
    rw [e2, h5]
    exact ⟨h4, parts, e5, h3, h6.symm⟩
  · rintro ⟨h1, parts, h2, h3, h4⟩
    obtain ⟨e1, e2, -⟩ := frame_of_field hb hx
    obtain ⟨f1, f2, -⟩ := frame_of_field hb hy
    have hl : parts.length = (within b x).getD 1 0 := by simpa [digestsIn] using congrArg List.length h4
    refine ⟨within b x, within b y, parts, ?_, e2, f2, h3, by rw [hl]; exact h1, hl.symm, by rw [hl, h4]⟩
    rw [replyOf, ← h2, List.append_assoc, ← f1, ← e1]; rfl

theorem whole_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (b : Slice U8) :
    log.whole b ⦃ y => (y = true ↔ ∃ head sig parts, Whole H (nats b.val) head sig parts) ⦄ := by
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  unfold log.whole
  step as ⟨o, ho⟩
  rcases o with _ | x
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, h0, h1, h2, -⟩
    rw [(reply_fields h0 h1 h2).1] at ho; cases ho
  step as ⟨o, hy⟩
  have hx : fieldAt (nats b.val) 0 = some (range x) := ho.symm
  rcases o with _ | y
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, h0, h1, h2, -⟩
    obtain ⟨e1, -, e3, -⟩ := reply_fields h0 h1 h2
    rw [(range_eq (Option.some.inj (hx.symm.trans e1))).2, e3] at hy; cases hy
  rw [whole_iff H (nats_lt _) hx (y := range y) hy.symm]
  obtain ⟨h1, h2, h3⟩ := fieldAt_some hx
  simp only [range, nats_length] at h1 h2 h3
  have hw : (within (nats b.val) (range x)).length = x.«to».val - x.«from».val := by
    simp [range, within_eq]; omega
  step as ⟨i, hi⟩
  split
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h, -⟩
    scalar_tac
  step as ⟨i1, hi1⟩
  step as ⟨c, hc⟩
  have ec : (within (nats b.val) (range x)).getD 1 0 = c.val := by
    have : i1.val < b.val.length := by scalar_tac
    rw [hc, ← nats_getD _ _ this, hi1]
    simp only [range, within_eq, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by scalar_tac), List.getElem?_drop]
  rw [ec]
  simp only [lift, bind_tc_ok]
  have hcc : (UScalar.cast .Usize c).val = c.val := by simp
  have hc8 : c.val < 256 := by scalar_tac
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  split
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h, -⟩
    scalar_tac
  step as ⟨s, hs, hsl⟩
  apply spec_bind (digests_spec s _ (by scalar_tac))
  intro v hv
  apply spec_bind (after_parts_spec H hH b _ _)
  intro o ho
  rw [deref_val, hv, hs, nats_slice, hcc] at ho
  have hle : 2 + 48 * c.val ≤ (within (nats b.val) (range x)).length := by scalar_tac
  simp only [hle, true_and]
  rw [show range x = (x.«from».val, x.«to».val) from rfl, show (range y).2 = y.«to».val from rfl, ← ho]
  rcases o with _ | e
  · simp
  · simp only [spec_ok, Option.map_some, Option.some.injEq, nats_length, decide_eq_true_eq]
    scalar_tac

theorem part_for_spec (b : Slice U8) (a : Usize) (r : U16) :
    log.part_for b a r ⦃ x => x.map range = fieldAfter (nats b.val) r.val (a.val, a.val) ⦄ := by
  unfold log.part_for log.part_for_loop
  refine span_loop steps16 _ (fun k (x : log.Span) => fieldAfter (nats b.val) r.val (a.val, a.val) =
    fieldAfter (nats b.val) (r.val - k) (range x)) _ _ _ _ rfl ?_ ?_
  · intro i it it' x _ hi e h
    unfold log.part_for_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨o, ho⟩
    rw [show r.val - i.val = r.val - (i.val + 1) + 1 by omega, fieldAfter, show (range x).2 = x.«to».val from rfl, ← ho] at h
    rcases o with _ | y
    · simp only [branch_none, from_residual_eq, bind_tc_ok, spec_ok]
      exact .inr ⟨_, rfl, h.symm⟩
    · simp only [branch_some, bind_tc_ok, spec_ok]
      exact .inl ⟨_, rfl, h⟩
  · intro it it' x e h
    unfold log.part_for_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h, show r.val - max (0#u16 : U16).val r.val = 0 by simp]
    rfl

theorem cut_spec (b : Slice U8) (r : U16) : log.cut b r ⦃ x => x.map (fun y => (range y.1, range y.2)) =
    (pieces (nats b.val) r.val).map fun y => ((0, y.2.1.2), y.2.2) ⦄ := by
  unfold log.cut pieces
  step as ⟨o, ho⟩
  rw [show fieldAt (nats b.val) 0 = o.map range from ho.symm]
  rcases o with _ | x
  · simp
  simp only [branch_some, bind_tc_ok]
  step as ⟨o, hy⟩
  simp only [Option.map_some, Option.bind_some, show (range x).2 = x.«to».val from rfl, ← hy]
  rcases o with _ | y
  · simp
  simp only [branch_some, bind_tc_ok, Option.map_some, show (range y).2 = y.«to».val from rfl]
  apply spec_bind (part_for_spec b _ r)
  intro o ho
  rw [← ho]
  rcases o with _ | z <;> simp [range]

theorem entry_spec (j : U16) (signed part : Slice U8) (out : alloc.vec.Vec U8)
    (h : out.length + signed.length + part.length + 5 ≤ Usize.max) :
    log.entry j signed part out ⦃ y => nats y.val = nats out.val ++ j.val % 256 :: (nats signed.val ++ frame (nats part.val)) ⦄ := by
  unfold log.entry
  simp only [lift, bind_tc_ok]
  step as ⟨o1, h1⟩
  apply spec_bind (extend_spec _ _ (by rw [h1]; simp only [nums] at h ⊢; omega))
  intro o2 h2
  refine spec_mono (push_sized_spec _ _ (by rw [h1] at h2; simp only [nums, h2] at h ⊢; omega)) fun y hy => ?_
  rw [hy.1, h2, h1, nats_append, nats_append]
  simp [nats, UScalar.cast_val_eq]

theorem fieldAfter_range {b : List ℕ} {k : ℕ} {x y : Range} (h : fieldAfter b k x = some y) (h1 : x.1 ≤ x.2)
    (h2 : x.2 ≤ b.length) : x.1 ≤ y.1 ∧ y.1 ≤ y.2 ∧ y.2 ≤ b.length := by
  induction k generalizing x with
  | zero => obtain rfl := Option.some.inj h; omega
  | succ k ih =>
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e1, e2, e3⟩ := fieldAt_some hz
    have := ih h (by omega) e3
    omega

theorem pieces_some {b : List ℕ} {r : ℕ} {x y z : Range} (h : pieces b r = some (x, y, z)) :
    fieldAt b 0 = some x ∧ fieldAt b x.2 = some y ∧ y.2 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ b.length ∧
      (fieldAfter b r (y.2, y.2) = some z ∨ z = (y.2, y.2)) := by
  simp only [pieces, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, hx, y, hy, rfl, rfl, rfl⟩ := h
  have := (fieldAt_some hy).2.2
  refine ⟨hx, hy, ?_⟩
  cases hz : fieldAfter b r (y.2, y.2) with
  | none => exact ⟨le_rfl, le_rfl, this, .inr rfl⟩
  | some z =>
    have := fieldAfter_range hz le_rfl this
    exact ⟨this.1, this.2.1, this.2.2, .inl rfl⟩

theorem signed_part {b : List ℕ} (hb : ∀ y ∈ b, y < 256) {x y : Range} (hx : fieldAt b 0 = some x)
    (hy : fieldAt b x.2 = some y) : within b (0, y.2) = frame (within b x) ++ frame (within b y) := by
  obtain ⟨e1, -, e3⟩ := frame_of_field hb hx
  obtain ⟨f1, -, f3⟩ := frame_of_field hb hy
  have e : y.2 = (frame (within b x) ++ frame (within b y)).length := by
    rw [List.length_append, frame_length, frame_length]
    have := congrArg Prod.snd e3; have := congrArg Prod.snd f3
    dsimp only at *; omega
  rw [f1, List.drop_zero, ← List.append_assoc] at e1
  rw [within_eq, List.drop_zero, Nat.sub_zero]
  conv_lhs => rw [e1, e]
  exact List.take_left

theorem passed_concat (l : List (List ℕ)) (b : List ℕ) (r : ℕ) : passed (l ++ [b]) r = passed l r ++
    ((pieces b r).map fun x => (l.length + 1, within b x.1, within b x.2.1, within b x.2.2)).toList := by
  simp only [passed, List.zipIdx_append, List.filterMap_append, Nat.zero_add, List.zipIdx_singleton]
  cases h : pieces b r <;> simp [h]

theorem sum_take_le (l : List ℕ) (i : ℕ) : (l.take i).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop i l, List.sum_append]
  omega

theorem deliver_spec (replies : Slice (alloc.vec.Vec U8)) (r : U16) (hn : replies.length < 2 ^ 16)
    (hm : (replies.val.map fun x => x.length + 5).sum ≤ Usize.max) :
    log.deliver replies r ⦃ y => nats y.val = delivered (strings replies) r.val ⦄ := by
  unfold log.deliver log.deliver_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => nats v.val = delivered ((strings replies).take k) r.val ∧
    v.length ≤ ((replies.val.map fun x => x.length + 5).take k).sum) _ _ _ _ (by simp)
    (by simp [delivered, passed, nats]) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    unfold log.deliver_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < replies.val.length := by simpa using hi
    step as ⟨v, hv⟩
    apply spec_bind (cut_spec _ r)
    intro o ho
    have hsum : ((replies.val.map fun x => x.length + 5).take (i.val + 1)).sum =
        ((replies.val.map fun x => x.length + 5).take i.val).sum + (v.length + 5) := by
      rw [List.take_add_one, List.sum_append, hv]; simp [hi']
    have hle := sum_take_le (replies.val.map fun x => x.length + 5) (i.val + 1)
    have hk : ((strings replies).take i.val).length = i.val := by simp [strings]; omega
    rw [deref_val] at ho
    rw [take_succ_strings _ _ hi', ← hv, hsum]
    simp only [delivered, passed_concat, List.flatMap_append, hk] at h1 ⊢
    rcases o with _ | ⟨sg, pt⟩
    · have : pieces (nats v.val) r.val = none := by simpa using ho.symm
      simp only [spec_ok]
      exact ⟨s, rfl, by simp [this, h1], by omega⟩
    · obtain ⟨⟨x, y, z⟩, hp, e'⟩ := Option.map_eq_some_iff.1 ho.symm
      obtain ⟨e1, e2⟩ := Prod.mk.inj e'
      obtain ⟨hx, hy, p1, p2, p3, -⟩ := pieces_some hp
      obtain ⟨a1, a2⟩ := range_eq e1.symm
      obtain ⟨a3, a4⟩ := range_eq e2.symm
      dsimp only at a1 a2 a3 a4
      rw [nats_length] at p3
      simp only [lift, bind_tc_ok]
      have hc : (UScalar.cast .U16 i).val = i.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [nums] at hn; simp; omega)
      step as ⟨i2, hi2⟩
      step as ⟨v1, hv1⟩
      obtain rfl : v1 = v := hv1.trans hv.symm
      step as ⟨s1, hs1, hl1⟩
      step as ⟨v2, hv2⟩
      obtain rfl : v2 = v1 := hv2.trans hv.symm
      step as ⟨s2, hs2, hl2⟩
      apply spec_bind (entry_spec i2 s1 s2 s (by simp only [nums] at *; omega))
      intro y' hy'
      have hl := congrArg List.length hy'
      simp only [nats_length, List.length_append, List.length_cons, frame_length] at hl
      refine ⟨y', rfl, ?_, by simp only [nums] at *; omega⟩
      rw [hy', h1, hp, hs1, hs2, nats_slice, nats_slice, a1, a2, a3, a4, signed_part (nats_lt _) hx hy, hi2, hc]
      simp [itemBytes]
  · rintro it it' s e ⟨h1, -⟩
    unfold log.deliver_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨s, rfl, ?_⟩
    rw [h1, List.take_of_length_le (by simp [strings])]

theorem coordinator [varve.Ext] : Coordinator := ⟨whole_spec, cut_spec, entry_spec, deliver_spec⟩

/-! ## Reading -/

theorem by_spec (ps : Slice log.Post) (j : U16) :
    log.by ps j ⦃ r => r.map (·.val) = (ps.val.map (·.sender)).idxOf? j ⦄ := by
  unfold log.by log.by_loop
  refine span_scan stepsSize _ (fun k => ∀ i, (h : i < ps.val.length) → i < k → ps.val[i].sender ≠ j) _ _ _ (by simp) ?_ ?_
  · rintro i it it' - hi e h
    unfold log.by_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < ps.val.length := by scalar_tac
    step as ⟨a, ha⟩
    split
    · simp only [spec_ok]
      refine .inr ⟨_, rfl, ?_⟩
      symm
      rw [Option.map_some, List.idxOf?_eq_some_iff]
      exact ⟨by simpa using hi', by rw [List.getElem_map, ← ha]; assumption, fun k hk => by
        rw [List.getElem_map]; exact h k (by omega) hk⟩
    · simp only [spec_ok]
      refine .inl ⟨trivial, fun k hk hk' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with c | rfl
      · exact h k hk c
      · rw [← ha]; assumption
  · rintro it it' e h
    unfold log.by_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    symm
    rw [Option.map_none, List.idxOf?_eq_none_iff]
    intro hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact h k hk (by simp; omega) rfl

theorem spanOf_eq (b : List U8) (s : log.Span) : spanOf b s = nats (b.slice s.«from».val s.«to».val) := by
  simp [spanOf, List.slice, List.drop_take]

theorem plain_spec (p : log.Post) (b body : Slice U8) (h : Within b.val p.body) :
    log.plain p b body ⦃ c => (c = true ↔ p.parts.val = [] ∧ spanOf b.val p.body = nats body.val) ⦄ := by
  obtain ⟨w1, w2⟩ := h
  unfold log.plain
  step as ⟨e, he⟩
  subst he
  split
  · rename_i he
    step as ⟨s, hs, hl⟩
    step as ⟨c, hc⟩
    have hp : p.parts.val = [] := List.isEmpty_iff.1 he
    rw [hc, spanOf_eq, ← hs]
    simp only [hp, true_and]
    exact ⟨fun e => e ▸ rfl, fun e => List.map_injective_iff.2 (fun x y e => UScalar.eq_of_val_eq e) e⟩
  · rename_i he
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro hp; simp [hp] at he

theorem count_spec (ps : Slice log.Post) (b body : Slice U8) (h : ∀ p ∈ ps.val, Within b.val p.body) :
    log.count ps b body ⦃ r => r.val = ps.val.countP fun p => p.parts.val = [] ∧ spanOf b.val p.body = nats body.val ⦄ := by
  unfold log.count log.count_loop
  refine index_loop _ (fun k (n : Usize) => n.val = (ps.val.take k).countP fun p =>
      p.parts.val = [] ∧ spanOf b.val p.body = nats body.val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' n hi e hn
    unfold log.count_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < ps.val.length := by simpa using hi
    step as ⟨p, hp⟩
    have hw := h p (hp ▸ List.getElem_mem hi')
    apply spec_bind (plain_spec p b body hw)
    intro c ec
    have hle : n.val ≤ i.val := hn ▸ List.countP_le_length.trans (List.length_take_le ..)
    rw [List.take_add_one, List.countP_append, ← hn, List.getElem?_eq_getElem hi', ← hp]
    split
    · step as ⟨m, hm⟩
      exact ⟨m, rfl, by simp [hm, ec.1 ‹_›]⟩
    · simp only [spec_ok]
      exact ⟨n, rfl, by simp [mt ec.2 ‹_›]⟩
  · intro it it' n e hn
    unfold log.count_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨n, rfl, by rw [hn, List.take_of_length_le (by simp)]⟩

theorem spans_spec (b : Slice U8) (a : Usize) (h : a.val < b.length) :
    log.spans b a ⦃ r => r.map (fun x => (range x.1, range x.2.1, range x.2.2)) =
      (fieldAt (nats b.val) (a.val + 1)).bind fun x => (fieldAt (nats b.val) x.2).bind fun y =>
        (fieldAt (nats b.val) y.2).map (x, y, ·) ⦄ := by
  unfold log.spans
  step as ⟨i, hi⟩
  step as ⟨o, ho⟩
  rw [← hi, ← ho]
  rcases o with _ | x
  · simp
  simp only [branch_some, bind_tc_ok]
  step as ⟨o, hy⟩
  simp only [Option.map_some, Option.bind_some, show (range x).2 = x.«to».val from rfl, ← hy]
  rcases o with _ | y
  · simp
  simp only [branch_some, bind_tc_ok]
  step as ⟨o, hz⟩
  simp only [Option.map_some, Option.bind_some, show (range y).2 = y.«to».val from rfl, ← hz]
  rcases o with _ | z <;> simp

theorem formed_spec (n : Usize) (hd : Slice U8) :
    log.formed n hd ⦃ y => (y = true ↔ 2 ≤ hd.val.length ∧
      ((nats hd.val).getD 1 0 = 0 ∨ (nats hd.val).getD 1 0 = n.val) ∧ 2 + 48 * (nats hd.val).getD 1 0 ≤ hd.val.length) ⦄ := by
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  unfold log.formed
  dsimp only
  split
  · have h2 : 2 ≤ hd.val.length := by scalar_tac
    step as ⟨c, hc⟩
    have ec : (nats hd.val).getD 1 0 = c.val := by rw [hc]; exact nats_getD _ _ (by scalar_tac)
    have hc8 : c.val < 256 := by scalar_tac
    rw [ec]
    have e1 : hd.index_usize 1#usize = ok c := by
      obtain ⟨x, hx, ex⟩ := spec_imp_exists (Slice.index_usize_spec hd 1#usize (by scalar_tac))
      rw [hx, ex, hc]; rfl
    simp only [e1, lift, bind_tc_ok]
    generalize hcc : UScalar.cast .Usize c = k
    have ek : k.val = c.val := by rw [← hcc]; simp
    split
    · step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      simp only [decide_eq_true_eq]
      constructor <;> intro h <;> scalar_tac
    · split
      · step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        simp only [decide_eq_true_eq]
        constructor <;> intro h <;> scalar_tac
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro h; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h; scalar_tac

theorem check_spec [varve.Ext] (H : Calls) (n : Usize) (keys : setup.Keyring) (run : Array U8 48#usize) (step : U8)
    (r : U16) (b : Slice U8) (hH : CallsAre H) (hk : KeysOk keys) (r1 : 1 ≤ r.val) (r2 : r.val ≤ n.val) (j : U16)
    (head sig part : log.Span) (w1 : Within b.val head) (w2 : Within b.val sig) (w3 : Within b.val part) :
    log.check n keys run step r b j head sig part ⦃ p => p.map posted =
      accept H n.val keys (dig run) step.val r.val (nats b.val) ⟨j.val, range head, range sig, range part⟩ ⦄ := by
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  obtain ⟨a1, a2⟩ := w1
  obtain ⟨a3, a4⟩ := w2
  obtain ⟨a5, a6⟩ := w3
  unfold log.check accept
  step as ⟨hd, hhd, hl⟩
  have eh : within (nats b.val) (range head) = nats hd.val := by rw [hhd, nats_slice]; rfl
  simp only [eh, nats_length]
  step as ⟨em, hem⟩
  have hne : nats hd.val ≠ [] ↔ ¬ em = true := by rw [hem]; simp [nats]
  simp only [hne]
  cases em
  swap
  · simp
  have hpos : 0 < hd.val.length := by
    have := hne.2 (by simp)
    exact List.length_pos_iff.2 fun e => this (by simp [e, nats])
  simp only [Bool.false_eq_true, if_false, not_false_eq_true, true_and]
  step as ⟨s, hs⟩
  have es : (nats hd.val).getD 0 0 = s.val := by rw [hs]; exact nats_getD _ _ (by scalar_tac)
  split
  · rw [if_neg (fun h => by have := h.1; scalar_tac)]; simp
  have est : s.val = step.val := by scalar_tac
  simp only [lift, bind_tc_ok, es, est, true_and]
  apply spec_bind (post_id_spec H hH run j hd)
  intro id hid
  step as ⟨s1, hs1, _⟩
  apply spec_bind (signed_spec H hH keys hk j _ _ s1)
  intro y hy
  rw [context_val, to_slice_val, ← bytesOf_dig, hid, hs1, nats_slice] at hy
  simp only [show range sig = (sig.«from».val, sig.«to».val) from rfl, ← hy]
  cases y
  · simp
  simp only [if_true]
  apply spec_bind (formed_spec n hd)
  intro fm hfm
  simp only [← hfm]
  cases fm
  · have z : dig (Array.repeat 48#usize 0#u8) = 0 := by
      funext i
      have : (Array.repeat 48#usize 0#u8).val[i.val]! = 0#u8 := by
        rw [Array.repeat_val, getElem!_pos _ _ (by simp), List.getElem_replicate]
      rw [dig, this]; rfl
    simp [posted, range, hid, z, alloc.slice.Slice.into_vec]
  obtain ⟨hl2, hkn, hfit⟩ := hfm.1 rfl
  simp only [if_true]
  step as ⟨c, hc⟩
  have ec : (nats hd.val).getD 1 0 = c.val := by rw [hc]; exact nats_getD _ _ (by scalar_tac)
  have hc8 : c.val < 256 := by scalar_tac
  rw [ec] at hkn hfit ⊢
  generalize hcc : UScalar.cast .Usize c = k
  have ek : k.val = c.val := by rw [← hcc]; simp
  rw [← ek] at hkn hfit ⊢
  apply spec_bind (digests_spec hd k hfit)
  intro ps hps
  have hpl : ps.val.length = k.val := by simpa [digestsIn] using congrArg List.length hps
  apply spec_bind (Pₘ := fun x => x.1 = part ∧ (x.2 = true ↔ k.val ≠ 0 ∧
    (digestsIn (nats hd.val) k.val)[r.val - 1]? = some (H.part (within (nats b.val) (range part)))))
  · split
    · step as ⟨s2, hs2, _⟩
      apply spec_bind (part_digest_spec H hH s2)
      intro a ha
      have hr : (UScalar.cast .Usize r).val = r.val := by simp
      step as ⟨i7, hi7⟩
      have hlt : i7.val < ps.val.length := by scalar_tac
      step as ⟨a1, ha1⟩
      rw [hs2, nats_slice] at ha
      simp only [array_eq, bind_tc_ok, spec_ok, true_and, decide_eq_true_eq, ← hps,
        show range part = (part.«from».val, part.«to».val) from rfl, ← ha]
      rw [show r.val - 1 = i7.val by omega, List.getElem?_map, List.getElem?_eq_getElem hlt, ← ha1, Option.map_some,
        Option.some.injEq, dig_inj]
      exact ⟨fun e => ⟨by scalar_tac, e.symm⟩, fun e => e.2.symm⟩
    · simp only [spec_ok, true_and, Bool.false_eq_true, false_iff]
      exact fun h => h.1 (by scalar_tac)
  rintro ⟨p1, came⟩ ⟨rfl, hcame⟩
  dsimp only at hcame ⊢
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have e8 : i8.val = head.«from».val + 2 + 48 * k.val := by rw [hi8, hi6, hi7, hD]
  cases came
  · rw [if_neg (mt hcame.2 (by simp))]
    simp [posted, range, hid, hps, e8]
  · rw [if_pos (hcame.1 rfl)]
    simp [posted, range, hid, hps, e8]

/-! ## What the values mean -/

theorem bytesOf_length (d : Dig) : (bytesOf d).length = 48 := by simp [bytesOf]

theorem flat_length (ds : List Dig) : (ds.flatMap bytesOf).length = 48 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [List.flatMap_cons, List.length_append, ih, bytesOf_length, List.length_cons]; omega

theorem flat_getD (ds : List Dig) (rest : List ℕ) (j : ℕ) (hj : j < ds.length) (i : Fin 48) :
    (ds.flatMap bytesOf ++ rest).getD (48 * j + i.val) 0 = (ds[j] i).val := by
  induction ds generalizing j with
  | nil => cases hj
  | cons d ds ih =>
    rw [List.flatMap_cons, List.append_assoc]
    have hi := i.isLt
    rcases j with _ | j
    · rw [List.getD_append _ _ _ _ (by rw [bytesOf_length]; omega)]
      rw [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem _ _ (by rw [bytesOf_length]; omega)]
      simp only [bytesOf, List.getElem_ofFn, List.getElem_cons_zero]
    · rw [List.getD_append_right _ _ _ _ (by rw [bytesOf_length]; omega), bytesOf_length,
        show 48 * (j + 1) + i.val - 48 = 48 * j + i.val by omega, ih j (by simpa using hj)]
      rfl

/-- The digests after two first bytes are read back. -/
theorem digestsIn_flat (x y : ℕ) (ds : List Dig) (rest : List ℕ) :
    digestsIn ([x, y] ++ ds.flatMap bytesOf ++ rest) ds.length = ds := by
  unfold digestsIn
  apply List.ext_getElem (by simp)
  intro j _ hj
  funext i
  simp only [List.getElem_map, List.getElem_range, List.cons_append, List.nil_append]
  rw [show 2 + 48 * j + i.val = 48 * j + i.val + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ, flat_getD _ _ _ hj]
  exact Fin.ext (Nat.mod_eq_of_lt (ds[j] i).isLt)

theorem headOf_eq (H : Calls) (step : ℕ) (body : List ℕ) (parts : List (List ℕ)) :
    headOf H step body parts = [step, parts.length % 256] ++ (parts.map H.part).flatMap bytesOf ++ body := by
  rw [headOf, List.flatMap_map]

theorem fieldAfter_parts {b : List ℕ} (parts : List (List ℕ)) (hp : ∀ p ∈ parts, Short p) (k : ℕ) (hk : k < parts.length)
    (x : Range) (h : b.drop x.2 = parts.flatMap frame) :
    (fieldAfter b (k + 1) x).map (within b) = some parts[k] := by
  induction parts generalizing k x with
  | nil => cases hk
  | cons p ps ih =>
    obtain ⟨e1, e2, e3, -⟩ := field_of_frame (rest := ps.flatMap frame) (by simpa using h) (hp p (by simp))
    rw [fieldAfter, e1, Option.bind_some]
    rcases k with _ | k
    · simp [fieldAfter, e2]
    · exact ih (fun q hq => hp q (by simp [hq])) k (by simpa using hk) _ e3

theorem fieldAfter_none {b : List ℕ} (parts : List (List ℕ)) (hp : ∀ p ∈ parts, Short p) (k : ℕ) (hk : parts.length ≤ k)
    (x : Range) (h : b.drop x.2 = parts.flatMap frame) : fieldAfter b (k + 1) x = none := by
  induction parts generalizing k x with
  | nil =>
    have := List.drop_eq_nil_iff.1 h
    cases hx : fieldAt b x.2 with
    | none => rw [fieldAfter, hx]; rfl
    | some y => have := fieldAt_some hx; omega
  | cons p ps ih =>
    obtain ⟨e1, -, e3, -⟩ := field_of_frame (rest := ps.flatMap frame) (by simpa using h) (hp p (by simp))
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [fieldAfter, e1, Option.bind_some]
    exact ih (fun q hq => hp q (by simp [hq])) k (by simpa using hk) _ e3

/-- The pieces of a reply with short fields. -/
theorem pieces_reply {head sig : List ℕ} {parts : List (List ℕ)} {r : ℕ} (h1 : Short head) (h2 : Short sig)
    (h3 : ∀ p ∈ parts, Short p) (hr : 1 ≤ r) (b : List ℕ) (h0 : b = replyOf head sig parts) :
    (pieces b r).map (fun x => (within b x.1, within b x.2.1, within b x.2.2)) = some (head, sig, parts.getD (r - 1) []) := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := reply_fields h0 h1 h2
  simp only [pieces, e1, e3, Option.bind_some, Option.map_some, e2, e4]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases hk : k < parts.length
  · obtain ⟨z, hz, ez⟩ := Option.map_eq_some_iff.1
      (fieldAfter_parts _ h3 k hk (4 + head.length + 4 + sig.length, 4 + head.length + 4 + sig.length) e5)
    rw [hz, Option.getD_some, ez, List.getD_eq_getElem _ _ hk]
  · rw [fieldAfter_none _ h3 k (by omega) _ e5, Option.getD_none, List.getD_eq_default _ _ (by omega)]
    simp [within_eq]

theorem whole_means : WholeMeans := by
  refine fun H => ⟨fun step body sig parts hn h1 h2 h3 => ⟨rfl, h1, h2, h3, ?_, ?_, ?_⟩, ?_⟩
  · rw [headOf_eq, List.length_append, List.length_append, flat_length]; simp
  · simp [headOf, Nat.mod_eq_of_lt hn]
  · rw [headOf_eq]
    simpa only [List.length_map] using digestsIn_flat step (parts.length % 256) (parts.map H.part) body
  · rintro b head sig parts r ⟨h0, h1, h2, h3, -⟩ hr
    exact pieces_reply h1 h2 h3 hr b h0

theorem within_drop (b : List ℕ) (x y k : ℕ) : within b (x + k, y) = (within b (x, y)).drop k := by
  simp [within, List.drop_drop]

theorem within_lt {b : List ℕ} (hb : ∀ y ∈ b, y < 256) (x : Range) : ∀ y ∈ within b x, y < 256 :=
  fun y hy => hb y (List.mem_of_mem_take (List.mem_of_mem_drop hy))

theorem digests_flat (t : List ℕ) (ht : ∀ y ∈ t, y < 256) (c : ℕ) (h : 48 * c ≤ t.length) (f : ℕ → Dig)
    (hf : ∀ j < c, ∀ i : Fin 48, f j i = .ofNat 256 (t.getD (48 * j + i.val) 0)) :
    ((List.range c).map f).flatMap bytesOf = t.take (48 * c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, ih (by omega) fun j hj => hf j (by omega),
      show 48 * (c + 1) = 48 * c + 48 by omega, List.take_add]
    congr 1
    simp only [List.map_singleton, List.flatMap_singleton]
    apply List.ext_getElem (by rw [bytesOf_length, List.length_take, List.length_drop]; omega)
    intro i h1 _
    rw [bytesOf_length] at h1
    have hi : 48 * c + i < t.length := by omega
    simp only [bytesOf, List.getElem_ofFn, hf c (by omega), List.getElem_take, List.getElem_drop, Fin.val_ofNat,
      List.getD_eq_getElem _ _ hi]
    exact Nat.mod_eq_of_lt (ht _ (List.getElem_mem hi))

/-- A head is its two first bytes, its digests and its body. -/
theorem head_split {head : List ℕ} (hb : ∀ y ∈ head, y < 256) (c : ℕ) (h : 2 + 48 * c ≤ head.length) :
    head = [head.getD 0 0, head.getD 1 0] ++ (digestsIn head c).flatMap bytesOf ++ head.drop (2 + 48 * c) := by
  match head, hb, h with
  | x :: y :: t, hb, h =>
    rw [digestsIn, digests_flat t (fun z hz => hb z (by simp [hz])) c (by simp at h; omega) _ fun j _ i => by
      rw [show 2 + 48 * j + i.val = 48 * j + i.val + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ],
      show 2 + 48 * c = 48 * c + 1 + 1 by omega]
    simp
  | [], _, h | [_], _, h => simp only [List.length_cons, List.length_nil] at h; omega

/-- An item at place a is read back. -/
theorem fields_of_item {b rest : List ℕ} {a : ℕ} {e : Item} (h : b.drop a = itemBytes e ++ rest) (h1 : Short e.2.1)
    (h2 : Short e.2.2.1) (h3 : Short e.2.2.2) : ∃ x y z, a < b.length ∧ b.getD a 0 = e.1 % 256 ∧
      fieldAt b (a + 1) = some x ∧ fieldAt b x.2 = some y ∧ fieldAt b y.2 = some z ∧ within b x = e.2.1 ∧
      within b y = e.2.2.1 ∧ within b z = e.2.2.2 ∧ b.drop z.2 = rest ∧ z.2 ≤ b.length := by
  have hl : a < b.length := by
    have := congrArg List.length h
    simp only [itemBytes, List.length_drop, List.length_append, List.length_cons] at this; omega
  rw [List.drop_eq_getElem_cons hl, itemBytes, List.cons_append, List.cons.injEq, List.append_assoc, List.append_assoc] at h
  obtain ⟨e1, e2, e3, -⟩ := field_of_frame h.2 h1
  obtain ⟨f1, f2, f3, -⟩ := field_of_frame e3 h2
  obtain ⟨g1, g2, g3, g4⟩ := field_of_frame f3 h3
  exact ⟨_, _, _, hl, by rw [List.getD_eq_getElem _ _ hl, h.1], e1, f1, g1, e2, f2, g2, g3, by dsimp only; omega⟩

/-- Three fields after a byte at place a are an item. -/
theorem item_of_fields {b : List ℕ} {a : ℕ} {x y z : Range} (hb : ∀ y ∈ b, y < 256) (hl : a < b.length)
    (hx : fieldAt b (a + 1) = some x) (hy : fieldAt b x.2 = some y) (hz : fieldAt b y.2 = some z) :
    b.drop a = itemBytes (b.getD a 0, within b x, within b y, within b z) ++ b.drop z.2 ∧ b.getD a 0 < 256 ∧
      Short (within b x) ∧ Short (within b y) ∧ Short (within b z) := by
  obtain ⟨e1, e2, -⟩ := frame_of_field hb hx
  obtain ⟨f1, f2, -⟩ := frame_of_field hb hy
  obtain ⟨g1, g2, -⟩ := frame_of_field hb hz
  have : b.getD a 0 < 256 := by rw [List.getD_eq_getElem _ _ hl]; exact hb _ (List.getElem_mem hl)
  refine ⟨?_, this, e2, f2, g2⟩
  rw [List.drop_eq_getElem_cons hl, e1, f1, g1, itemBytes, Nat.mod_eq_of_lt this, List.getD_eq_getElem _ _ hl]
  simp

/-- A head names no part or n parts, and holds their digests. -/
def Formed (n : ℕ) (head : List ℕ) : Prop :=
  2 ≤ head.length ∧ (head.getD 1 0 = 0 ∨ head.getD 1 0 = n) ∧ 2 + 48 * head.getD 1 0 ≤ head.length

/-- What an accepted post says. -/
theorem accept_some {H : Calls} {n : ℕ} {keys : setup.Keyring} {run : Dig} {step r : ℕ} {b : List ℕ} {e : Entry} {p : Posted}
    (hb : ∀ y ∈ b, y < 256) (h : accept H n keys run step r b e = some p) :
    p.sender = e.sender ∧ p.id = H.post run (e.sender % 256) (within b e.head) ∧
      (within b e.head ≠ [] ∧ (within b e.head).getD 0 0 = step) ∧
      signedBy H keys e.sender context (bytesOf p.id) (within b p.sig) ∧
      ((Formed n (within b e.head) ∧ p.parts = digestsIn (within b e.head) ((within b e.head).getD 1 0) ∧
          within b e.head = [step, p.parts.length] ++ p.parts.flatMap bytesOf ++ within b p.body ∧
          (p.parts.length = 0 ∨ p.parts.length = n)) ∨
        (¬ Formed n (within b e.head) ∧ p.parts = [0] ∧ within b p.body = [] ∧ p.part = none)) ∧
      ∀ x ∈ p.part, p.parts[r - 1]? = some (H.part (within b x)) := by
  simp only [accept] at h
  split at h
  · rename_i hc
    split at h
    · rename_i hf
      obtain rfl := Option.some.inj h
      have hl : (digestsIn (within b e.head) ((within b e.head).getD 1 0)).length = (within b e.head).getD 1 0 := by
        simp [digestsIn]
      refine ⟨rfl, rfl, ⟨hc.1, hc.2.1⟩, hc.2.2, .inl ⟨hf, rfl, ?_, by simpa only [hl] using hf.2.1⟩, fun x hx => ?_⟩
      · dsimp only
        rw [hl, Nat.add_assoc, within_drop, ← hc.2.1, ← head_split (within_lt hb _) _ hf.2.2]
      · dsimp only at hx ⊢
        split at hx
        · obtain rfl := Option.some.inj hx; exact ‹_ ∧ _›.2
        · cases hx
    · rename_i hf
      obtain rfl := Option.some.inj h
      exact ⟨rfl, rfl, ⟨hc.1, hc.2.1⟩, hc.2.2, .inr ⟨hf, rfl, by simp [within_eq], rfl⟩, fun x hx => by cases hx⟩
  · cases h

/-- A written post is accepted. -/
theorem accept_written {H : Calls} {n : ℕ} {keys : setup.Keyring} {run : Dig} {step r : ℕ} {b body sig : List ℕ}
    {parts : List (List ℕ)} {e : Entry} (hn : n < 256) (r1 : 1 ≤ r) (r2 : r ≤ n) (hp : parts.length = 0 ∨ parts.length = n)
    (e1 : within b e.head = headOf H step body parts) (e2 : within b e.sig = sig) (e3 : within b e.part = parts.getD (r - 1) [])
    (hs : signedBy H keys e.sender context (bytesOf (idOf H run e.sender step body parts)) sig) :
    ∃ p ∈ accept H n keys run step r b e, p.sender = e.sender ∧ p.id = idOf H run e.sender step body parts ∧
      p.parts = parts.map H.part ∧ within b p.body = body ∧ within b p.sig = sig ∧ p.part.map (within b) = parts[r - 1]? := by
  have hc : (headOf H step body parts).getD 1 0 = parts.length := by simp [headOf]; omega
  have hd : digestsIn (headOf H step body parts) parts.length = parts.map H.part := by
    rw [headOf_eq]; simpa only [List.length_map] using digestsIn_flat step (parts.length % 256) (parts.map H.part) body
  have hl : ([step, parts.length % 256] ++ (parts.map H.part).flatMap bytesOf).length = 2 + 48 * parts.length := by
    rw [List.length_append, flat_length]; simp
  simp only [accept, e1, e2, e3, hc, hd]
  have hlen : 2 + 48 * parts.length ≤ (headOf H step body parts).length := by
    rw [headOf_eq, List.length_append, hl]; omega
  rw [if_pos ⟨by simp [headOf], by simp [headOf], hs⟩, if_pos ⟨by omega, hp, hlen⟩]
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, e2, ?_⟩
  · dsimp only
    rw [Nat.add_assoc, within_drop, e1, headOf_eq, ← hl, List.drop_left]
  · dsimp only
    rcases hp with h0 | h0
    · rw [if_neg fun h => h.1 h0, List.getElem?_eq_none (by omega)]; rfl
    · have : r - 1 < parts.length := by omega
      rw [if_pos ⟨by omega, by simp [List.getD_eq_getElem?_getD, this]⟩, Option.map_some, e3, List.getD_eq_getElem _ _ this,
        List.getElem?_eq_getElem this]

theorem find_idx (l : List Posted) (j : ℕ) : l.find? (·.sender = j) = ((l.map (·.sender)).idxOf? j).bind (l[·]?) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases c : x.sender = j
    · simp [List.idxOf?_cons, c]
    · rw [List.find?_cons_of_neg (by simpa using c), ih, List.map_cons, List.idxOf?_cons, if_neg (by simpa using c)]
      cases (l.map (·.sender)).idxOf? j <;> rfl

theorem find_set (l : List Posted) (i : ℕ) (x : Posted) (j : ℕ) (h : (l.map (·.sender)).idxOf? x.sender = some i) :
    (l.set i x).find? (·.sender = j) = if x.sender = j then some x else l.find? (·.sender = j) := by
  induction l generalizing i with
  | nil => cases h
  | cons y l ih =>
    rw [List.map_cons, List.idxOf?_cons] at h
    split at h
    · obtain rfl := Option.some.inj h
      have : y.sender = x.sender := by simpa using ‹(y.sender == x.sender) = true›
      by_cases c : x.sender = j <;> simp [c, this]
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      have : y.sender ≠ x.sender := by simpa using ‹¬ (y.sender == x.sender) = true›
      rw [List.set_cons_succ, List.find?_cons, List.find?_cons, ih k hk]
      by_cases c : x.sender = j
      · subst c; simp [this]
      · simp [c]

theorem senders_eq (l : List log.Post) (j : U16) :
    ((l.map posted).map (·.sender)).idxOf? j.val = (l.map (·.sender)).idxOf? j := by
  rw [← idxOf_nats, nats, List.map_map, List.map_map]; rfl

/-- One more post q among the posts of a party, of which o is the first. -/
def admitted (o : Option Posted) (q : Posted) : Posted :=
  match o with
  | none => q
  | some p => { p with twice := p.twice || decide (q.id ≠ p.id), part := if q.id = p.id then q.part.or p.part else p.part }

theorem firstOf_concat (l : List Posted) (q : Posted) (hq : q.twice = false) (j : ℕ) :
    firstOf (l ++ [q]) j = if q.sender = j then some (admitted (firstOf l j) q) else firstOf l j := by
  unfold firstOf
  rw [List.find?_append]
  by_cases c : q.sender = j
  · rw [if_pos c]
    cases h : l.find? (·.sender = j) with
    | none =>
      have hn : ∀ p ∈ l, p.sender ≠ j := fun p hp => by simpa using List.find?_eq_none.1 h p hp
      have h1 : (l.any fun p => decide (p.sender = j ∧ p.id ≠ q.id)) = false := by
        rw [List.any_eq_false]
        intro p hp
        simp [hn p hp]
      have h2 : (l.filter fun p => decide (p.sender = j ∧ p.id = q.id)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp [hn p hp]
      have h3 : [q].find? (·.sender = j) = some q := by simp [c]
      rw [Option.none_or, h3, Option.map_some, Option.map_none, List.any_append, List.filter_append, h1, h2]
      obtain ⟨_, _, _, _, _, pt, _⟩ := q
      simp only at hq c
      cases pt <;> simp [c, admitted, hq]
    | some p =>
      rw [Option.some_or, Option.map_some, Option.map_some, List.any_append, List.filter_append, List.reverse_append,
        List.findSome?_append]
      by_cases d : q.id = p.id
      · cases hp : q.part <;> simp [c, d, admitted, hp]
      · simp [c, d, admitted]
  · rw [if_neg c]
    cases h : l.find? (·.sender = j) <;> simp [c, List.filter_append]

theorem admit_spec (ps : alloc.vec.Vec log.Post) (q : log.Post) (h : ps.length < Usize.max) :
    log.admit ps q ⦃ r => (∀ j, (r.val.map posted).find? (·.sender = j) = if q.sender.val = j then
      some (admitted ((ps.val.map posted).find? (·.sender = j)) (posted q)) else (ps.val.map posted).find? (·.sender = j)) ∧
      r.length ≤ ps.length + 1 ∧
      ∀ p ∈ r.val, p = q ∨ ∃ y ∈ ps.val, p.body = y.body ∧ p.signature = y.signature ∧ (p.part = y.part ∨ p.part = q.part) ⦄ := by
  unfold log.admit
  apply spec_bind (by_spec _ _)
  intro o ho
  rw [deref_val, ← senders_eq] at ho
  have hf := find_idx (ps.val.map posted) q.sender.val
  rw [← ho] at hf
  rcases o with _ | i
  · step as ⟨r, hr⟩
    refine ⟨fun j => ?_, by simp [hr], fun p hp => ?_⟩
    · rw [hr, List.map_append, List.find?_append]
      by_cases c : q.sender.val = j
      · subst c; rw [hf]; simp [admitted, posted]
      · simp [c, posted]
    · rw [hr, List.mem_append, List.mem_singleton] at hp
      exact hp.elim (fun hp => .inr ⟨p, hp, rfl, rfl, .inl rfl⟩) .inl
  · obtain ⟨hi, hs, -⟩ := List.idxOf?_eq_some_iff.1 ho.symm
    have hi' : i.val < ps.val.length := by simpa using hi
    step as ⟨p, hp⟩
    have hsp : p.sender.val = q.sender.val := by simpa [hp, posted] using hs
    have hf' : (ps.val.map posted).find? (·.sender = q.sender.val) = some (posted p) := by
      rw [hf]; simp [hp, hi']
    simp only [array_ne, bind_tc_ok]
    split
    · rename_i hne
      have hne : dig q.id ≠ dig p.id := fun e => by simp [dig_inj.1 e] at hne
      step as ⟨p1, back, hp1, hback⟩
      obtain rfl : p1 = p := hp1.trans hp.symm
      simp only [hback, alloc.vec.Vec.set_val_eq]
      refine ⟨fun j => ?_, by simp, fun y hy => ?_⟩
      · rw [List.map_set, find_set _ _ _ _ ((congrArg (List.idxOf? · _) hsp).trans ho.symm)]
        by_cases c : q.sender.val = j
        · subst c; rw [hf']; simp [admitted, posted, hsp, hne]
        · simp [posted, hsp, c]
      · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · exact .inr ⟨y, hy, rfl, rfl, .inl rfl⟩
        · exact .inr ⟨p1, hp ▸ List.getElem_mem hi', rfl, rfl, .inl rfl⟩
    · rename_i he
      have he : p.id = q.id := by simpa using he
      split
      · rename_i hs'
        obtain ⟨x, hx⟩ : ∃ x, q.part = some x := Option.isSome_iff_exists.1 (by simpa using hs')
        step as ⟨p1, back, hp1, hback⟩
        obtain rfl : p1 = p := hp1.trans hp.symm
        simp only [hback, alloc.vec.Vec.set_val_eq]
        refine ⟨fun j => ?_, by simp, fun y hy => ?_⟩
        · rw [List.map_set, find_set _ _ _ _ ((congrArg (List.idxOf? · _) hsp).trans ho.symm)]
          by_cases c : q.sender.val = j
          · subst c; rw [hf']; simp [admitted, posted, hsp, he, hx]
          · simp [posted, hsp, c]
        · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
          · exact .inr ⟨y, hy, rfl, rfl, .inl rfl⟩
          · exact .inr ⟨p1, hp ▸ List.getElem_mem hi', rfl, rfl, .inr rfl⟩
      · rename_i hs'
        have hx : q.part = none := by simpa using hs'
        simp only [spec_ok]
        refine ⟨fun j => ?_, by omega, fun y hy => .inr ⟨y, hy, rfl, rfl, .inl rfl⟩⟩
        split
        · subst j; rw [hf']; simp [admitted, posted, he, hx]
        · rfl

theorem clone_spec (p : log.Post) : log.Post.Insts.CoreCloneClone.clone p ⦃ r => r = p ⦄ := by
  unfold log.Post.Insts.CoreCloneClone.clone
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 48#usize core.clone.CloneU8).clone)
    (s := p.parts.slice) fun x _ => array_clone x)
  have hv : alloc.vec.CloneVec.clone (core.clone.CloneArray 48#usize core.clone.CloneU8) p.parts = ok p.parts := by
    simp [alloc.vec.CloneVec.clone, e, ← h]
  have ho : core.option.Option.Insts.CoreCloneClone.clone log.Span.Insts.CoreCloneClone p.part = ok p.part := by
    cases p.part <;> simp [core.option.Option.Insts.CoreCloneClone.clone, log.Span.Insts.CoreCloneClone.clone]
  simp [lift, array_clone, hv, ho, log.Span.Insts.CoreCloneClone.clone]

theorem rising_spec (n : Usize) (ps : Slice log.Post) (hn : n.val + 1 < 2 ^ 16) :
    log.rising n ps ⦃ r => r.val.map posted = (List.range' 1 n.val).filterMap
      (fun j => (ps.val.map posted).find? (·.sender = j)) ∧ ∀ p ∈ r.val, p ∈ ps.val ⦄ := by
  unfold log.rising log.rising_loop
  simp only [lift, bind_tc_ok]
  have hc : (UScalar.cast .U16 n).val = n.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨m, hm⟩
  refine span_loop steps16 _ (fun k (v : alloc.vec.Vec log.Post) => v.val.map posted = (List.range' 1 (k - 1)).filterMap
    (fun j => (ps.val.map posted).find? (·.sender = j)) ∧ (∀ p ∈ v.val, p ∈ ps.val) ∧ v.val.length ≤ k) _ _ _ _
    (by simp) ?_ ?_
  · rintro j it it' v h1 hj e ⟨h2, h3, h4⟩
    unfold log.rising_loop.body
    simp only [e, bind_tc_ok]
    apply spec_bind (by_spec _ _)
    intro o ho
    rw [← senders_eq] at ho
    have hf := find_idx (ps.val.map posted) j.val
    rw [← ho] at hf
    have h1' : 1 ≤ j.val := h1
    rw [show j.val + 1 - 1 = j.val - 1 + 1 by omega, List.range'_concat, List.filterMap_append, ← h2,
      show 1 + 1 * (j.val - 1) = j.val by omega, List.filterMap_cons, hf]
    rcases o with _ | i
    · simp only [spec_ok]
      exact .inl ⟨v, rfl, by simp, h3, by omega⟩
    · have hi : i.val < ps.val.length := by simpa using (List.idxOf?_eq_some_iff.1 ho.symm).1
      step as ⟨p, hp⟩
      apply spec_bind (clone_spec p)
      rintro _ rfl
      have := usize_big
      step as ⟨w, hw⟩
      refine .inl ⟨w, rfl, by simp [hw, hp, hi], fun y hy => ?_, by simp [hw]; omega⟩
      rw [hw, List.mem_append, List.mem_singleton] at hy
      exact hy.elim (h3 y) fun e => e ▸ hp ▸ List.getElem_mem hi
  · rintro it it' v e ⟨h2, h3, -⟩
    unfold log.rising_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨v, rfl, ?_, h3⟩
    rw [h2, show max (1#u16 : U16).val m.val - 1 = n.val by simp; omega]

theorem entries_step {b : List ℕ} {a : ℕ} {x y z : Range} (h : a < b.length) (hx : fieldAt b (a + 1) = some x)
    (hy : fieldAt b x.2 = some y) (hz : fieldAt b y.2 = some z) :
    a < z.2 ∧ entriesFrom b a = (entriesFrom b z.2).map (⟨b.getD a 0, x, y, z⟩ :: ·) := by
  have := fieldAt_some hx; have := fieldAt_some hy; have := fieldAt_some hz
  have hl : a < z.2 := by omega
  refine ⟨hl, ?_⟩
  rw [entriesFrom, if_pos h]
  simp only [hx, hy, hz, Option.bind_some, if_pos hl]

theorem entries_cases (b : List ℕ) (a : ℕ) (h : a < b.length) : entriesFrom b a = none ∨
    ∃ x y z, fieldAt b (a + 1) = some x ∧ fieldAt b x.2 = some y ∧ fieldAt b y.2 = some z := by
  rw [entriesFrom, if_pos h]
  rcases hx : fieldAt b (a + 1) with _ | x
  · exact .inl rfl
  rcases hy : fieldAt b x.2 with _ | y
  · exact .inl (by simp [hy])
  rcases hz : fieldAt b y.2 with _ | z
  · exact .inl (by simp [hy, hz])
  exact .inr ⟨x, y, z, rfl, hy, hz⟩

theorem within_of_field {b : List U8} {a : ℕ} {s : log.Span} (h : fieldAt (nats b) a = some (range s)) : Within b s := by
  have := fieldAt_some h
  simp only [range, nats_length] at this
  exact ⟨by omega, this.2.2⟩

theorem accept_ranges {H : Calls} {n : ℕ} {keys : setup.Keyring} {run : Dig} {step r : ℕ} {b : List ℕ} {e : Entry}
    {p : Posted} (h : accept H n keys run step r b e = some p) (he : e.head.1 ≤ e.head.2) :
    p.twice = false ∧ p.body.1 ≤ p.body.2 ∧ p.body.2 = e.head.2 ∧ p.sig = e.sig ∧ ∀ x ∈ p.part, x = e.part := by
  simp only [accept] at h
  split at h
  · split at h
    · rename_i hf
      obtain rfl := Option.some.inj h
      have h1 := hf.2.2
      have : (within b e.head).length ≤ e.head.2 - e.head.1 := by rw [within_eq]; exact List.length_take_le ..
      refine ⟨rfl, by dsimp only; omega, rfl, rfl, fun x hx => ?_⟩
      dsimp only at hx
      split at hx
      · exact (Option.some.inj hx).symm
      · cases hx
    · obtain rfl := Option.some.inj h
      exact ⟨rfl, le_rfl, rfl, rfl, fun x hx => by cases hx⟩
  · cases h

theorem read_spec [varve.Ext] (H : Calls) (n : Usize) (keys : setup.Keyring) (run : Array U8 48#usize) (step : U8)
    (r : U16) (b : Slice U8) (hH : CallsAre H) (hk : KeysOk keys) (hn : n.val + 1 < 2 ^ 16) :
    log.read n keys run step r b ⦃ x =>
      outcome (fun y => y.val.map posted) x = (if 1 ≤ r.val ∧ r.val ≤ n.val then
        (posts H n.val keys (dig run) step.val r.val (nats b.val)).elim (.inr .Malformed) .inl else .inr .Order) ∧
      ∀ y, x = .Ok y → ∀ p ∈ y.val, Within b.val p.body ∧ Within b.val p.signature ∧ ∀ s ∈ p.part, Within b.val s ⦄ := by
  unfold log.read
  split
  · rw [if_neg (fun h => by scalar_tac)]; simp [outcome]
  simp only [lift, bind_tc_ok]
  have hr : (UScalar.cast .Usize r).val = r.val := by simp
  split
  · rw [if_neg (fun h => by scalar_tac)]; simp [outcome]
  have r1 : 1 ≤ r.val := by scalar_tac
  have r2 : r.val ≤ n.val := by scalar_tac
  rw [if_pos ⟨r1, r2⟩]
  unfold log.read_loop
  generalize hA : accept H n.val keys (dig run) step.val r.val (nats b.val) = A
  refine loop.spec_decr_nat (fun x => b.val.length - x.2.val) (fun x => ∃ l : List Posted,
    (entriesFrom (nats b.val) 0).map (·.filterMap A) = (entriesFrom (nats b.val) x.2.val).map (l ++ ·.filterMap A) ∧
    (∀ j, (x.1.val.map posted).find? (·.sender = j) = firstOf l j) ∧ x.1.val.length ≤ x.2.val ∧
    ∀ p ∈ x.1.val, Within b.val p.body ∧ Within b.val p.signature ∧ ∀ s ∈ p.part, Within b.val s) _ _ _ ?_
    ⟨[], by simp, by simp [firstOf], by simp, by simp⟩
  rintro ⟨ps, a⟩ ⟨l, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  have hp : posts H n.val keys (dig run) step.val r.val (nats b.val) = ((entriesFrom (nats b.val) 0).map
      (·.filterMap A)).map fun l => (List.range' 1 n.val).filterMap (firstOf l) := by
    rw [posts, hA, Option.map_map]; rfl
  unfold log.read_loop.body
  dsimp only
  split
  · have ha : a.val < b.val.length := by scalar_tac
    have ha' : a.val < (nats b.val).length := by rwa [nats_length]
    step as ⟨c, hc⟩
    simp only [lift, bind_tc_ok]
    have ec : (UScalar.cast .U16 c).val = (nats b.val).getD a.val 0 := by rw [nats_getD _ _ ha, ← hc]; simp
    apply spec_bind (spans_spec b a ha)
    intro o ho
    rcases o with _ | ⟨x, y, z⟩
    · rcases entries_cases _ _ ha' with e | ⟨x, y, z, hx, hy, hz⟩
      · simp [outcome, hp, h1, e]
      · simp [hx, hy, hz] at ho
    · simp only [Option.map_some, eq_comm (a := some _), Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Prod.mk.injEq] at ho
      obtain ⟨_, hx, _, hy, _, hz, rfl, rfl, rfl⟩ := ho
      obtain ⟨hl, e⟩ := entries_step ha' hx hy hz
      have w1 := within_of_field hx; have w2 := within_of_field hy; have w3 := within_of_field hz
      have hl : a.val < z.«to».val := hl
      have w4 := w3.2
      apply spec_bind (check_spec H n keys run step r b hH hk r1 r2 _ x y z w1 w2 w3)
      intro o ho
      rw [hA, ec] at ho
      rw [e, Option.map_map] at h1
      rcases o with _ | q
      · simp only [spec_ok]
        refine ⟨⟨l, ?_, h2, by omega, h4⟩, by omega⟩
        rw [h1]; congr 1; funext es; simp only [Function.comp_apply, List.filterMap_cons, ← ho]; simp
      · obtain ⟨t1, t2, t3, t4, t5⟩ := accept_ranges (hA ▸ ho.symm) w1.1
        have := b.len.hBounds
        apply spec_bind (admit_spec ps q (by scalar_tac))
        rintro ps' ⟨k1, k2, k3⟩
        simp only [spec_ok]
        refine ⟨⟨l ++ [posted q], ?_, fun j => ?_, by scalar_tac, fun p hp => ?_⟩, by omega⟩
        · rw [h1]; congr 1; funext es; simp only [Function.comp_apply, List.filterMap_cons, ← ho]; simp
        · rw [k1, firstOf_concat _ _ t1, h2]; rfl
        · have hq : Within b.val q.body ∧ Within b.val q.signature ∧ ∀ s ∈ q.part, Within b.val s := by
            simp only [posted, range, Prod.mk.injEq] at t2 t3 t4 t5
            refine ⟨⟨t2, t3 ▸ w1.2⟩, ⟨t4.1 ▸ t4.2 ▸ w2.1, t4.2 ▸ w2.2⟩, fun s hs => ?_⟩
            obtain ⟨u1, u2⟩ := range_eq (t5 (range s) (Option.mem_map_of_mem _ hs))
            exact ⟨u1 ▸ u2 ▸ w3.1, u2 ▸ w3.2⟩
          rcases k3 p hp with rfl | ⟨y', hy', e1, e2, e3 | e3⟩
          · exact hq
          · rw [e1, e2, e3]; exact h4 y' hy'
          · rw [e1, e2, e3]; exact ⟨(h4 y' hy').1, (h4 y' hy').2.1, hq.2.2⟩
  · apply spec_bind (rising_spec n _ hn)
    rintro v ⟨k1, k2⟩
    rw [show entriesFrom (nats b.val) a.val = some [] by rw [entriesFrom, if_neg (by rw [nats_length]; scalar_tac)]] at h1
    simp only [spec_ok, deref_val] at k1 k2 ⊢
    refine ⟨?_, fun y hy p hp => h4 p (k2 p ?_)⟩
    · simp [outcome, hp, h1, k1, h2]
    · cases hy; exact hp

theorem reading [varve.Ext] : Reading :=
  ⟨fun H n keys run step r b hH hk => ⟨check_spec H n keys run step r b hH hk, read_spec H n keys run step r b hH hk⟩,
    by_spec, count_spec⟩

theorem entries_items {b : List ℕ} (hb : ∀ y ∈ b, y < 256) (a : ℕ) (ha : a ≤ b.length) (items : List Item) :
    (entriesFrom b a).map (·.map fun e => (e.sender, within b e.head, within b e.sig, within b e.part)) = some items ↔
      b.drop a = items.flatMap itemBytes ∧ ∀ e ∈ items, e.1 < 256 ∧ Short e.2.1 ∧ Short e.2.2.1 ∧ Short e.2.2.2 := by
  induction items generalizing a with
  | nil =>
    simp only [List.flatMap_nil, List.drop_eq_nil_iff, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    by_cases h : a < b.length
    · refine iff_of_false ?_ (by omega)
      rcases entries_cases b a h with e | ⟨x, y, z, hx, hy, hz⟩
      · simp [e]
      · simp [(entries_step h hx hy hz).2]
    · rw [entriesFrom, if_neg h]; simp; omega
  | cons e items ih =>
    constructor
    · intro h
      have hl : a < b.length := by
        by_contra c
        rw [entriesFrom, if_neg c] at h; cases h
      rcases entries_cases b a hl with e' | ⟨x, y, z, hx, hy, hz⟩
      · rw [e'] at h; cases h
      rw [(entries_step hl hx hy hz).2, Option.map_map] at h
      obtain ⟨es, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [Function.comp_apply, List.map_cons, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      obtain ⟨k1, k2⟩ := (ih z.2 (fieldAt_some hz).2.2).1 (by rw [h1, Option.map_some, h2])
      obtain ⟨f1, f2⟩ := item_of_fields hb hl hx hy hz
      exact ⟨by rw [f1, k1, List.flatMap_cons], List.forall_mem_cons.2 ⟨f2, k2⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨s0, s1, s2, s3⟩, h2⟩ := List.forall_mem_cons.1 h2
      obtain ⟨x, y, z, hl, e0, hx, hy, hz, e1, e2, e3, e4, e5⟩ := fields_of_item (h1.trans List.flatMap_cons) s1 s2 s3
      obtain ⟨es, k1, k2⟩ := Option.map_eq_some_iff.1 ((ih z.2 e5).2 ⟨e4, h2⟩)
      rw [(entries_step hl hx hy hz).2, k1]
      simp only [Option.map_some, List.map_cons, k2, e0, e1, e2, e3, Nat.mod_eq_of_lt s0]

theorem entries_mean : EntriesMean := fun _ items hb => entries_items hb 0 (Nat.zero_le _) items

theorem entries_sender {b : List ℕ} (hb : ∀ y ∈ b, y < 256) {es : List Entry} (h : entriesFrom b 0 = some es) :
    ∀ e ∈ es, e.sender < 256 := fun e he =>
  (((entries_items hb 0 (Nat.zero_le _) _).1 (by rw [h]; rfl)).2 _ (List.mem_map_of_mem he)).1

theorem firstOf_some {l : List Posted} {j : ℕ} {p : Posted} (h : firstOf l j = some p) : p.sender = j ∧
    ∃ q ∈ l, l.find? (·.sender = j) = some q ∧ ∃ pt, pt = (l.filter fun x => x.sender = j ∧ x.id = q.id).reverse.findSome? (·.part) ∧
      p = { q with twice := l.any fun x => x.sender = j ∧ x.id ≠ q.id, part := pt } := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨by simpa using List.find?_some hq, q, List.mem_of_find?_eq_some hq, hq, _, rfl, rfl⟩

theorem rising_senders (l : List Posted) (n : ℕ) :
    (((List.range' 1 n).filterMap (firstOf l)).map (·.sender)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  refine List.Pairwise.filterMap _ (fun a a' h p hp q hq => ?_) (List.pairwise_lt_range' (s := 1) (n := n))
  rw [(firstOf_some hp).1, (firstOf_some hq).1]; exact h

theorem cast_inj {x y : ℕ} (hx : x < 256) (hy : y < 256) (h : (x : F) = y) : x = y := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem inbox_of_mem {ps : List Posted} (h1 : (ps.map (·.sender)).Pairwise (· < ·)) (h2 : ∀ p ∈ ps, p.sender < 256)
    {p : Posted} (hp : p ∈ ps) : (ps.find? fun q => (q.sender : F) = p.sender) = some p := by
  induction ps with
  | nil => cases hp
  | cons q ps ih =>
    rw [List.map_cons, List.pairwise_cons] at h1
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp
    · have := h1.1 _ (List.mem_map_of_mem hp')
      rw [List.find?_cons_of_neg (by
        simpa using fun e => this.ne (cast_inj (h2 q (by simp)) (h2 p hp) e))]
      exact ih h1.2 (fun x hx => h2 x (by simp [hx])) hp'

theorem posts_mem {H : Calls} {n : ℕ} {keys : setup.Keyring} {run : Dig} {step r : ℕ} {b : List ℕ} {es : List Entry}
    (hb : ∀ y ∈ b, y < 256) (he : entriesFrom b 0 = some es) {p : Posted}
    (hp : p ∈ (List.range' 1 n).filterMap (firstOf (es.filterMap (accept H n keys run step r b)))) :
    1 ≤ p.sender ∧ p.sender ≤ n ∧ p.sender < 256 ∧
      firstOf (es.filterMap (accept H n keys run step r b)) p.sender = some p := by
  obtain ⟨j, hj, h⟩ := List.mem_filterMap.1 hp
  obtain ⟨rfl, q, hq, -, _, -, e⟩ := firstOf_some h
  obtain ⟨x, hx, ha⟩ := List.mem_filterMap.1 hq
  rw [List.mem_range'_1] at hj
  have : p.sender = x.sender := by rw [e]; exact (accept_some hb ha).1
  exact ⟨hj.1, by omega, this ▸ entries_sender hb he x hx, h⟩

theorem posts_mean : PostsMean := by
  intro H n keys run step r b hb ps hps
  obtain ⟨es, he, rfl⟩ := Option.map_eq_some_iff.1 hps
  have h1 := rising_senders (es.filterMap (accept H n keys run step r b)) n
  have h2 := fun p hp => posts_mem (H := H) (n := n) (keys := keys) (run := run) (step := step) (r := r) hb he (p := p) hp
  refine ⟨h1, fun p hp => ⟨(h2 p hp).1, (h2 p hp).2.1, (h2 p hp).2.2.1, ?_⟩, fun j m hm => ?_⟩
  · rw [inbox, inbox_of_mem h1 (fun q hq => (h2 q hq).2.2.1) hp]; rfl
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨k1, k2, k3, k4⟩ := h2 p (List.mem_of_find?_eq_some hp)
    have hj : j.val = p.sender := by
      rw [← (by simpa using List.find?_some hp : (p.sender : F) = j), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨-, q, hq, -, pt, hpt, e⟩ := firstOf_some k4
    obtain ⟨x, hx, ha⟩ := List.mem_filterMap.1 hq
    obtain ⟨a1, a2, a0, a3, a4, a5⟩ := accept_some hb ha
    have es' : x.sender = p.sender := by rw [e]; exact a1.symm
    rw [es', Nat.mod_eq_of_lt k3] at a2
    rw [es'] at a3
    rw [hj]
    have ei : p.id = q.id := by rw [e]
    have ep : p.parts = q.parts := by rw [e]
    have eb : p.body = q.body := by rw [e]
    have eg : p.sig = q.sig := by rw [e]
    have part : ∀ z ∈ p.part, (Formed n (within b x.head) ∧ q.parts[r - 1]? = some (H.part (within b z))) ∨
        Clash H run p.sender b p.id := by
      intro z hz
      have hz' : pt = some z := by rw [e] at hz; exact hz
      obtain ⟨q', hq', hqz⟩ := List.exists_of_findSome?_eq_some (hpt ▸ hz')
      obtain ⟨hq', c⟩ := List.mem_filter.1 (List.mem_reverse.1 hq')
      obtain ⟨c1, c2⟩ : q'.sender = p.sender ∧ q'.id = q.id := by simpa using c
      obtain ⟨x', hx', ha'⟩ := List.mem_filterMap.1 hq'
      obtain ⟨b1, b2, -, -, b4, b5⟩ := accept_some hb ha'
      rw [← b1, c1, Nat.mod_eq_of_lt k3] at b2
      by_cases hh : within b x.head = within b x'.head
      · rcases b4 with ⟨f1, f2, -⟩ | ⟨-, -, -, f4⟩
        · rcases a4 with ⟨g1, g2, -⟩ | ⟨g1, -⟩
          · exact .inl ⟨g1, by rw [g2, hh, ← f2]; exact b5 z hqz⟩
          · exact absurd (hh ▸ f1) g1
        · rw [f4] at hqz; cases hqz
      · exact .inr ⟨es, he, x, hx, x', hx', es', b1.symm.trans c1, hh, by rw [← a2, ei], by rw [← b2, c2, ei]⟩
    refine ⟨k1, k2, ?_, by dsimp only; rw [ei, eg]; exact a3, fun y hy => ?_, fun ht => ?_⟩
    · dsimp only
      rcases a4 with ⟨-, -, g3, g4⟩ | ⟨g1, g2, g3, -⟩
      · exact .inl ⟨by rw [ei, ep, eb, ← g3, a2], by rw [ep]; exact g4⟩
      · have hh : (within b x.head).head? = some step := by
          obtain ⟨y, t, ey⟩ := List.exists_cons_of_ne_nil a0.1
          rw [← a0.2, ey]; rfl
        refine .inr ⟨ep.trans g2, by rw [eb, g3], ?_, es, he, x, hx, es', hh, ei.trans a2, g1⟩
        cases hz : p.part with
        | none => exact .inl rfl
        | some z => exact .inr ((part z hz).resolve_left fun f => g1 f.1)
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      dsimp only
      rw [ep]
      exact (part z hz).imp_left (·.2)
    · have ht : p.twice = true := ht
      rw [e] at ht
      obtain ⟨q', hq', c⟩ := List.any_eq_true.1 ht
      obtain ⟨c1, c2⟩ : q'.sender = p.sender ∧ q'.id ≠ q.id := by simpa using c
      obtain ⟨x', -, ha'⟩ := List.mem_filterMap.1 hq'
      obtain ⟨b1, b2, b0, b3, -⟩ := accept_some hb ha'
      rw [← b1, c1] at b2 b3
      rw [Nat.mod_eq_of_lt k3] at b2
      refine ⟨within b x'.head, within b q'.sig, ?_, ?_, b2 ▸ b3⟩
      · obtain ⟨y, t, ey⟩ := List.exists_cons_of_ne_nil b0.1
        rw [← b0.2, ey]; rfl
      · dsimp only
        rw [← b2, ei]; exact c2

theorem fieldAfter_short {b : List ℕ} (hb : ∀ y ∈ b, y < 256) {k : ℕ} {x z : Range} (h : fieldAfter b k x = some z)
    (hx : Short (within b x)) : Short (within b z) := by
  induction k generalizing x with
  | zero => obtain rfl := Option.some.inj h; exact hx
  | succ k ih =>
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    exact ih h (frame_of_field hb hy).2.1

theorem mem_passed {replies : List (List ℕ)} {r : ℕ} {e : Item} : e ∈ passed replies r ↔ ∃ i b, replies[i]? = some b ∧
    (pieces b r).map (fun x => (i + 1, within b x.1, within b x.2.1, within b x.2.2)) = some e := by
  simp only [passed, List.mem_filterMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  exact ⟨fun ⟨b, i, h⟩ => ⟨i, b, h⟩, fun ⟨i, b, h⟩ => ⟨b, i, h⟩⟩

theorem passed_senders (replies : List (List ℕ)) (r : ℕ) : ((passed replies r).map (·.1)).Nodup := by
  have : (replies.zipIdx).Pairwise fun a b => a.2 < b.2 := by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]; exact List.pairwise_lt_range'
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.filterMap _ (fun a a' h p hp q hq => ?_) this
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hq
  dsimp only; omega

theorem frame_lt {x : List ℕ} (h : ∀ y ∈ x, y < 256) : ∀ y ∈ frame x, y < 256 := by
  intro y hy
  simp only [frame, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with (rfl | rfl | rfl | rfl) | hy
  exacts [Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), h y hy]

theorem findSome_const {l : List Posted} {p : Posted} (h : ∀ x ∈ l, x = p) (hp : p ∈ l) :
    l.findSome? (·.part) = p.part := by
  cases hq : p.part with
  | none => exact List.findSome?_eq_none_iff.2 fun x hx => by rw [h x hx, hq]
  | some z =>
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hp)
    rw [List.findSome?_cons, h x (by simp), hq]

/-- A delivery is well framed, and its entries are the items that were passed. -/
theorem delivered_framed {n r : ℕ} {replies : List (List ℕ)} (hn : n < 256) (hl : replies.length ≤ n)
    (hr : ∀ b ∈ replies, ∀ x ∈ b, x < 256) {d : List ℕ} (hd : delivered replies r = d) : (∀ y ∈ d, y < 256) ∧
      ∃ es ∈ entriesFrom d 0, (es.map fun e => (e.sender, within d e.head, within d e.sig, within d e.part)) =
        passed replies r := by
  have hp : ∀ e ∈ passed replies r, (e.1 < 256 ∧ Short e.2.1 ∧ Short e.2.2.1 ∧ Short e.2.2.2) ∧
      ∀ y ∈ itemBytes e, y < 256 := by
    intro e he
    obtain ⟨i, b, hi, he⟩ := mem_passed.1 he
    obtain ⟨⟨x, y, z⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 he
    have hb := hr b (List.mem_of_getElem? hi)
    have := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨h1, h2, -, -, -, h3⟩ := pieces_some hx
    have h0 : Short (within b (y.2, y.2)) := by simp [within_eq, Short]
    refine ⟨⟨by dsimp only; omega, (frame_of_field hb h1).2.1, (frame_of_field hb h2).2.1, ?_⟩, fun v hv => ?_⟩
    · rcases h3 with h3 | rfl
      exacts [fieldAfter_short hb h3 h0, h0]
    · simp only [itemBytes, List.mem_cons, List.mem_append] at hv
      rcases hv with rfl | (hv | hv) | hv
      exacts [Nat.mod_lt _ (by norm_num), frame_lt (within_lt hb _) v hv, frame_lt (within_lt hb _) v hv,
        frame_lt (within_lt hb _) v hv]
  have hb : ∀ y ∈ d, y < 256 := by
    intro y hy
    obtain ⟨e, he, hy⟩ := List.mem_flatMap.1 (hd ▸ hy)
    exact (hp e he).2 y hy
  exact ⟨hb, Option.map_eq_some_iff.1 ((entries_mean d (passed replies r) hb).2 ⟨hd.symm, fun e h => (hp e h).1⟩)⟩

theorem round_trip : RoundTrip := by
  intro H n keys run step r replies hn hl r1 r2 hr
  generalize hd : delivered replies r = d
  obtain ⟨hb, es, he, hes⟩ := delivered_framed hn hl hr hd
  replace he : entriesFrom d 0 = some es := he
  refine ⟨_, by rw [posts, he]; rfl, fun i body sig parts hi hc s1 s2 s3 hs => ?_⟩
  have hi' := (List.getElem?_eq_some_iff.1 hi).1
  have hm : (i + 1, headOf H step body parts, sig, parts.getD (r - 1) []) ∈ passed replies r := by
    obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.1 (pieces_reply s1 s2 s3 r1 _ rfl)
    exact mem_passed.2 ⟨i, _, hi, by rw [hx, Option.map_some, ex]⟩
  obtain ⟨e, hee, ee⟩ := List.mem_map.1 (hes ▸ hm)
  simp only [Prod.mk.injEq] at ee
  obtain ⟨e0, e1, e2, e3⟩ := ee
  obtain ⟨p, ha, a1, a2, a3, a4, a5, a6⟩ := accept_written hn r1 r2 hc e1 e2 e3 (e0 ▸ hs)
  have hnd : (es.map (·.sender)).Nodup := by simpa [← hes, Function.comp_def] using passed_senders replies r
  have hone : ∀ q ∈ es.filterMap (accept H n keys run step r d), q.sender = i + 1 → q = p := by
    intro q hq hs
    obtain ⟨x, hx, hq⟩ := List.mem_filterMap.1 hq
    obtain rfl := List.inj_on_of_nodup_map hnd hx hee (by rw [← (accept_some hb hq).1, hs, e0])
    exact Option.some.inj (hq.symm.trans ha)
  have hf : firstOf (es.filterMap (accept H n keys run step r d)) (i + 1) = some { p with twice := false } := by
    have hp' : p ∈ es.filterMap (accept H n keys run step r d) := List.mem_filterMap.2 ⟨e, hee, ha⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x : Posted => decide (x.sender = i + 1))).2
      ⟨p, hp', by simp [a1, e0]⟩)
    obtain rfl := hone q (List.mem_of_find?_eq_some hq) (by simpa using List.find?_some hq)
    have hpt : ((es.filterMap (accept H n keys run step r d)).filter fun x => x.sender = i + 1 ∧ x.id = q.id).reverse.findSome?
        (·.part) = q.part := findSome_const (fun x hx => hone x (List.mem_filter.1 (List.mem_reverse.1 hx)).1
          (by simpa using (of_decide_eq_true (List.mem_filter.1 (List.mem_reverse.1 hx)).2).1))
        (List.mem_reverse.2 (List.mem_filter.2 ⟨hp', by simp [a1, e0]⟩))
    rw [firstOf, hq, Option.map_some]
    dsimp only
    rw [hpt, List.any_eq_false.2 fun x hx => by simpa using fun h => by rw [hone x hx h]]
  have hin := inbox_of_mem (rising_senders _ n) (fun q hq => (posts_mem hb he hq).2.2.1)
    (List.mem_filterMap.2 ⟨i + 1, by rw [List.mem_range'_1]; omega, hf⟩)
  dsimp only at hin
  rw [a1, e0] at hin
  rw [inbox, hin, Option.map_some, a2, a3, a4, a5, a6, e0]

section Marks
open Aeneas Aeneas.Std varve Refine.Seed.Log
theorem accept_sender {H n keys run step r b e q} (h : accept H n keys run step r b e = some q) : q.sender = e.sender := by
  unfold accept at h
  dsimp only at h
  split at h
  · split at h <;> cases h <;> rfl
  · cases h

theorem last_some {α β γ : Type} (f : α → Option β) (P : β → Bool) (g : β → Option γ) (es : List α) (x : γ)
    (h : ((es.filterMap f).filter P).reverse.findSome? g = some x) :
    ∃ pre e post, es = pre ++ e :: post ∧ (∃ q ∈ f e, P q ∧ g q = some x) ∧ ∀ d ∈ post, ∀ q ∈ f d, P q → g q = none := by
  induction es with
  | nil => simp at h
  | cons e t ih =>
    have : (e :: t).filterMap f = (f e).toList ++ t.filterMap f := by cases hf : f e <;> simp [hf]
    rw [this, List.filter_append, List.reverse_append, List.findSome?_append] at h
    cases ht : ((t.filterMap f).filter P).reverse.findSome? g with
    | some y =>
      rw [ht, Option.some_or] at h
      obtain ⟨pre, d, post, rfl, k⟩ := ih (ht.trans h)
      exact ⟨e :: pre, d, post, rfl, k⟩
    | none =>
      rw [ht, Option.none_or] at h
      obtain ⟨q, hq, hg⟩ := List.exists_of_findSome?_eq_some h
      simp only [List.mem_reverse, List.mem_filter, Option.mem_toList] at hq
      exact ⟨[], e, t, rfl, ⟨q, hq.1, hq.2, hg⟩, fun d hd q hq hp => List.findSome?_eq_none_iff.1 ht q
        (List.mem_reverse.2 (List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨d, hd, hq⟩, hp⟩))⟩

theorem marks : Marks := by
  intro H n keys run step r b es he ps hp
  simp only [posts, he, Option.map_some, Option.some.injEq] at hp
  subst hp
  refine ⟨fun p hp => ?_, fun p hp' => ?_, fun pre e post q hes h1 h2 hq hpre => ?_, fun p hp => ?_⟩
  · obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hp
    unfold firstOf at hj
    obtain ⟨p0, h0, rfl⟩ := Option.map_eq_some_iff.1 hj
    have hs : p0.sender = j := by simpa using List.find?_some h0
    simp only [List.any_eq_true, decide_eq_true_eq, List.mem_filterMap, Option.mem_def]
    constructor
    · rintro ⟨q, ⟨e, hm, ha⟩, hq1, hq2⟩
      exact ⟨e, hm, by rw [← accept_sender ha, hq1, hs], q, ha, hq2⟩
    · rintro ⟨e, hm, hse, q, ha, hq2⟩
      exact ⟨q, ⟨e, hm, ha⟩, by rw [accept_sender ha, hse, hs], hq2⟩
  · obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hp'
    obtain ⟨rfl, q, hq, hf, pt, hpt, e⟩ := firstOf_some hj
    have e1 : p.part = ((es.filterMap (accept H n keys run step r b)).filter fun x =>
      x.sender = p.sender ∧ x.id = q.id).reverse.findSome? (·.part) := (congrArg Posted.part e).trans hpt
    have e2 : p.id = q.id := by rw [e]
    have k : ∀ x ∈ p.part, ∃ e ∈ es, e.sender = p.sender ∧
        ∃ q ∈ accept H n keys run step r b e, q.id = p.id ∧ q.part = some x := by
      intro x hx
      rw [e1] at hx
      obtain ⟨q', hq', e'⟩ := List.exists_of_findSome?_eq_some hx
      simp only [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hq'
      obtain ⟨d', hd', ha'⟩ := List.mem_filterMap.1 hq'.1
      exact ⟨d', hd', by rw [← accept_sender ha']; exact hq'.2.1, q', ha', by rw [e2]; exact hq'.2.2, e'⟩
    refine ⟨⟨fun h => ?_, fun ⟨d, hd, hs, q', ha, hi, hp⟩ => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨d, hd, hs, q', ha, hi, hp⟩ := k x hx
      exact ⟨d, hd, hs, q', ha, hi, by simp [hp]⟩
    · rw [e1, List.findSome?_isSome_iff]
      refine ⟨q', ?_, hp⟩
      simp only [List.mem_reverse, List.mem_filter, decide_eq_true_eq]
      exact ⟨List.mem_filterMap.2 ⟨d, hd, ha⟩, by rw [accept_sender ha, hs], by rw [hi, e2]⟩
    · obtain ⟨pre, d, post, hes, ⟨q', ha, hP, hq'⟩, hpost⟩ := last_some _ _ _ es x (e1.symm.trans hx)
      obtain ⟨c1, c2⟩ := of_decide_eq_true hP
      exact ⟨pre, d, post, hes, (accept_sender ha).symm.trans c1, ⟨q', ha, c2.trans e2.symm, hq'⟩,
        fun c hc hs y hy hi => hpost c hc y hy (decide_eq_true ⟨(accept_sender hy).trans hs, hi.trans e2⟩)⟩
  · have hf : (es.filterMap (accept H n keys run step r b)).find? (·.sender = e.sender) = some q := by
      subst hes
      rw [List.filterMap_append, List.find?_append, List.filterMap_cons, hq]
      have : (pre.filterMap (accept H n keys run step r b)).find? (·.sender = e.sender) = none := by
        rw [List.find?_eq_none]
        intro x hx
        obtain ⟨d, hd, ha⟩ := List.mem_filterMap.1 hx
        intro hc
        have h3 : d.sender = e.sender := by rw [← accept_sender ha]; simpa using hc
        rw [hpre d hd h3] at ha; cases ha
      rw [this]
      simp [accept_sender hq]
    refine ⟨(es.filterMap (accept H n keys run step r b)).any fun x => x.sender = e.sender ∧ x.id ≠ q.id,
      ((es.filterMap (accept H n keys run step r b)).filter fun x => x.sender = e.sender ∧ x.id = q.id).reverse.findSome?
        (·.part), List.mem_filterMap.2 ⟨e.sender, by rw [List.mem_range'_1]; omega, ?_⟩⟩
    rw [firstOf, hf]; rfl
  · obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hp
    obtain ⟨-, q, hq, -, pt, -, rfl⟩ := firstOf_some hj
    obtain ⟨e, he, ha⟩ := List.mem_filterMap.1 hq
    exact ⟨e, he, q, ha, rfl⟩
end Marks

/-! ## All readers see the same posts -/

/-- A post as its sender and its value, without the part. -/
def strip (b : List ℕ) (p : Posted) : ℕ × Message := (p.sender, ⟨p.id, p.parts, within b p.body, within b p.sig, none, p.twice⟩)
/-- The post of a sender, a head and a signature, without the part. -/
def seen (H : Calls) (n : ℕ) (keys : setup.Keyring) (run : Dig) (step : ℕ) (x : ℕ × List ℕ × List ℕ) :
    Option (ℕ × Message) :=
  let count := x.2.1.getD 1 0
  let id := H.post run (x.1 % 256) x.2.1
  if x.2.1 ≠ [] ∧ x.2.1.getD 0 0 = step ∧ signedBy H keys x.1 context (bytesOf id) x.2.2 then
    if 2 ≤ x.2.1.length ∧ (count = 0 ∨ count = n) ∧ 2 + 48 * count ≤ x.2.1.length then
      some (x.1, ⟨id, digestsIn x.2.1 count, x.2.1.drop (2 + 48 * count), x.2.2, none, false⟩)
    else some (x.1, ⟨id, [0], [], x.2.2, none, false⟩)
  else none
def firstSeen (l : List (ℕ × Message)) (j : ℕ) : Option (ℕ × Message) :=
  (l.find? (·.1 = j)).map fun p => (p.1, { p.2 with twice := l.any fun q => q.1 = j ∧ q.2.id ≠ p.2.id })

theorem accept_strip (H : Calls) n keys run step r (b : List ℕ) (e : Entry) :
    (accept H n keys run step r b e).map (strip b) = seen H n keys run step (e.sender, within b e.head, within b e.sig) := by
  simp only [accept, seen]
  split
  · split
    · simp only [Option.map_some, strip]
      rw [Nat.add_assoc, within_drop]
    · simp [strip, within_eq]
  · rfl

theorem first_strip (b : List ℕ) (l : List Posted) (j : ℕ) :
    (firstOf l j).map (strip b) = firstSeen (l.map (strip b)) j := by
  simp only [firstOf, firstSeen, List.find?_map, List.any_map, Option.map_map]
  rfl

theorem passed_heads (replies : List (List ℕ)) (r r' : ℕ) :
    (passed replies r).map (fun x => (x.1, x.2.1, x.2.2.1)) = (passed replies r').map fun x => (x.1, x.2.1, x.2.2.1) := by
  simp only [passed, List.map_filterMap, pieces, Option.map_bind, Option.map_map, Function.comp_def]

theorem inbox_strip {H : Calls} {n keys run step r} {b : List ℕ} {es : List Entry} (j : F) :
    (inbox b ((List.range' 1 n).filterMap (firstOf (es.filterMap (accept H n keys run step r b)))) j).map
      ({ · with part := none }) =
    ((((List.range' 1 n).filterMap (firstSeen (((es.map fun e => (e.sender, within b e.head, within b e.sig, within b e.part)).map
      fun x => (x.1, x.2.1, x.2.2.1)).filterMap (seen H n keys run step)))).find? fun p => (p.1 : F) = j)).map (·.2) := by
  have e1 : ((es.map fun e => (e.sender, within b e.head, within b e.sig, within b e.part)).map
      fun x => (x.1, x.2.1, x.2.2.1)).filterMap (seen H n keys run step) =
      (es.filterMap (accept H n keys run step r b)).map (strip b) := by
    simp only [List.map_map, List.filterMap_map, List.map_filterMap, accept_strip, Function.comp_def]
  have e2 : ∀ l : List Posted, (List.range' 1 n).filterMap (firstSeen (l.map (strip b))) =
      ((List.range' 1 n).filterMap (firstOf l)).map (strip b) := fun l => by
    simp only [List.map_filterMap, first_strip]
  rw [e1, e2, List.find?_map, inbox, Option.map_map, Option.map_map]
  rfl

theorem same_for_all : SameForAll := by
  intro H n keys run step r r' replies hn hl hr
  obtain ⟨-, es, he, hes⟩ := delivered_framed (r := r) hn hl hr rfl
  obtain ⟨-, es', he', hes'⟩ := delivered_framed (r := r') hn hl hr rfl
  refine ⟨_, by rw [posts, Option.mem_def.1 he]; rfl, _, by rw [posts, Option.mem_def.1 he']; rfl, fun j => ?_⟩
  rw [inbox_strip, inbox_strip, hes, hes', passed_heads replies r r']

theorem claim : Claim :=
  ⟨wire, fun {_} => ⟨keyrings, writing, coordinator, reading⟩, entries_mean, posts_mean, marks, whole_means, round_trip,
    same_for_all⟩

end Refine.Seed.Log.Proof
