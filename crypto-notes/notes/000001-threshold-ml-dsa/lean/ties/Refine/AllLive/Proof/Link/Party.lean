import Refine.AllLive.Proof.Link.Base
/-! # link.rs: the dealer and a party -/
noncomputable section
namespace AllLive.Tie.Link
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer rows H deal encapsulate)

theorem not_refused {α : Type} {y : α} {w} : ¬ Refuses (.Ok y : Res α) w := fun ⟨_, e, _⟩ => nomatch e
theorem given {α : Type} {y : α} {P} (h : Gives (.Ok y : Res α) P) : P y := by obtain ⟨_, e, p⟩ := h; cases e; exact p
theorem refused_short {α : Type} {x : Result (Res α)} {w} {Q : α → Prop} (h : x ⦃ res => Refuses res w ⦄) :
    x ⦃ res => ∀ y, res = .Ok y → Q y ⦄ := spec_mono h fun _ h _ e => (not_refused (e ▸ h)).elim
theorem responses_short {K : ℕ} (z : Fin K → Option (Vec 5 Fq)) : (responsesBytes z).length ≤ 3680 * K := by
  rw [responsesBytes, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 3680 fun n hn => ?_).trans (by simp [mul_comm])
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hn
  cases z k <;> simp [bitPack_length]
theorem wipe_spec (v : alloc.vec.Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  have all (l : List U8) : ∃ m, zeroize.each (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize l = ok m := by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons b l ih => obtain ⟨m, e⟩ := ih; exact ⟨_, by rw [zeroize.each, e, show (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize b = ok 0#u8 from rfl, bind_tc_ok, bind_tc_ok]⟩
  obtain ⟨m, e⟩ := all v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e]
theorem empty_bytes : bytes (Std.Array.empty U8).to_slice.val = [] := by simp [Std.Array.empty]
variable [X : all_live.Ext] {φ : Fns} {O : Oracles} (hX : Computes φ O) {r : Row} (hr : r ∈ rows)
  {x : link.Signer} {a : Signer r} (hx : IsSigner φ O x.inner a)
include hX hr hx

theorem commit_heads (req : Slice U8) (fresh) : x.commit req fresh ⦃ out =>
    if req.length ≠ 32 then out = .Err .Malformed else After (x.inner.commit fresh) out fun y =>
      Gives out fun z => z.1 = y.1 ∧ bytes z.2.val = replyHead a.g.gid (a.i.val + 1) 0 (bytes req.val) ++ bytes y.2.val ⦄ := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (commit_claim hX r hr _ a hx fresh)
  have t := tame hr
  unfold link.Signer.commit link.Signer.group party.Signer.group link.COMMIT
  rw [HEAD_val, e]
  dsimp only
  split
  · exact (spec_ok _).2 (if_pos (show req.length ≠ 32 by scalar_tac) ▸ rfl)
  simp only [if_neg (show ¬ req.length ≠ 32 by scalar_tac)]
  rcases res with ⟨c, v⟩ | w <;> simp only [try_ok, try_err, passed_on, bind_tc_ok, lift]
  swap
  · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  have l : v.deref.val.length ≤ 2 ^ 30 := by
    split at h
    · exact (not_refused h).elim
    · rw [deref_val, ← bytes_length, (given h).2, commitBytes, List.length_append, wrapsBytes_length, List.length_ofFn]
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 192 t.bits.2) t.K.2
      omega
  refine spec_bind (reply_spec _ _ _ _) fun u hu => spec_bind (headed hu _ l) fun z hz =>
    spec_bind (wipe_spec v) fun _ _ => (spec_ok _).2 ⟨_, rfl, _, rfl, rfl, ?_⟩
  rw [hz, hx.gid, hx.i, deref_val]; rfl
theorem reveal_heads {c} (hc : Made a fun r' a' => ∃ m, (links φ O r').committed c a' m) (req ctx msg : Slice U8) :
    x.reveal c req ctx msg ⦃ out =>
    if req.length < 32 then out = .Err .Malformed else After (x.inner.reveal c (body req) ctx msg) out fun y =>
      if ¬ short (dig y.1.session) 1 <+: bytes req.val then out = .Err .Refused else
      Gives out fun z => z.1 = y.1 ∧ bytes z.2.val = replyHead (dig y.1.session) (a.i.val + 1) 1 [] ++ bytes y.2.val ⦄ := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (show x.inner.reveal c (body req) ctx msg ⦃ res => ∀ y, res = .Ok y → y.2.val.length ≤ 2 ^ 30 ⦄ by
    rcases hc with ⟨a', m, hc⟩ | ⟨r', hr', a', ⟨m, hc⟩, f⟩
    · refine spec_mono (reveal_claim hX r hr _ a c a' m hx hc _ ctx msg) ?_
      rintro _ h y rfl
      dsimp only at h
      split_ifs at h <;> try exact (not_refused h).elim
      obtain ⟨_, -, h⟩ := h
      rw [← bytes_length, (given h).2.2, List.length_ofFn]; omega
    · exact refused_short ((foreign_claim r hr r' hr' _ a hx).1 c a' m hc f _ ctx msg))
  unfold link.Signer.reveal link.REVEAL
  rw [HEAD_val]
  dsimp only
  split
  · exact (spec_ok _).2 (if_pos (show req.length < 32 by scalar_tac) ▸ rfl)
  simp only [if_neg (show ¬ req.length < 32 by scalar_tac)]
  refine spec_bind (body_spec req (by scalar_tac)) fun s hs => ?_
  rw [hs, e]
  rcases res with ⟨v, sd⟩ | w <;> simp only [try_ok, try_err, passed_on, bind_tc_ok, lift]
  swap
  · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  refine asked v.session 1#u8 (by decide) fun t _ et => spec_bind (begins_spec req t) fun b hb => ?_
  rw [et, show (1#u8 : U8).val = 1 from rfl] at hb
  split
  · refine spec_bind (Pₘ := fun o => Gives o fun z => bytes z.val = replyHead (dig v.session) (a.i.val + 1) 1 [] ++ bytes sd.val)
      (spec_bind (reply_spec _ _ _ _) fun u hu => spec_bind (headed hu _ (deref_val sd ▸ h _ rfl)) fun z hz =>
        (spec_ok _).2 ⟨_, rfl, hz.trans (by rw [hx.i, deref_val, empty_bytes]; rfl)⟩) ?_
    rintro _ ⟨z, rfl, hz⟩
    refine spec_bind (wipe_spec sd) fun _ _ => ?_
    simp only [try_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (if_neg (not_not.2 (hb.1 ‹_›))).mpr ⟨_, rfl, rfl, hz⟩⟩
  · simp only [bind_tc_ok]
    refine spec_bind (wipe_spec sd) fun _ _ => ?_
    simp only [try_err, passed_on, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (if_pos (mt hb.2 ‹_›)).mpr rfl⟩
theorem flag_heads {v} (hc : Made a fun r' a' => ∃ z, (links φ O r').revealed v a' z) (req : Slice U8) : x.flag v req ⦃ out =>
    if ¬ short (dig v.session) 2 <+: bytes req.val then out = .Err .Refused else After (x.inner.flag v (body req)) out fun y =>
      Gives out fun z => z.1 = ⟨y.1, v.session⟩ ∧ bytes z.2.val = replyHead (dig v.session) (a.i.val + 1) 2 [] ++ bytes y.2.val ⦄ := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (show x.inner.flag v (body req) ⦃ res => ∀ y, res = .Ok y → y.2.val.length ≤ 2 ^ 30 ⦄ by
    rcases hc with ⟨a', ⟨m, s⟩, hc⟩ | ⟨r', hr', a', ⟨⟨m, s⟩, hc⟩, f⟩
    · refine spec_mono (flag_claim hX r hr _ a v a' m s hx hc _) ?_
      rintro _ h y rfl
      split_ifs at h <;> try exact (not_refused h).elim
      split at h
      · exact (not_refused h).elim
      split at h
      · exact (not_refused h).elim
      have := (tame hr).K
      rw [← bytes_length, (given h).2, bitsBytes_length]; omega
    · exact refused_short ((foreign_claim r hr r' hr' _ a hx).2.1 v a' m s hc f _))
  unfold link.Signer.flag link.FLAG
  simp only [lift, bind_tc_ok, HEAD_val]
  refine asked v.session 2#u8 (by decide) fun t _ et => spec_bind (begins_spec req t) fun b hb => ?_
  rw [et, show (2#u8 : U8).val = 2 from rfl] at hb
  split
  swap
  · exact (spec_ok _).2 ((if_pos (mt hb.2 ‹_›)).mpr rfl)
  have c := hb.1 ‹_›
  simp only [if_neg (not_not.2 c)]
  refine spec_bind (body_spec req (short_le (by decide) c)) fun s hs => ?_
  rw [hs, e]
  rcases res with ⟨f, bits⟩ | w <;> simp only [try_ok, try_err, passed_on, bind_tc_ok]
  swap
  · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  refine spec_bind (reply_spec _ _ _ _) fun u hu => spec_bind (headed hu _ (deref_val bits ▸ h _ rfl)) fun z hz =>
    spec_bind (wipe_spec bits) fun _ _ => (spec_ok _).2 ⟨_, rfl, _, rfl, rfl, ?_⟩
  rw [hz, hx.i, deref_val, empty_bytes]; rfl
theorem respond_heads {f : link.Flagged} (hc : Made a fun r' a' => ∃ z, (links φ O r').flagged f.inner a' z) (req : Slice U8) :
    x.respond f req ⦃ out =>
    if ¬ short (dig f.session) 3 <+: bytes req.val then out = .Err .Refused else After (x.inner.respond f.inner (body req)) out fun y =>
      Gives out fun z => bytes z.val = replyHead (dig f.session) (a.i.val + 1) 3 (bytes (body req).val) ++ bytes y.val ⦄ := by
  obtain ⟨res, e, h⟩ := spec_imp_exists (show x.inner.respond f.inner (body req) ⦃ res => ∀ y, res = .Ok y → y.val.length ≤ 2 ^ 30 ⦄ by
    rcases hc with ⟨a', m, hc⟩ | ⟨r', hr', a', ⟨m, hc⟩, g⟩
    · refine spec_mono (respond_claim hX r hr _ a _ a' m hx hc _) ?_
      rintro _ h y rfl
      split_ifs at h
      · exact (not_refused h).elim
      by_cases c : ∃ S : Finset (Fin r.K), IsWant (bytes (body req).val) S
      swap
      · exact (not_refused (h.1 (not_exists.1 c))).elim
      obtain ⟨S, c⟩ := c
      have h := h.2 S c
      split_ifs at h
      · obtain ⟨z, -, h⟩ := h
        have := (tame hr).K; have := responses_short z
        rw [← bytes_length, given h]; omega
      · exact (not_refused h).elim
    · exact refused_short ((foreign_claim r hr r' hr' _ a hx).2.2 _ a' m hc g _))
  unfold link.Signer.respond link.RESPOND
  simp only [lift, bind_tc_ok, HEAD_val]
  refine asked f.session 3#u8 (by decide) fun t _ et => spec_bind (begins_spec req t) fun b hb => ?_
  rw [et, show (3#u8 : U8).val = 3 from rfl] at hb
  split
  swap
  · exact (spec_ok _).2 ((if_pos (mt hb.2 ‹_›)).mpr rfl)
  have c := hb.1 ‹_›
  simp only [if_neg (not_not.2 c)]
  refine spec_bind (body_spec req (short_le (by decide) c)) fun s hs => ?_
  rw [hs, e]
  rcases res with v | w <;> simp only [try_ok, try_err, passed_on, bind_tc_ok]
  swap
  · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  refine spec_bind (reply_spec _ _ _ _) fun u hu => spec_bind (headed hu _ (deref_val v ▸ h _ rfl)) fun z hz =>
    spec_bind (wipe_spec v) fun _ _ => (spec_ok _).2 ⟨_, rfl, _, rfl, hz.trans ?_⟩
  rw [hx.i, deref_val]; rfl
end AllLive.Tie.Link
