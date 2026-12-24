import Refine.Gyre.Proof.Values
/-! # hash.rs: each function is cSHAKE256 under its label -/
noncomputable section
namespace Refine.Gyre.Hash
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Mldsa
open _root_.Gyre gyre_hash
open Party (Label)

/-- The hash under the label `l` has taken `M`. -/
def Fed (x : mldsa.keccak.Xof) (l : Label) (M : Bytes) : Prop := Took x 136 24 0x04 (cshakeHead [] (Party.text (label l)) ++ M)
theorem label_short (l : Label) : Party.text (label l) ≠ [] ∧ (Party.text (label l)).length < 2 ^ 61 := by cases l <;> decide
theorem fed_start (l : Label) (s : Slice U8) (h : bytes s.val = Party.text (label l)) : mldsa.keccak.Xof.labelled s ⦃ x => Fed x l [] ⦄ := by
  have := label_short l
  rw [← h, bytes_length] at this
  exact spec_mono (labelled_spec s (fun e => this.1 (by rw [e]; rfl)) this.2) fun x hx => by rwa [Fed, List.append_nil, ← h]
theorem feed {x l M} (s : Slice U8) (h : Fed x l M) : mldsa.keccak.Xof.with x s ⦃ y => Fed y l (M ++ bytes s.val) ⦄ :=
  spec_mono (with_spec x s h) fun y hy => by rwa [Fed, ← List.append_assoc]
theorem fed_eq (l : Label) (M : Bytes) : Fips204.Keccak.spongeP 136 24 0x04 (cshakeHead [] (Party.text (label l)) ++ M) = xof l M :=
  labelled_eq _ _ (label_short l).1
def long (f : ℕ → Fin 256) : Bytes := List.ofFn fun i : Fin 64 => f i
theorem take_long (f : ℕ → Fin 256) : (long f).take 32 = Mldsa.read f 0 32 :=
  List.ext_getElem (by simp [long, Mldsa.read]) fun i _ _ => by
    simp only [long, Mldsa.read, List.getElem_take, List.getElem_ofFn, Nat.zero_add]
theorem out64 {x l M N} (h : Fed x l M) (e : M = N) : mldsa.keccak.Xof.digest64 x ⦃ y => bytes y.val = long (xof l N) ⦄ :=
  spec_mono (digest64_spec x h) fun y hy => by rw [hy, fed_eq, e]; simp only [long, Mldsa.read, Nat.zero_add]
theorem out32 {x l M N} (h : Fed x l M) (e : M = N) : mldsa.keccak.Xof.digest32 x ⦃ y => bytes y.val = (long (xof l N)).take 32 ⦄ :=
  spec_mono (digest32_spec x h) fun y hy => by rw [hy, fed_eq, e, take_long]
theorem drawn {x l M N} (h : Fed x l M) (e : M = N) (n : Usize) (hn : Enough (xof l N) n.val) :
    (do let s ← mldsa.keccak.Xof.finish x; hash.values s n) ⦃ r => Holds r.val ((List.range n.val).map (kept (xof l N))) ⦄ :=
  spec_bind (finish_spec x h) fun s hs => values_all s _ n (by rwa [fed_eq, e] at hs) hn
theorem word32 (x : U32) : bytes (core.num.U32.to_le_bytes x).val = Party.word x.val := u32_to_le x
theorem word64 (x : U64) : bytes (core.num.U64.to_le_bytes x).val = Party.word x.val ++ Party.word (x.val / 2 ^ 32) := by
  rw [u64_to_le]
  simp only [le, Party.word, Party.byte, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.append_assoc, List.cons_append, Nat.div_div_eq_div_mul]
  rfl
theorem paired_spec (l : Label) (s : Slice U8) (h : bytes s.val = Party.text (label l)) (k : Array U8 32#usize) (d : Array U8 64#usize)
    (i j : U32) : hash.paired s k d i j ⦃ x => Fed x l (bytes k.val ++ bytes d.val ++ Party.word i.val ++ Party.word j.val) ⦄ := by
  unfold hash.paired
  simp only [lift, bind_tc_ok]
  refine spec_bind (fed_start l s h) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h =>
    spec_bind (feed _ h) fun _ h => spec_mono (feed _ h) fun _ h => ?_
  simpa only [to_slice_val, List.nil_append, word32] using h
theorem table_at (l : Label) {b : Bytes} (h : b.length < 2 ^ 64) : table.at l b = out l (xof l b) := dif_pos h
theorem word_length (n : ℕ) : (Party.word n).length = 4 := by simp [Party.word]
theorem byte_eq (k : U8) : byte k = Party.byte k.val := Fin.ext (by simp [Party.byte])

theorem within : Within := by
  intro κ k sid y b i l c h
  have w := word_length
  refine ⟨?_, ?_, fun s => ?_, fun hc => ⟨?_, fun n => ?_, ?_⟩⟩ <;> simp only [real, Party.oracles]
  · rw [table_at _ (by simp; omega)]
  · rw [table_at _ (by simp; omega)]
  · cases s <;> simp only [Bool.false_eq_true, if_false, if_true] <;> rw [table_at _ (by simp [w]; omega)] <;> exact (take_long _).symm
  all_goals rw [table_at _ (by simp [w]; omega), Circuit.nth, dif_pos hc]; rfl
theorem link_coins_is (κ) (a b : Array U8 64#usize) :
    hash.link_coins a b ⦃ r => bytes r.val = (real κ).linkCoins (bytes a.val) (bytes b.val) ⦄ := by
  unfold hash.link_coins; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (fed_start .linkCoins _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
    out32 h (by simp only [to_slice_val, List.nil_append, word32, word64, List.append_assoc])
theorem batch_seed_is (κ) (a b c : Array U8 64#usize) :
    hash.batch_seed a b c ⦃ r => bytes r.val = (real κ).batchSeed (bytes a.val) (bytes b.val) (bytes c.val) ⦄ := by
  unfold hash.batch_seed; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (fed_start .batchSeed _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
    out64 h (by simp only [to_slice_val, List.nil_append, word32, word64, List.append_assoc])
theorem nonce_is (κ) (a b c : Array U8 64#usize) :
    hash.nonce a b c ⦃ r => bytes r.val = (real κ).nonce (bytes a.val) (bytes b.val) (bytes c.val) ⦄ := by
  unfold hash.nonce; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (fed_start .nonce _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
    out64 h (by simp only [to_slice_val, List.nil_append, word32, word64, List.append_assoc])
theorem spare_seed_is (κ) (a b c : Array U8 64#usize) :
    hash.spare_seed a b c ⦃ r => bytes r.val = (real κ).spareSeed (bytes a.val) (bytes b.val) (bytes c.val) ⦄ := by
  unfold hash.spare_seed; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (fed_start .spareSeed _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
    out64 h (by simp only [to_slice_val, List.nil_append, word32, word64, List.append_assoc])
theorem hedge_seed_is (κ) (a b c : Array U8 64#usize) :
    hash.hedge_seed a b c ⦃ r => bytes r.val = (real κ).hedgeSeed (bytes a.val) (bytes b.val) (bytes c.val) ⦄ := by
  unfold hash.hedge_seed; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (fed_start .hedgeSeed _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
    out64 h (by simp only [to_slice_val, List.nil_append, word32, word64, List.append_assoc])
theorem hedge_is (κ) (a : Array U8 64#usize) (n : U64) :
    hash.hedge a n ⦃ r => bytes r.val = (real κ).hedge (bytes a.val) n.val ⦄ := by
  unfold hash.hedge; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (fed_start .hedge _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
    out64 h (by simp only [to_slice_val, List.nil_append, word32, word64, List.append_assoc])
theorem sign_coins_is (κ) (a : Array U8 32#usize) (b c d : Array U8 64#usize) :
    hash.sign_coins a b c d ⦃ r => bytes r.val = (real κ).signCoins (bytes a.val) (bytes b.val) (bytes c.val) (bytes d.val) ⦄ := by
  unfold hash.sign_coins; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (fed_start .signCoins _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
    out32 h (by simp only [to_slice_val, List.nil_append, word32, word64, List.append_assoc])
theorem session_seed_is (κ) (a b : Array U8 64#usize) (i : U32) :
    hash.session_seed a b i ⦃ r => bytes r.val = (real κ).sessionSeed (bytes a.val) (bytes b.val) i.val ⦄ := by
  unfold hash.session_seed; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (fed_start .sessionSeed _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
    out32 h (by simp only [to_slice_val, List.nil_append, word32, word64, List.append_assoc])
theorem dealt_key_is (κ) (k : Array U8 32#usize) (d : Array U8 64#usize) (i j : U32) :
    hash.dealt_key k d i j ⦃ r => bytes r.val = (real κ).dealtKey (bytes k.val) (bytes d.val) i.val j.val ⦄ := by
  unfold hash.dealt_key; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (paired_spec .dealtKey _ rfl ..) fun _ h => 
    out32 h rfl
theorem key_name_is (κ) (k : Array U8 32#usize) (d : Array U8 64#usize) (i j : U32) :
    hash.key_name k d i j ⦃ r => bytes r.val = (real κ).keyName (bytes k.val) (bytes d.val) i.val j.val ⦄ := by
  unfold hash.key_name; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (paired_spec .keyName _ rfl ..) fun _ h => 
    out64 h rfl
theorem spare_coins_is (κ) (k : Array U8 32#usize) (d : Array U8 64#usize) (i j : U32) :
    hash.spare_coins k d i j ⦃ r => bytes r.val = (real κ).spareCoins (bytes k.val) (bytes d.val) i.val j.val ⦄ := by
  unfold hash.spare_coins; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (paired_spec .spareCoins _ rfl ..) fun _ h => 
    out32 h rfl
theorem pad_half_is (κ) (k : Array U8 32#usize) (d : Array U8 64#usize) (i j : U32) :
    hash.pad_half k d i j ⦃ r => bytes r.val = (real κ).padHalf (bytes k.val) (bytes d.val) i.val j.val ⦄ := by
  unfold hash.pad_half; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (paired_spec .padHalf _ rfl ..) fun _ h => 
    out32 h rfl
theorem tag_key_is (κ) (k : Array U8 32#usize) (d : Array U8 64#usize) (i j : U32) :
    hash.tag_key k d i j ⦃ r => bytes r.val = (real κ).tagKey (bytes k.val) (bytes d.val) i.val j.val ⦄ := by
  unfold hash.tag_key; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (paired_spec .tagKey _ rfl ..) fun _ h => 
    out32 h rfl
theorem tag_is (κ) (k : Array U8 32#usize) (d : Array U8 64#usize) (i j : U32) (y : Array U8 64#usize) :
    hash.tag k d i j y ⦃ r => bytes r.val = (real κ).tag (bytes k.val) (bytes d.val) i.val j.val (bytes y.val) ⦄ := by
  unfold hash.tag; simp only [lift, bind_tc_ok, real, Party.oracles]
  rw [table_at _ (by simp [word_length])]
  exact spec_bind (paired_spec .tag _ rfl ..) fun _ h => spec_bind (feed _ h) fun _ h => 
    out32 h (by simp only [to_slice_val, List.nil_append, word32, word64, List.append_assoc])
theorem digest_is (κ) (k : U8) (b : Slice U8) : hash.digest k b ⦃ r => bytes r.val = (real κ).digest k.val (bytes b.val) ⦄ := by
  have one : bytes (Array.make 1#usize [k]).to_slice.val = [Party.byte k.val] := by rw [← byte_eq]; rfl
  unfold hash.digest; simp only [lift, bind_tc_ok]
  exact spec_bind (fed_start .digest _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h =>
    out64 h (by rw [one]; rfl)
theorem link_seed : LinkSeed := by
  intro κ Y me purpose fresh
  unfold gyre.task.Identity.link_seed
  refine spec_bind (digest_is κ _ _) fun a ha => ?_
  rw [deref_val, show gyre.message.OF_IDENTITY.val = 10 by unfold gyre.message.OF_IDENTITY; rfl] at ha
  show hash.link_seed me.coins a purpose fresh ⦃ _ ⦄
  unfold hash.link_seed; simp only [lift, bind_tc_ok]
  refine spec_bind (labelled_spec _ (by decide) (by decide)) fun _ h => spec_bind (with_spec _ _ h) fun _ h =>
    spec_bind (with_spec _ _ h) fun _ h => spec_bind (with_spec _ _ h) fun _ h => spec_bind (with_spec _ _ h) fun _ h =>
    spec_bind (digest64_spec _ h) fun y hy => (spec_ok _).2 ?_
  show bytes y.val = _
  rw [hy, ← ha, ← labelled_eq _ _ (by decide)]
  simp only [to_slice_val, List.append_assoc]
  rfl
theorem hashes : Hashes := by
  intro fair' κ g Y hY
  have fair (l) (hl : l ∈ [Label.challenge, .points, .pads, .give]) (b) (n : ℕ) (hn : n ≤ 2 ^ 25) : Enough (xof l b) n :=
    (fair' l hl b).imp fun _ h => hn.trans h
  have one (k : U8) : bytes (Array.make 1#usize [k]).to_slice.val = [Party.byte k.val] := by rw [← byte_eq]; rfl
  refine @Answers.mk (hashed Y) _ (digest_is κ) (fun v k b => ?_) (fun v => ?_) (fun a => ?_) (link_coins_is κ) (batch_seed_is κ)
    (nonce_is κ) (spare_seed_is κ) (hedge_seed_is κ) (hedge_is κ) (session_seed_is κ) (fun k c s v i l => ?_) (sign_coins_is κ)
    (dealt_key_is κ) (key_name_is κ) (spare_coins_is κ) (pad_half_is κ) (tag_key_is κ) (fun k c s i l n => ?_) (fun k c s i l n => ?_)
    (tag_is κ) (fun k s i l n hn => ?_) (fun k s i l y b n hn => ?_) hY.kemBytes hY.kemKey hY.validKey hY.encapsulate hY.decapsulate
    hY.verify hY.sign
  · show hash.view v k b ⦃ _ ⦄
    unfold hash.view; simp only [lift, bind_tc_ok]
    exact spec_bind (fed_start .view _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
      spec_bind (feed _ h) fun _ h => out64 h (by rw [one, to_slice_val]; simp)
  · show hash.challenge v ⦃ _ ⦄
    unfold hash.challenge; simp only [lift, bind_tc_ok, real, Party.oracles]
    rw [table_at _ (by simp)]
    refine spec_bind (fed_start .challenge _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (finish_spec _ h) fun s hs => ?_
    rw [fed_eq, to_slice_val, List.nil_append] at hs
    refine spec_bind (values_all s _ _ hs (fair _ (by simp) _ _ (by decide))) fun w hw => ?_
    have hw := (holds_range.1 hw).reads
    unfold gyre_hash.extension.read gyre_hash.extension.read_loop
    refine spec_mono (fill_loop _ (fun j (x : U32) => Is x (kept (xof .challenge (bytes v.val)) j)) _ _ _ (by simp) (by simp) ?_ ?_)
      fun r hr => holds_ofFn.2 ⟨by simp, fun j hj => ?_⟩
    · intro i it it' x _ hi e _ _
      simp only [gyre_hash.extension.read_loop.body, e, bind_tc_ok]
      step as ⟨a, ea⟩
      refine spec_bind (read_slice (s := alloc.vec.Vec.deref w) (by rw [deref_val]; exact hw) (k := i.val) (by omega) hi) fun u hu => ?_
      exact spec_bind (Array.update_spec x i u (by scalar_tac)) fun y ey => (spec_ok _).2 ⟨u, hu, by rw [ey]⟩
    · intro it it' x e
      simp [gyre_hash.extension.read_loop.body, e]
    · rw [Circuit.nth, dif_pos hj, Circuit.nth, dif_pos (show j < 2 ^ 25 by omega)]
      exact hr.1 j (by simp) (by simpa using hj)
  · show hash.link_kem_seed a ⦃ _ ⦄
    unfold hash.link_kem_seed; simp only [lift, bind_tc_ok, real, Party.oracles]
    rw [table_at _ (by simp)]
    exact spec_bind (fed_start .linkKemSeed _ rfl) fun _ h => spec_bind (feed _ h) fun _ h => 
      spec_bind (out64 h (by rw [to_slice_val, List.nil_append])) fun _ h => (spec_ok _).2 h
  · show hash.give_pad k c s v i l ⦃ _ ⦄
    unfold hash.give_pad; simp only [lift, bind_tc_ok]
    exact spec_bind (paired_spec .give _ rfl ..) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
      drawn h (by rw [to_slice_val]) _ (fair _ (by simp) _ _ (by decide))
  · show hash.key_mask k c s i l n ⦃ _ ⦄
    unfold hash.key_mask; simp only [lift, bind_tc_ok]
    exact spec_bind (paired_spec .keyMask _ rfl ..) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
      spec_mono (out32 h rfl) fun _ h => by rw [h, take_long, to_slice_val]; rfl
  · show hash.spare_mask k c s i l n ⦃ _ ⦄
    unfold hash.spare_mask; simp only [lift, bind_tc_ok]
    exact spec_bind (paired_spec .spareMask _ rfl ..) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
      spec_mono (out32 h rfl) fun _ h => by rw [h, take_long, to_slice_val]; rfl
  · show hash.points k s i l n ⦃ _ ⦄
    unfold hash.points; simp only [lift, bind_tc_ok]
    exact spec_bind (paired_spec .points _ rfl ..) fun _ h => drawn h rfl _ (fair _ (by simp) _ _ hn)
  · show hash.pads k s i l y b n ⦃ _ ⦄
    unfold hash.pads; simp only [lift, bind_tc_ok]
    exact spec_bind (paired_spec .pads _ rfl ..) fun _ h => spec_bind (feed _ h) fun _ h => spec_bind (feed _ h) fun _ h => 
      drawn h (by rw [to_slice_val, to_slice_val, word32]) _ (fair _ (by simp) _ _ hn)
end Refine.Gyre.Hash
