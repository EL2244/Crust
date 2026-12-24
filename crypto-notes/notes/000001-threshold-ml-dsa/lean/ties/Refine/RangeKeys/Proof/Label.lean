import Refine.RangeKeys.Proof.Nilas
/-! # label.rs -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

instance : Refine.Nilas.Clears (range_keys.zeroize.Zeroize.Blanket range_keys.U8.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
theorem wipe_u8 (v : alloc.vec.Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (range_keys.zeroize.Zeroize.Blanket range_keys.U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  Refine.Nilas.wipe_vec _ (fun _ => ⟨_, rfl⟩) v
theorem empty_val : (Std.Array.empty U8).val = [] := rfl
theorem chain_spec (a b c d : Slice U8) (h : a.val.length + b.val.length + c.val.length + d.val.length ≤ Usize.max) :
    label.chain a b c d ⦃ r => r.val = a.val ++ b.val ++ c.val ++ d.val ⦄ := by
  unfold label.chain
  step*
  all_goals simp_all
  all_goals omega
theorem digest_spec [X : Ext] (hX : Runs X O) (l x : Slice U8) {lab : String} {y : Bytes} (hl : bytes l.val = label lab)
    (hx : bytes x.val = y) (h0 : 0 < (label lab).length ∧ (label lab).length ≤ 64 := by decide) :
    label.digest l x ⦃ r => bytes r.val = dig O lab y ⦄ := by
  unfold label.digest
  apply spec_bind (Refine.Nilas.g_spec hX.nilas l x 64#usize (Refine.Nilas.isLabel_bytes hl h0))
  rintro v ⟨h1, h2⟩
  apply spec_bind (digest_from_spec _ _ (by simp [h1]))
  intro r hr
  apply spec_bind (wipe_u8 v)
  intro _ _
  refine (spec_ok _).2 ?_
  rw [hr, deref_val, h2, hl, hx, dig, cut]
  exact List.take_of_length_le (by simp)
theorem secret_32_spec [X : Ext] (hX : Runs X O) (l : Slice U8) (x : alloc.vec.Vec U8) {lab : String} {y : Bytes}
    (hl : bytes l.val = label lab) (hx : bytes x.val = y) (h0 : 0 < (label lab).length ∧ (label lab).length ≤ 64 := by decide) :
    label.secret_32 l x ⦃ r => bytes r.val = short O lab y ⦄ := by
  unfold label.secret_32
  apply spec_bind (Refine.Nilas.g_spec hX.nilas l _ 32#usize (Refine.Nilas.isLabel_bytes hl h0))
  rintro v ⟨h1, h2⟩
  apply spec_bind (salt_from_spec _ _ (by simp [h1]))
  intro r hr
  apply spec_bind (wipe_u8 x)
  intro _ _
  apply spec_bind (wipe_u8 v)
  intro _ _
  refine (spec_ok _).2 ?_
  rw [hr, deref_val, h2, deref_val, hl, hx, short, cut]
  exact List.take_of_length_le (by simp)
theorem g_values_spec [X : Ext] (hX : Runs X O) (l x : Slice U8) (head n : Usize) {lab : String} {y : Bytes}
    (hl : bytes l.val = label lab) (hx : bytes x.val = y) (h0 : 0 < (label lab).length ∧ (label lab).length < 64 := by decide) :
    hash.g_values l x head n ⦃ b v =>
      bytes b.val = first (O.g (label lab) y) head.val ∧ Red v.val ∧ v.val.length = n.val ∧ fq v.val = vals O lab y head.val n.val ⦄ := by
  have hn : l.val.length = (label lab).length := by rw [← hl, bytes_length]
  refine spec_mono (hX.values l x head n (List.ne_nil_of_length_pos (by omega)) (by omega)) ?_
  rintro ⟨b, v⟩ ⟨h1, h2, h3⟩
  rw [hl, hx] at h1 h3
  exact ⟨h1, h2, by simpa using congrArg List.length h3, h3⟩
theorem commit_label : bytes label.COMMIT.to_slice.val = label "range-keys/commit" := by
  rw [to_slice_val]; unfold label.COMMIT; decide
@[step] theorem label_mark_spec [X : Ext] (hX : Runs X O) (x : Slice U8) :
    label.mark x ⦃ r => bytes r.val = short O "range-keys/mark" (bytes x.val) ⦄ := by
  unfold label.mark
  simp only [lift, bind_tc_ok]
  apply spec_bind (Refine.Nilas.g_spec hX.nilas _ x 32#usize)
  rintro v ⟨h1, h2⟩
  refine spec_mono (salt_from_spec _ _ (by simp [h1])) fun r hr => ?_
  rw [hr, deref_val, h2, short, cut, show bytes _ = label "range-keys/mark" by decide]
  exact List.take_of_length_le (by simp)
@[step] theorem label_once_seed_spec [X : Ext] (hX : Runs X O) (seed : A64) (lasting : A32) (h : A64) (l : U8) :
    label.once_seed seed lasting h l ⦃ r => bytes r.val =
      short O "range-keys/once" (bytes seed.val ++ bytes lasting.val ++ bytes h.val ++ le 1 l.val) ∧ r.val.length = 32 ⦄ := by
  have big := usize_big
  unfold label.once_seed
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := seed.property; have := lasting.property; have := h.property
    simp only [to_slice_val]; scalar_tac))
  intro v hv
  apply spec_bind (Refine.Nilas.g_spec hX.nilas _ _ 32#usize)
  rintro r ⟨h1, h2⟩
  apply spec_bind (wipe_u8 v)
  intro _ _
  refine (spec_ok _).2 ⟨?_, h1⟩
  rw [h2, show bytes _ = label "range-keys/once" by decide]
  simp [short, hv, Array.make, le_one]
@[step] theorem label_kem_seed_spec [X : Ext] (hX : Runs X O) (seed : A64) (lasting : A32) (sid : A64) (l i : U8) :
    label.kem_seed seed lasting sid l i ⦃ r => bytes r.val =
      dig O "range-keys/kem" (bytes seed.val ++ bytes lasting.val ++ bytes sid.val ++ le 1 l.val ++ le 1 i.val) ⦄ := by
  have big := usize_big
  unfold label.kem_seed
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := seed.property; have := lasting.property; have := sid.property
    simp only [to_slice_val]; scalar_tac))
  intro v hv
  apply spec_bind (digest_spec hX _ _ (lab := "range-keys/kem") (by decide) rfl)
  intro r hr
  apply spec_bind (wipe_u8 v)
  intro _ _
  exact (spec_ok _).2 (hr.trans (by simp [hv, Array.make, le_one]))
@[step] theorem label_key_spec [X : Ext] (hX : Runs X O) (k : Slice U8) :
    label.key k ⦃ r => bytes r.val = keyDig O (bytes k.val) ⦄ := by
  unfold label.key
  simp only [lift, bind_tc_ok]
  exact digest_spec hX _ _ (by decide) rfl
@[step] theorem label_join_spec [X : Ext] (hX : Runs X O) (sid : A64) (l : U8) (k : Slice U8) (hw : Wide)
    (hk : k.val.length ≤ 2 ^ 60) :
    label.join sid l k ⦃ r => bytes r.val = joinDig O (bytes sid.val) l.val (bytes k.val) ⦄ := by
  have big := usize_big
  unfold label.join
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := sid.property; have := hw; unfold Wide at this
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  exact digest_spec hX _ _ (by decide) (by simp [hv, Array.make, Std.Array.empty, le_one])
@[step] theorem label_session_spec [X : Ext] (hX : Runs X O) (h : Std.Array U8 96#usize) (u a b c : Slice U8) (hw : Wide)
    (hu : u.val.length ≤ 2 ^ 30) (ha : a.val.length ≤ 2 ^ 60) (hb : b.val.length ≤ 2 ^ 60) (hc : c.val.length ≤ 2 ^ 60) :
    label.session h u a b c ⦃ r => bytes r.val =
      dig O "range-keys/session" (bytes h.val ++ bytes u.val ++ bytes a.val ++ bytes b.val ++ bytes c.val) ⦄ := by
  have big := usize_big
  have lh : h.val.length = 96 := h.property
  unfold Wide at hw
  unfold label.session
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by simp only [to_slice_val, empty_val, List.length_nil]; omega))
  intro v hv
  apply spec_bind (chain_spec _ _ _ _ (by
    simp only [deref_val, hv, to_slice_val, empty_val, List.length_append, List.length_nil]; omega))
  intro w hw'
  exact digest_spec hX _ _ (by decide) (by simp [hw', hv, Std.Array.empty])
@[step] theorem label_dealer_spec [X : Ext] (hX : Runs X O) (seed : A64) (lasting : A32) (sid : A64) (i : U8) (req : Slice U8)
    (n count : Usize) (hn : n.val ≤ 128) (hr : req.val.length ≤ 2 ^ 30) :
    label.dealer seed lasting sid i req n count ⦃ c v =>
      let x := bytes seed.val ++ (bytes lasting.val ++ bytes sid.val ++ le 1 i.val ++ bytes req.val)
      bytes c.val = first (O.g (label "range-keys/dealer") x) (32 * n.val) ∧ Red v.val ∧
        fq v.val = vals O "range-keys/dealer" x (32 * n.val) count.val ⦄ := by
  have big := usize_big
  unfold label.dealer
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by simp only [to_slice_val, empty_val, List.length_nil]; simp [Array.make]; omega))
  intro u hu
  have lu : u.val.length ≤ 2 ^ 30 + 1 := by rw [hu]; simp [Array.make, Std.Array.empty]; omega
  apply spec_bind (chain_spec _ _ _ _ (by
    have := seed.property; have := lasting.property; have := sid.property
    simp only [to_slice_val, deref_val]; scalar_tac))
  intro v hv
  step as ⟨m, hm⟩
  apply spec_bind (g_values_spec hX _ _ m count (lab := "range-keys/dealer")
    (y := bytes seed.val ++ (bytes lasting.val ++ bytes sid.val ++ le 1 i.val ++ bytes req.val)) (by decide)
    (by simp [hv, hu, Std.Array.empty, Array.make, le_one]))
  rintro ⟨b, w⟩ ⟨h1, h2, -, h3⟩
  apply spec_bind (wipe_u8 v)
  intro _ _
  rw [hm] at h1 h3
  exact (spec_ok _).2 ⟨h1, h2, h3⟩
@[step] theorem label_draw_spec [X : Ext] (hX : Runs X O) (sid : A64) (i : U8) (a : U16) (σ : Std.Array U8 51#usize)
    (w₁ w₂ : Std.Array I32 6#usize)
    (h1 : ∀ m, (weights w₁ m).natAbs ≤ 2 ^ 13) (h2 : ∀ m, (weights w₂ m).natAbs ≤ 2 ^ 13) :
    label.draw sid i a σ w₁ w₂ ⦃ op x₁ x₂ =>
      (fq op.val, intVec 5 x₁.val, intVec 6 x₂.val) = draw O (bytes sid.val) i.val a.val (bytes σ.val) (weights w₁) (weights w₂) ∧
        Red op.val ∧ op.val.length = 17 ∧ Small q 5 x₁.val ∧ Small q 6 x₂.val ⦄ := by
  have big := usize_big
  have hL : nilas.suite.L.val = 5 := by unfold nilas.suite.L; rfl
  have hK : nilas.suite.K.val = 6 := by unfold nilas.suite.K; rfl
  have hS : shape.SEED.val = 17 := by unfold shape.SEED; rfl
  have u1 := Refine.Nilas.used_le (weights w₁)
  have u2 := Refine.Nilas.used_le (weights w₂)
  have l2 := u16_to_le a
  have small : ∀ {w : Fin 6 → ℤ}, (∀ m, (w m).natAbs ≤ 2 ^ 13) → ∀ x b k, (Refine.Nilas.drawn w x b k).natAbs < q :=
    fun hw x b k => (Refine.Nilas.drawn_abs hw x b k).trans_lt (by norm_num [q])
  unfold label.draw
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  apply spec_bind (chain_spec _ _ _ _ (by simp only [to_slice_val]; scalar_tac))
  intro v hv
  apply spec_bind (Refine.Nilas.length_spec w₁ _ (by rw [hL]; omega))
  intro n₁ e₁
  apply spec_bind (Refine.Nilas.length_spec w₂ _ (by rw [hK]; omega))
  intro n₂ e₂
  rw [hL] at e₁
  rw [hK] at e₂
  step as ⟨n, e⟩
  apply spec_bind (g_values_spec hX _ _ n shape.SEED (lab := "range-keys/draw")
    (y := stem (bytes sid.val) i.val a.val (bytes σ.val)) (by decide) (by simp [stem, hv, l2, Array.make, le_one]))
  rintro ⟨b, op⟩ ⟨k1, k2, k3, k4⟩
  have lb : b.val.length = n.val := by simpa using congrArg List.length k1
  apply spec_bind (Refine.Nilas.vector_spec _ 0#usize w₁ _ _ (by simp [hL]) (fun m => (h1 m).trans (by norm_num))
    (by simp only [deref_val, hL]; scalar_tac))
  rintro x₁ ⟨a1, a2, -⟩
  apply spec_bind (Refine.Nilas.vector_spec _ n₁ w₂ _ _ (by simp [hK]) (fun m => (h2 m).trans (by norm_num))
    (by simp only [deref_val, hK]; scalar_tac))
  rintro x₂ ⟨b1, b2, -⟩
  apply spec_bind (wipe_u8 v)
  intro _ _
  apply spec_bind (wipe_u8 b)
  intro _ _
  rw [hL, deref_val] at a2
  rw [hK, deref_val] at b2
  have f1 := Array.from_slice_val (Array.repeat 5#usize (Array.repeat 256#usize 0#i32)) x₁ (by simpa using a1)
  have f2 := Array.from_slice_val (Array.repeat 6#usize (Array.repeat 256#usize 0#i32)) x₂ (by simpa using b1)
  refine (spec_ok _).2 ⟨?_, k2, k3.trans hS, fun j hj => ?_, fun j hj => ?_⟩
  · rw [f1, f2, k4, hS, show intVec 5 x₁.val = _ from funext a2, show intVec 6 x₂.val = _ from funext b2, k1, e, e₁, e₂]
    simp [draw]
  · rw [f1, a2 ⟨j, by omega⟩]; exact small h1 ..
  · rw [f2, b2 ⟨j, by omega⟩]; exact small h2 ..
@[step] theorem label_commit_key_spec [X : Ext] (hX : Runs X O) (sid : A64) (i : U8) (a : U16) (op : Std.Array U8 51#usize) :
    label.commit_key sid i a op ⦃ d p =>
      (bytes d.val, modQ 6 p.val) = commitKey O (bytes sid.val) i.val a.val (bytes op.val) ∧ Within q 6 p.val ⦄ := by
  have big := usize_big
  unfold label.commit_key
  simp only [lift, bind_tc_ok]
  have h2 := u16_to_le a
  have l2 := (core.num.U16.to_le_bytes a).property
  apply spec_bind (chain_spec _ _ _ _ (by
    have := op.property
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  have e : bytes sid.val ++ Nilas.le 1 i.val ++ bytes (alloc.vec.Vec.deref v).val = stem (bytes sid.val) i.val a.val (bytes op.val) := by
    simp [stem, hv, h2, nilas_le, Std.Array.empty]
  apply spec_bind (Refine.Nilas.pad_mod_q_spec hX.nilas _ sid i _ (by
    have := op.property; simp [hv, Std.Array.empty]; scalar_tac))
  rintro ⟨d, p⟩ ⟨k1, k2, k3⟩
  apply spec_bind (wipe_u8 v)
  intro _ _
  rw [e, commit_label] at k1 k3
  refine (spec_ok _).2 ⟨?_, k2⟩
  rw [Refine.Nilas.bytes64, k1, k3]; rfl
@[step] theorem label_commit_nonce_spec [X : Ext] (hX : Runs X O) (sid : A64) (i : U8) (a : U16)
    (op : Std.Array U8 51#usize) (b : U32) (h1 : 1 ≤ b.val) (hb : b.val ≤ 23) :
    label.commit_nonce sid i a op b ⦃ d p =>
      (bytes d.val, modB b.val 6 p.val) = commitNonce O b.val (bytes sid.val) i.val a.val (bytes op.val) ∧ Within (2 ^ b.val) 6 p.val ⦄ := by
  have big := usize_big
  unfold label.commit_nonce
  simp only [lift, bind_tc_ok]
  have h2 := u16_to_le a
  have l2 := (core.num.U16.to_le_bytes a).property
  apply spec_bind (chain_spec _ _ _ _ (by
    have := op.property
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  have e : bytes sid.val ++ Nilas.le 1 i.val ++ bytes (alloc.vec.Vec.deref v).val = stem (bytes sid.val) i.val a.val (bytes op.val) := by
    simp [stem, hv, h2, nilas_le, Std.Array.empty]
  apply spec_bind (Refine.Nilas.pad_bits_spec nilas_vectors hX.nilas _ sid i _ b (by
    have := op.property; simp [hv, Std.Array.empty]; scalar_tac) h1 hb)
  rintro ⟨d, p⟩ ⟨k1, k2, k3⟩
  apply spec_bind (wipe_u8 v)
  intro _ _
  rw [e, commit_label] at k1 k3
  refine (spec_ok _).2 ⟨?_, k2⟩
  rw [bytes_of_fixed d.property (by simp) k1, k3, List.take_of_length_le (by simp)]; rfl
@[step] theorem label_stream_spec [X : Ext] (hX : Runs X O) (sid : A64) (i l : U8) (s : A32) (n : Usize) :
    label.stream sid i l s n ⦃ v =>
      Red v.val ∧ v.val.length = n.val ∧ fq v.val = stream O (bytes sid.val) i.val l.val (bytes s.val) n.val ⦄ := by
  have big := usize_big
  unfold label.stream
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := sid.property; have := s.property
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  apply spec_bind (g_values_spec hX _ _ 0#usize n (lab := "range-keys/stream")
    (y := bytes sid.val ++ le 1 i.val ++ le 1 l.val ++ bytes s.val) (by decide) (by simp [hv, Array.make, Std.Array.empty, le_one]))
  rintro ⟨b, w⟩ ⟨-, h⟩
  apply spec_bind (wipe_u8 v)
  intro _ _
  exact (spec_ok _).2 h
@[step] theorem label_tag_key_spec [X : Ext] (hX : Runs X O) (sid : A64) (i l : U8) (s : A32) :
    label.tag_key sid i l s ⦃ r => bytes r.val = tagKey O (bytes sid.val) i.val l.val (bytes s.val) ⦄ := by
  have big := usize_big
  unfold label.tag_key
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := sid.property; have := s.property
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  exact secret_32_spec hX _ _ (by decide) (by simp [hv, Array.make, Std.Array.empty, le_one])
@[step] theorem label_tag_spec [X : Ext] (hX : Runs X O) (k : A32) (i l : U8) (d : A64) :
    label.tag k i l d ⦃ r => bytes r.val = tag O (bytes k.val) i.val l.val (bytes d.val) ∧ r.val.length = 32 ⦄ := by
  have big := usize_big
  unfold label.tag
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := k.property; have := d.property
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  apply spec_bind (Refine.Nilas.g_spec hX.nilas _ _ 32#usize)
  rintro r ⟨h1, h2⟩
  apply spec_bind (wipe_u8 v)
  intro _ _
  refine (spec_ok _).2 ⟨?_, h1⟩
  rw [h2, show bytes _ = label "range-keys/tag" by decide]
  simp [Spec.tag, short, hv, Array.make, Std.Array.empty, le_one]
@[step] theorem label_digests_spec [X : Ext] (hX : Runs X O) (x : Slice U8) :
    label.digests x ⦃ r => bytes r.val = dig O "range-keys/digests" (bytes x.val) ⦄ := by
  unfold label.digests
  simp only [lift, bind_tc_ok]
  exact digest_spec hX _ _ (by decide) rfl
@[step] theorem label_bodies_spec [X : Ext] (hX : Runs X O) (x : Slice U8) :
    label.bodies x ⦃ r => bytes r.val = dig O "range-keys/bodies" (bytes x.val) ⦄ := by
  unfold label.bodies
  simp only [lift, bind_tc_ok]
  exact digest_spec hX _ _ (by decide) rfl
@[step] theorem label_leaf_spec [X : Ext] (hX : Runs X O) (k x : Slice U8) (h : k.val.length + x.val.length ≤ Usize.max) :
    label.leaf k x ⦃ r => bytes r.val = leaf O (bytes k.val) (bytes x.val) ⦄ := by
  unfold label.leaf
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by simpa [empty_val] using h))
  intro v hv
  exact digest_spec hX _ _ (by decide) (by simp [hv, empty_val])
@[step] theorem label_group_spec [X : Ext] (hX : Runs X O) (x : Slice U8) :
    label.group x ⦃ r => bytes r.val = dig O "range-keys/group" (bytes x.val) ⦄ := by
  unfold label.group
  simp only [lift, bind_tc_ok]
  exact digest_spec hX _ _ (by decide) rfl
@[step] theorem label_core_spec [X : Ext] (hX : Runs X O) (sid : A64) (i : U8) (x : Slice U8) (hw : Wide)
    (hx : x.val.length ≤ 2 ^ 60) :
    label.core sid i x ⦃ r =>
      bytes r.val = dig O "range-keys/core" (bytes sid.val ++ le 1 i.val ++ bytes x.val) ⦄ := by
  have big := usize_big
  unfold label.core
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := sid.property; have := hw; unfold Wide at this
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  exact digest_spec hX _ _ (by decide) (by simp [hv, Array.make, Std.Array.empty, le_one])
@[step] theorem label_header_spec [X : Ext] (hX : Runs X O) (sid : A64) (i : U8) (x : Slice U8) (hw : Wide)
    (hx : x.val.length ≤ 2 ^ 60) :
    label.header sid i x ⦃ r => bytes r.val = headerDig O (bytes sid.val) i.val (bytes x.val) ⦄ := by
  have big := usize_big
  unfold label.header
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := sid.property; have := hw; unfold Wide at this
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  exact digest_spec hX _ _ (by decide) (by simp [hv, Array.make, Std.Array.empty, le_one])
@[step] theorem label_weights_spec [X : Ext] (hX : Runs X O) (d : A64) (n : Usize) :
    label.weights d n ⦃ v =>
      Red v.val ∧ v.val.length = n.val ∧ fq v.val = vals O "range-keys/weights" (bytes d.val) 0 n.val ⦄ := by
  unfold label.weights
  simp only [lift, bind_tc_ok]
  apply spec_bind (g_values_spec hX _ _ 0#usize n (lab := "range-keys/weights") (y := bytes d.val) (by decide) (by simp))
  rintro ⟨b, v⟩ ⟨-, h⟩
  exact (spec_ok _).2 h
@[step] theorem label_spot_spec [X : Ext] (hX : Runs X O) (d : A64) (i : U8) (n : Usize) :
    label.spot d i n ⦃ v =>
      Red v.val ∧ v.val.length = n.val ∧ fq v.val = vals O "range-keys/spot" (bytes d.val ++ le 1 i.val) 0 n.val ⦄ := by
  have big := usize_big
  unfold label.spot
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := d.property
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  apply spec_bind (g_values_spec hX _ _ 0#usize n (lab := "range-keys/spot") (y := bytes d.val ++ le 1 i.val) (by decide)
    (by simp [hv, Array.make, Std.Array.empty, le_one]))
  rintro ⟨b, v⟩ ⟨-, h⟩
  exact (spec_ok _).2 h
@[step] theorem label_spares_spec [X : Ext] (hX : Runs X O) (d : A64) (i : U8) (n : Usize) :
    label.spares d i n ⦃ v =>
      Red v.val ∧ v.val.length = n.val ∧ fq v.val = vals O "range-keys/spares" (bytes d.val ++ le 1 i.val) 0 n.val ⦄ := by
  have big := usize_big
  unfold label.spares
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := d.property
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  apply spec_bind (g_values_spec hX _ _ 0#usize n (lab := "range-keys/spares") (y := bytes d.val ++ le 1 i.val) (by decide)
    (by simp [hv, Array.make, Std.Array.empty, le_one]))
  rintro ⟨b, v⟩ ⟨-, h⟩
  exact (spec_ok _).2 h
@[step] theorem label_deal_spec [X : Ext] (hX : Runs X O) (sid : A64) (salt : A32) (a b : Slice U8) (hw : Wide)
    (ha : a.val.length ≤ 2 ^ 60) (hb : b.val.length ≤ 2 ^ 60) :
    label.deal sid salt a b ⦃ r => bytes r.val =
      dig O "range-keys/deal" (bytes sid.val ++ bytes salt.val ++ bytes a.val ++ bytes b.val) ⦄ := by
  have big := usize_big
  unfold label.deal
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := sid.property; have := salt.property; have := hw; unfold Wide at this
    simp only [to_slice_val]; scalar_tac))
  intro v hv
  exact digest_spec hX _ _ (by decide) (by simp [hv])
@[step] theorem label_plan_spec [X : Ext] (hX : Runs X O) (d : A64) (x : Slice U8) (hw : Wide) (hx : x.val.length ≤ 2 ^ 60) :
    label.plan d x ⦃ r => bytes r.val = dig O "range-keys/plan" (bytes d.val ++ bytes x.val) ⦄ := by
  have big := usize_big
  unfold label.plan
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := d.property; have := hw; unfold Wide at this
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  exact digest_spec hX _ _ (by decide) (by simp [hv, Std.Array.empty])
@[step] theorem label_request_spec [X : Ext] (hX : Runs X O) (p mu : A64) (x : Slice U8) (hw : Wide)
    (hx : x.val.length ≤ 2 ^ 60) :
    label.request p mu x ⦃ r =>
      bytes r.val = dig O "range-keys/request" (bytes p.val ++ bytes mu.val ++ bytes x.val) ⦄ := by
  have big := usize_big
  unfold label.request
  simp only [lift, bind_tc_ok]
  apply spec_bind (chain_spec _ _ _ _ (by
    have := p.property; have := mu.property; have := hw; unfold Wide at this
    simp only [to_slice_val, empty_val, List.length_nil]; scalar_tac))
  intro v hv
  exact digest_spec hX _ _ (by decide) (by simp [hv, Std.Array.empty])
@[step] theorem label_coordinator_spec [X : Ext] (hX : Runs X O) (seed : A64) (n : Usize) :
    label.coordinator seed n ⦃ v => Red v.val ∧ v.val.length = n.val ∧ fq v.val = own O (bytes seed.val) n.val ⦄ := by
  unfold label.coordinator
  simp only [lift, bind_tc_ok]
  apply spec_bind (g_values_spec hX _ _ 0#usize n (lab := "range-keys/coordinator") (y := bytes seed.val) (by decide)
    (by simp))
  rintro ⟨b, v⟩ ⟨-, h⟩
  exact (spec_ok _).2 h

end Refine.RangeKeys
