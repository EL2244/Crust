import Refine.Nunatak.Proof.BodiesCoins
/-! # The expansions of src/hash.rs, and Joins -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Refine.Mldsa Classical _root_.Nunatak
  Nunatak.Protocol

theorem zero8 (n : Usize) : alloc.vec.from_elem core.clone.CloneU8 0#u8 n ⦃ v => v.slice.val.length = n.val ⦄ :=
  spec_mono (zeros _ (fun _ => rfl) _ n) fun v e => (congrArg List.length e).trans (by simp)
theorem zero32 (n : Usize) : alloc.vec.from_elem core.clone.CloneU32 0#u32 n ⦃ v => v.slice.val.length = n.val ⦄ :=
  spec_mono (zeros _ (fun _ => rfl) _ n) fun v e => (congrArg List.length e).trans (by simp)
theorem zero_vec' (n : Usize) : alloc.vec.from_elem core.clone.CloneI32 0#i32 n ⦃ v => v.slice.val.length = n.val ⦄ := by
  step as ⟨v, ev⟩
  exact (congrArg List.length ev).trans (by simp)
theorem zeroTags (a : RustTag) : alloc.vec.from_elem (core.clone.CloneArray 9#usize core.clone.CloneU32) a 256#usize ⦃ v =>
    v.val.length = 256 ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec _ a 256#usize ?_) fun v e => by rw [e.1, List.length_replicate]; rfl
  exact spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl) |>.elim fun y h => h.2 ▸ h.1
theorem hash_nonce_len : nunatak_hash.params.NONCE_LEN.val = 1280 := by unfold nunatak_hash.params.NONCE_LEN; rfl
theorem hash_commit_len : nunatak_hash.params.COMMIT_LEN.val = 1536 := by unfold nunatak_hash.params.COMMIT_LEN; rfl
theorem val_modq {f : Flow} {i n k : ℕ} (h : Rule.modq.Serves f i n) (hk : k < n) :
    ((Rule.modq.kept f i k : ℕ) : Fq).val = Rule.modq.kept f i k := ZMod.val_cast_of_lt (h.lt hk)
/-- uniform on an array of nine words gives a tag. -/
theorem uniform_tag {f : Flow} {a : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f (Rule.modq.place f 0 a))
    (h : Rule.modq.Serves f 0 (a + 9)) (x : RustTag) : nunatak_hash.hash.uniform s x.to_slice ⦃ t y =>
      IsTag (x.from_slice y) (fun r => Rule.modq.kept f 0 (a + r)) ∧ Mldsa.Gives t f (Rule.modq.place f 0 (a + 9)) ⦄ := by
  have l : x.to_slice.val.length = 9 := by simp
  refine spec_mono (hash_uniform_spec s hs x.to_slice (by rw [l]; exact h.drop)) ?_
  rintro ⟨t, y⟩ ⟨hy, g⟩
  obtain ⟨ly, hy⟩ := nats_iff.1 hy
  rw [l, Rule.place_add] at g
  refine ⟨below_iff.2 ⟨by simp, fun r => ?_⟩, g⟩
  rw [Array.from_slice_val x y (ly.trans l), val_modq h (by omega), ← Rule.kept_add]
  exact hy ⟨r, by rw [l]; exact r.isLt⟩
theorem ofFn_range' (g : ℕ → ℕ) (a : ℕ) {n : ℕ} {F : Fin n → ℕ} (h : ∀ j, F j = g (a + j)) :
    List.ofFn F = (List.range' a n).map g := List.ext_getElem (by simp) fun j _ _ => by simp [h]
theorem rows_flatten (g : ℕ → ℕ) (w n : ℕ) :
    (List.ofFn fun r : Fin n => (List.range' (w * r) w).map g).flatten = (List.range' 0 (w * n)).map g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last, List.flatten_concat, Nat.mul_succ, ← List.range'_append_1, List.map_append, ← ih, Nat.zero_add]
    rfl

variable (k : Std.Array U8 32#usize) (s : Std.Array U8 64#usize) (n : U32)
theorem eta_body : nunatak_hash.hash.eta k s n ⦃ r => Below 16 r.val (realOracles.eta (bytes k.val) (bytes s.val) n.val) ⦄ := by
  unfold nunatak_hash.hash.eta
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨r, hr⟩
  replace hr := toFlow "eta" hr (by decide)
  step with zero8 as ⟨o, lo⟩
  rw [hash_commit_len] at lo
  step with hash_small_spec r hr 4#u32 o.slice (by decide) as ⟨t, y, hy, _⟩
  obtain ⟨ly, hy⟩ := nats_iff.1 hy
  refine below_iff.2 ⟨ly.trans lo, fun j => ?_⟩
  have := hy ⟨j, lo ▸ j.isLt⟩
  simp only [Nat.zero_add] at this
  exact this.trans (ZMod.val_natCast 16 _).symm
theorem eta_key_body : nunatak_hash.hash.eta_key k s n ⦃ a b => let f := flow "eta-key" (bytes k.val) (bytes s.val) n.val
    bytes a.val = read f 0 32 ∧ bytes b.val = read f 32 32 ∧
    (fieldAt (bytes a.val) 0, fieldAt (bytes b.val) 0) = realOracles.etaKey (bytes k.val) (bytes s.val) n.val ⦄ := by
  unfold nunatak_hash.hash.eta_key
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨r, hr⟩
  replace hr := toFlow "eta-key" hr (by decide)
  step with squeeze_array r hr as ⟨t, y, hy, g⟩
  step with squeeze_array t g as ⟨t', y', hy', _⟩
  exact ⟨hy, hy', by rw [hy, hy']; rfl⟩
theorem link_body : nunatak_hash.hash.online_mac_key k s ⦃ r =>
    bytes r.val = .ofFn (realOracles.link (bytes k.val) (bytes s.val)) ⦄ := by
  unfold nunatak_hash.hash.online_mac_key
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨r, hr⟩
  replace hr := toFlow "online-mac" hr (by decide)
  step with squeeze_array r hr as ⟨t, y, hy, _⟩
  exact hy.trans (read_ofFn _ 32)
theorem nonce_body (h : Rule.modq.Serves (flow "nonce" (bytes k.val) (bytes s.val) n.val) 0 1280) :
    nunatak_hash.hash.nonce_piece k s n ⦃ r => IsNonce ⟨r.1, r.2⟩ (realOracles.nonce (bytes k.val) (bytes s.val) n.val) ⦄ := by
  unfold nunatak_hash.hash.nonce_piece
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨r, hr⟩
  replace hr := toFlow "nonce" hr (by decide)
  step with zero32 as ⟨o, lo⟩
  step with zero8 as ⟨d, ld⟩
  rw [hash_nonce_len] at lo ld
  step with hash_uniform_spec r hr o.slice (lo ▸ h) as ⟨t, y, hy, g⟩
  rw [lo] at g
  step with hash_small_spec t g 3#u32 d.slice (by decide) as ⟨t', z, hz, _⟩
  obtain ⟨ly, hy⟩ := nats_iff.1 hy
  obtain ⟨lz, hz⟩ := nats_iff.1 hz
  simp only [realOracles]
  generalize flow "nonce" (bytes k.val) (bytes s.val) n.val = f at *
  have v (j : Fin (5 * 256)) : (nonceOfFlow f j).val = 8 * Rule.modq.kept f 0 j + (f (Rule.modq.place f 0 1280 + j)).val % 8 :=
    ZMod.val_cast_of_lt (by have : Rule.modq.kept f 0 j < q := h.lt j.isLt; omega)
  refine ⟨nats_iff.2 ⟨ly.trans lo, fun j => ?_⟩, below_iff.2 ⟨lz.trans ld, fun j => ?_⟩⟩
  · rw [v]; exact (hy ⟨j, lo ▸ j.isLt⟩).trans (by dsimp only; omega)
  · refine (hz ⟨j, ld ▸ j.isLt⟩).trans ?_
    rw [dither, ZMod.val_natCast, v]
    show _ % 8 = _; dsimp only; omega
theorem attempt_body (h : maskRule.Serves (flow "attempt" (bytes k.val) (bytes s.val) n.val) 0 1280)
    (h' : mask'Rule.Serves (flow "attempt" (bytes k.val) (bytes s.val) n.val)
      (maskRule.place (flow "attempt" (bytes k.val) (bytes s.val) n.val) 0 1280) 1536) :
    nunatak_hash.hash.attempt_piece k s n ⦃ r =>
      IsAttempt ⟨r.1, r.2.1, r.2.2⟩ (realOracles.attempt (bytes k.val) (bytes s.val) n.val) ⦄ := by
  unfold nunatak_hash.hash.attempt_piece nunatak_hash.params.MASK_LOW nunatak_hash.params.MASK_VALUES
    nunatak_hash.params.MASK2_LOW nunatak_hash.params.MASK2_VALUES
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨r, hr⟩
  replace hr := toFlow "attempt" hr (by decide)
  step with zero_vec' as ⟨a, la⟩
  step with zero_vec' as ⟨b, lb⟩
  step with zero8 as ⟨d, ld⟩
  rw [hash_nonce_len] at la; rw [hash_commit_len] at lb ld
  step with hash_range_spec r hr (-171)#i32 342#u32 511#u32 a.slice (by decide) (la ▸ h) as ⟨t, x, hx, g⟩
  rw [la] at g
  step with hash_range_spec t g (-9)#i32 18#u32 31#u32 b.slice (by decide) (lb ▸ h') as ⟨t', y, hy, g'⟩
  rw [lb] at g'
  step with hash_small_spec t' g' 4#u32 d.slice (by decide) as ⟨t'', z, hz, _⟩
  obtain ⟨lx, hx⟩ := ints_iff.1 hx
  obtain ⟨ly, hy⟩ := ints_iff.1 hy
  obtain ⟨lz, hz⟩ := nats_iff.1 hz
  simp only [realOracles]
  generalize flow "attempt" (bytes k.val) (bytes s.val) n.val = f at *
  refine ⟨ints_iff.2 ⟨lx.trans la, fun j => ?_⟩, ints_iff.2 ⟨ly.trans lb, fun j => ?_⟩, nats_iff.2 ⟨lz.trans ld, fun j => ?_⟩⟩
  · refine (hx ⟨j, la ▸ j.isLt⟩).trans ?_
    have : maskRule.kept f 0 j < 342 := h.lt j.isLt
    show -171 + (maskRule.kept f 0 j : ℤ) = ((maskRule.kept f 0 j % 342 : ℕ) : ℤ) - 171
    omega
  · refine (hy ⟨j, lb ▸ j.isLt⟩).trans ?_
    have : mask'Rule.kept f (maskRule.place f 0 1280) j < 18 := h'.lt j.isLt
    show -9 + (mask'Rule.kept f (maskRule.place f 0 1280) j : ℤ) = ((mask'Rule.kept f (maskRule.place f 0 1280) j % 18 : ℕ) : ℤ) - 9
    omega
  · exact hz ⟨j, ld ▸ j.isLt⟩
theorem masks_body (h : Rule.modq.Serves (flow "tag-masks" (bytes k.val) (bytes s.val) n.val) 0 18) :
    nunatak_hash.hash.tag_masks k s n ⦃ r => IsTag r.1 (realOracles.masks (bytes k.val) (bytes s.val) n.val).1 ∧
      IsTag r.2 (realOracles.masks (bytes k.val) (bytes s.val) n.val).2 ⦄ := by
  unfold nunatak_hash.hash.tag_masks
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨r, hr⟩
  replace hr := toFlow "tag-masks" hr (by decide)
  step with uniform_tag (a := 0) r hr (h.mono (by norm_num)) as ⟨t, y, hy, g⟩
  step with uniform_tag (a := 9) t g h as ⟨t', y', hy', _⟩
  simp only [Nat.zero_add] at hy
  exact ⟨hy, hy'⟩
theorem chi_body (h : Rule.modq.Serves (flow "chi" (bytes k.val) (bytes s.val) 0) 0 25344) :
    nunatak_hash.hash.chi k s ⦃ r => IsChi ⟨r⟩ (realOracles.chi (bytes k.val) (bytes s.val)) ⦄ := by
  unfold nunatak_hash.hash.chi nunatak_hash.params.NONCE_LEN nunatak_hash.params.COMMIT_LEN nunatak_hash.params.TAG_ROWS
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨r, hr⟩
  replace hr := toFlow "chi" hr (by decide)
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step with zero32 as ⟨o, lo⟩
  have lo : o.slice.val.length = 25344 := by rw [lo, eb, ea]
  step with hash_uniform_spec r hr o.slice (lo ▸ h) as ⟨t, y, hy, _⟩
  simp only [realOracles]
  generalize flow "chi" (bytes k.val) (bytes s.val) 0 = f at *
  show nats y.val = _
  rw [hy, chiWords]
  rw [ofFn_range' (Rule.modq.kept f 0) 0 (fun j => by rw [Nat.zero_add]), lo, show 25344 = 2816 * 9 from rfl, ← rows_flatten]
  refine congrArg (fun F : Fin 9 → List ℕ => (List.ofFn F).flatten) (funext fun r => ?_)
  have := r.isLt
  rw [ofFn_range' (Rule.modq.kept f 0) (2816 * r) (fun j => val_modq h (by have := j.isLt; omega)),
    ofFn_range' (Rule.modq.kept f 0) (2816 * r + 1280) (fun j => val_modq h (by have := j.isLt; omega)), ← List.map_append]
  exact congrArg _ (List.range'_append_1 (m := 1280) (n := 1536)).symm
theorem key_masks_body (h : Rule.modq.Serves (flow "key-masks" (bytes k.val) (bytes s.val) 0) 0 2304) :
    nunatak_hash.hash.key_masks k s ⦃ r => IsTags r.val (realOracles.keyMasks (bytes k.val) (bytes s.val)) ⦄ := by
  unfold nunatak_hash.hash.key_masks nunatak_hash.hash.key_masks_loop
  simp only [Std.lift, bind_tc_ok]
  step as ⟨r, hr⟩
  replace hr := toFlow "key-masks" hr (by decide)
  step with zeroTags as ⟨o, lo⟩
  simp only [realOracles]
  generalize flow "key-masks" (bytes k.val) (bytes s.val) 0 = f at *
  refine index_loop _ (fun j (x : mldsa.keccak.Stream × alloc.vec.Vec RustTag) => x.2.val.length = 256 ∧
    (∀ u < j, IsTag x.2.val[u]! fun r => Rule.modq.kept f 0 (9 * u + r)) ∧ Mldsa.Gives x.1 f (Rule.modq.place f 0 (9 * j)))
    _ _ _ _ (by simp) ⟨lo, fun u hu => by simp at hu, hr⟩ ?_ ?_
  · rintro j it it' ⟨t, x⟩ hj e ⟨lx, a, g⟩
    have hj : j.val < 256 := hj
    simp only [nunatak_hash.hash.key_masks_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index, Std.lift,
      Array.to_slice_mut]
    step with vec_write x j (lx ▸ hj) as ⟨w, back, _, eb⟩
    step with uniform_tag (a := 9 * j.val) t g (h.mono (by omega)) as ⟨t', y, hy, g'⟩
    refine ⟨_, rfl, by rw [eb, List.length_set]; exact lx, fun u hu => ?_, g'⟩
    rw [eb, set_at _ _ _ _ (lx ▸ hj)]
    split_ifs with c
    exacts [c ▸ hy, a u (by omega)]
  · rintro it it' ⟨t, x⟩ e ⟨lx, a, _⟩
    simp only [nunatak_hash.hash.key_masks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lx, fun u => a u u.isLt⟩

theorem bodies : Bodies := ⟨hashes, fun s _ _ hs => samplers s hs, coins, fun k s n => ⟨eta_body k s n, eta_key_body k s n,
  link_body k s, nonce_body k s n, attempt_body k s n, masks_body k s n, chi_body k s, key_masks_body k s⟩⟩
theorem joins : Joins := fun kem => ⟨mac_body, fun h =>
  have e (k : Std.Array U8 32#usize) (s : Std.Array U8 64#usize) (n : U32) :=
    h (bytes k.val) (bytes s.val) n.val n.hBounds (by simp) (by simp)
  @Runs.mk (made kem) realOracles mac_body (fun k s n => nonce_body k s n (e k s n).nonce)
    (fun k s n => attempt_body k s n (e k s n).attempt.1 (e k s n).attempt.2) eta_body
    (fun k s n => masks_body k s n (e k s n).masks) (fun k s => chi_body k s (e k s 0#u32).chi)
    (fun k s => key_masks_body k s (e k s 0#u32).keyMasks) (fun k s n => spec_mono (eta_key_body k s n) fun _ h => h.2.2)
    link_body⟩

end Refine.Nunatak
