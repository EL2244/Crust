import Refine.Mqom.Proof.Tagged
/-! The pads and the masks -/
namespace Refine.Mqom
open Faest hiding Params PK byte
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom TfCore mqom_threshold
variable {P : Params}

attribute [local irreducible] tagged keyLabel

theorem bits_byte (x : U8) : bits [x] = byte x.val := by simp [bits, Selection.Mqom.byte]

theorem block_of_bytes {b : List U8} {x : Bits} {i : Nat} (h : bits b = x) :
    (⟨ofBits 128 (bits ((b.drop (16 * i)).take 16))⟩ : K) = blockAt x i := by
  simp [blockAt, bits_take, bits_drop, Faest.ofBits_take, ← Nat.mul_assoc, h]

/-- The step that hashes the number of a block and the rest of the input. -/
theorem refill_spec {γ : Type} {post : γ → Prop} (input : Std.Array U8 101#usize) (block : Std.Array U8 128#usize)
    (row : Usize) (h : row.val < 2 ^ 32) (k : _ → _ → Result γ) (hk : ∀ u v, u.val.drop 4 = input.val.drop 4 → bits v.val =
      tagged "tmqom seed PRF" [toBits (BitVec.ofNat 32 (row.val / 8)) ++ bits (input.val.drop 4)] 1024 → k u v ⦃ post ⦄) :
    (do
      let (s, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) input { «end» := 4#usize }
      let i ← row / 8#usize
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s (core.num.U32.to_le_bytes (UScalar.cast .U32 i)).to_slice
      let x ← tf_core.shake.tagged_hash (toStr "tmqom seed PRF") (Array.make 1#usize [(back s2).to_slice]).to_slice
      let (s5, back') := block.to_slice_mut
      let (_, s6) ← tf_core.shake.Xof.fill x s5
      k (back s2) (back' s6)) ⦃ post ⦄ := by
  step as ⟨s, back, hs, hs', hb⟩; step as ⟨i, hi⟩; step as ⟨s2, h2⟩
  step with tagged_hash_spec as ⟨x, hx⟩
  · decide +kernel
  obtain ⟨⟨a, y⟩, e, ha⟩ := spec_imp_exists (first_bytes_spec hx 128#usize)
  have l2 : s2.val.length = 4 := by simp [h2]
  have e2 : (back s2).val = s2.val ++ input.val.drop 4 := by simp [hb, List.setSlice!, l2]
  simp only [Array.to_slice_mut, tf_core.shake.Xof.fill, bind_tc_ok]
  refine hk _ _ (by simp [e2, l2]) ?_
  have : bits s2.val = toBits (BitVec.ofNat 32 (row.val / 8)) := by
    rw [h2, ← hi, Array.val_to_slice]; exact (u32_to_le (UScalar.cast .U32 i)).trans (congrArg toBits (BitVec.ofNat_toNat ..).symm)
  rw [Array.from_slice_val _ _ (by simp [length_outputAt])]
  simp only [tf_core.shake.Xof.bytes, ok.injEq, Prod.mk.injEq] at e
  rw [← e.1] at ha
  simpa [Array.make, e2, this] using ha

theorem seed_expand_spec {k : key.KeyShare} (h : Set P k.public_key.params) (seed id : Digest) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val < 2 ^ 32) : record.Seed.expand seed k id ⟨a, b⟩ ⦃ l => l.val = tab (b.val - a.val)
      fun r => row (dig seed) (pkOf P k.public_key) (bits id.val) k.me.val (a.val + r) ⦄ := by
  have := usize_big
  unfold record.Seed.expand
  simp only [key.KeyShare.impl.public_key, key.KeyShare.impl.me, Std.lift, bind_tc_ok]
  step as ⟨s0, back0, _, _, h0⟩; step as ⟨s2, h2⟩; step as ⟨s3, back3, _, _, h3⟩
  step with label_spec h as ⟨l, hl⟩
  step as ⟨s5, h5⟩; step as ⟨s6, back6, _, _, h6⟩; step as ⟨s8, h8⟩
  step as ⟨input, hi⟩
  step as ⟨c⟩
  have hi : input.val.drop 4 = seed.val ++ l.val ++ id.val ++ [k.me] := by
    refine List.ext_getElem! (by simp) fun j => ?_
    simp only [hi, Array.set_val_eq, h6, h3, h0, h2, h5, h8, Array.val_to_slice]
    have := seed.property; have := l.property; have := id.property
    rcases (by omega : j < 32 ∨ (32 ≤ j ∧ j < 64) ∨ (64 ≤ j ∧ j < 96) ∨ j = 96 ∨ 96 < j) with h | h | h | h | h <;>
      simp_lists <;> (try congr 1) <;> scalar_tac
  let H (r : Nat) := tagged "tmqom seed PRF" [toBits (BitVec.ofNat 32 (r / 8)) ++ bits (input.val.drop 4)] 1024
  have hH (r) : row (dig seed) (pkOf P k.public_key) (bits id.val) k.me.val r = blockAt (H r) (r % 8) := by
    simp [row, H, hi, hl, toBits_dig, bits_byte]
  have : record.Seed.expand_loop ⟨a, b⟩ input a (alloc.vec.Vec.with_capacity K c) (Array.repeat 128#usize 0#u8) ⦃ _ out =>
      out.val = tab (b.val - a.val) fun r => blockAt (H (a.val + r)) ((a.val + r) % 8) ⦄ := by
    refine index_loop _ (fun r (s : Std.Array U8 101#usize × alloc.vec.Vec K × Std.Array U8 128#usize) => a.val ≤ r ∧
      s.1.val.drop 4 = input.val.drop 4 ∧ (s.2.1.val = tab (r - a.val) fun r => blockAt (H (a.val + r)) ((a.val + r) % 8)) ∧
      (r ≠ a.val → r % 8 ≠ 0 → bits s.2.2.val = H r)) _ _ _ _ hab (by simp [tab, alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro i it it' ⟨u, out, block⟩ hi e ⟨h1, h2, h3, h4⟩
      simp only [record.Seed.expand_loop.body, e, Std.lift, bind_tc_ok]
      refine spec_bind (Pₘ := fun r : Std.Array U8 101#usize × Std.Array U8 128#usize × Span =>
        r.1.val.drop 4 = input.val.drop 4 ∧ bits r.2.1.val = H i.val ∧ r.2.2 = it') ?_ ?_
      · split
        · exact refill_spec u block i (by omega) (fun u v => ok (u, v, it')) fun _ _ h h' => by simp_all [H]
        · step as ⟨m, hm⟩
          split
          · refine spec_bind (refill_spec (post := fun r : Std.Array U8 101#usize × Std.Array U8 128#usize => r.1.val.drop 4 = input.val.drop 4 ∧ bits r.2.val = H i.val) u block i
              (by omega) (fun u v => ok (u, v)) fun _ _ h h' => by simp_all [H]) ?_
            rintro ⟨u, v⟩ h
            exact (spec_ok _).2 ⟨h.1, h.2, rfl⟩
          · simpa [h2] using h4 (by scalar_tac) (by scalar_tac)
      rintro ⟨u', block', it2⟩ ⟨g1, g2, rfl⟩
      have : out.val.length = i.val - a.val := by simp [show out.val = _ from h3, tab]
      step as ⟨m, hm⟩; step as ⟨m', hm'⟩; step with take_array_spec as ⟨x, hx⟩; step as ⟨g, hg⟩; step as ⟨out', ho⟩
      refine ⟨_, rfl, by omega, g1, ?_, fun _ _ => g2.trans (by simp only [H]; rw [show (i.val + 1) / 8 = i.val / 8 by omega])⟩
      rw [ho, show out.val = _ from h3, hg, hx, hm', hm, show i.val + 1 - a.val = i.val - a.val + 1 by omega]
      simp [tab, List.range_succ, ← block_of_bytes g2, show a.val + (i.val - a.val) = i.val by omega]
    · rintro it it' ⟨u, out, block⟩ e ⟨-, -, h3, -⟩
      simpa [record.Seed.expand_loop.body, e] using h3
  step with this as ⟨u, out, ho⟩
  simp [ho, hH, H, tf_core.ct.wipe, Array.to_slice_mut]

theorem pair_mask_spec {k : key.KeyShare} (h : Set P k.public_key.params) (j : U8) {x} (hx : k.pair_keys.val[j.val]? = some x)
    (id : Digest) (signers : Slice U8) (q : U32) (y : Digest) : k.mask j id signers q y ⦃ s => StreamOf s "tmqom pair PRF"
      [toBits (dig x), keyLabel (pkOf P k.public_key), bits id.val, bits signers.val, toBits q.bv, bits y.val] 0 ⦄ := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  unfold key.KeyShare.mask
  simp only [Std.lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step with label_spec h as ⟨l, hl⟩
  step
  refine spec_mono (tagged_hash_spec _ _ (by decide +kernel) _) fun s hs => ?_
  simpa [*, Array.make, toBits_dig] using hs

theorem stream_loop_spec {x tag fields} (h : StreamOf x tag fields 0) (m : Usize) (v : alloc.vec.Vec K) {len : Nat}
    (hl : 128 * m.val ≤ len) (hv : v.val.length + m.val ≤ Usize.max) : sign.masks_loop0_loop0 ⟨0#usize, m⟩ v x ⦃ r =>
      r.val = v.val ++ tab m.val (blockAt (tagged tag fields len)) ⦄ := by
  refine index_loop _ (fun c (s : alloc.vec.Vec K × _) => s.1.val = v.val ++ tab c (blockAt (tagged tag fields len)) ∧
    StreamOf s.2 tag fields (16 * c)) _ _ _ _ (by simp) ⟨by simp [tab], h⟩ ?_ ?_
  · rintro i it it' ⟨u, y⟩ hi e ⟨hu, hy⟩
    have : u.val.length = v.val.length + i.val := by simp_all [tab]
    simp only [sign.masks_loop0_loop0.body, e, bind_tc_ok]
    step with stream_bytes_spec hy 16#usize (len := len) as ⟨a, z, hz, ha⟩
    step*
    refine ⟨_, rfl, ?_, by simpa [Nat.mul_succ] using hz⟩
    simp_all [tab, List.range_succ, blockAt, Faest.ofBits_take, ← Nat.mul_assoc]
  · rintro it it' ⟨u, y⟩ e ⟨hu, -⟩
    simpa [sign.masks_loop0_loop0.body, e] using hu

theorem masks_spec {k : key.KeyShare} (h : Set P k.public_key.params) (id : Digest) (signers : Slice U8) (q : U32) (y : Digest)
    (hs : signers.val.length ≤ 32) (hk : ∀ j ∈ ones q, j < k.pair_keys.val.length) {len : Nat}
    (hl : 128 * (4 + signers.val.length) ≤ len) : sign.masks k id signers q y ⦃ r => r.val =
      ((ones q).filter (· ≠ k.me.val)).flatMap fun j => tab (4 + signers.val.length) (blockAt (tagged "tmqom pair PRF"
        [toBits (dig k.pair_keys.val[j]!), keyLabel (pkOf P k.public_key), bits id.val, bits signers.val, toBits q.bv,
          bits y.val] len)) ⦄ := by
  have := usize_big
  have := length_ones q
  unfold sign.masks sign.masks_loop0
  step as ⟨l, hm⟩
  have hn : l.val.length = (ones q).length := by simp [← hm]
  step with Rounds.a_spec as ⟨a, ha⟩
  step as ⟨m, hm'⟩
  step
  · have : l.val.length * m.val ≤ 32 * 36 := Nat.mul_le_mul (by omega) (by scalar_tac)
    scalar_tac
  obtain ⟨F, hF⟩ : ∃ F : Nat → List K, F = fun j => tab (4 + signers.val.length) (blockAt (tagged "tmqom pair PRF" [toBits
    (dig k.pair_keys.val[j]!), keyLabel (pkOf P k.public_key), bits id.val, bits signers.val, toBits q.bv, bits y.val] len)) :=
    ⟨_, rfl⟩
  rw [← hF]
  have hm4 : m.val = 4 + signers.val.length := by scalar_tac
  refine index_loop _ (fun c (v : alloc.vec.Vec K) => v.val = (((ones q).take c).filter (· ≠ k.me.val)).flatMap F ∧
    v.val.length ≤ 36 * c) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' v hi e ⟨hv, hv'⟩
    have hi' : i.val < (ones q).length := by scalar_tac
    simp only [sign.masks_loop0.body, e, bind_tc_ok, key.KeyShare.impl.me, List.take_succ_eq_append_getElem hi']
    step as ⟨j, hj⟩
    replace hj : (ones q)[i.val] = j.val := by simp [← hm, hj]
    have hj' : j.val < k.pair_keys.val.length := hk _ (hj ▸ List.getElem_mem hi')
    have hx : k.pair_keys.val[j.val]? = some k.pair_keys.val[j.val]! := by simp [hj']
    rw [hj, List.filter_append, List.flatMap_append, ← hv]
    split
    · step with pair_mask_spec h j hx as ⟨s, hs⟩
      step with stream_loop_spec hs (len := len) as ⟨r, hr⟩
      have : j.val ≠ k.me.val := by scalar_tac
      exact ⟨_, rfl, by simp [hr, hF, hm4, this], by simp [hr, tab]; omega⟩
    · have : j.val = k.me.val := by scalar_tac
      simp [this]; omega
  · rintro it it' v e ⟨hv, -⟩
    simpa [sign.masks_loop0.body, e, hn] using hv

end Refine.Mqom
