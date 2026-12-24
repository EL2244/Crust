import Refine.SeedEngine.Statement.Tags
import Refine.SeedEngine.Proof.Ended
import Refine.SeedEngine.Proof.Family.Covered
import Refine.SeedEngine.Proof.Setup.Base
/-! # Tags and seals -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Refine.Mldsa (Gives read squeeze_spec)
namespace Tags

theorem print_spec (k : keys.Keys) : sealed.Keys.print k ⦃ p => p.map (bytes ·.val.val) = printOf k ⦄ := by
  unfold sealed.Keys.print printOf
  cases k.«seal» <;> simp [zeroize.Zeroizing.new]
theorem prints_spec (k : keys.Keys) (p) : sealed.Keys.prints k p ⦃ b => (b = true ↔ printOf k = p.map (bytes ·.val.val)) ⦄ := by
  unfold sealed.Keys.prints printOf
  cases k.«seal» <;> cases p
  any_goals simp; done
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Store.whole]
  exact spec_mono (same_spec _ _) fun r hr => by simpa using hr

theorem besides_mem {U j l : ℕ} (h : l ∈ besides U j) : l < 32 ∧ U.testBit l ∧ l ≠ j := by
  rw [besides, (List.nodup_range.filter _).mem_erase_iff] at h
  simpa [and_comm, and_assoc, and_left_comm] using h
theorem others_spec (k : keys.Keys) (U : U32) (hm : k.me.val < 32) : sealed.Keys.others k U ⦃ r => nats r.val = besides U.val k.me.val ⦄ := by
  unfold sealed.Keys.others
  step with Deal.one_shl k.me hm as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (Kin.members_spec _) fun r hr => ?_
  rw [hr, besides, (List.nodup_range.filter _).erase_eq_filter, List.filter_filter]
  refine List.filter_congr fun j hj => ?_
  have e : (~~~i).val = 2 ^ 32 - 1 - 2 ^ k.me.val := hi ▸ BitVec.toNat_not
  rw [UScalar.val_and, Nat.testBit_and, e, Setup.testBit_outside (Nat.pow_lt_pow_right (by norm_num) hm), Nat.testBit_two_pow]
  by_cases c : j = k.me.val <;> simp [c, List.mem_range.1 hj, eq_comm (a := k.me.val)]
theorem tag_spec (k : keys.Keys) (r l : Usize) (g : Array U8 64#usize) (guards : Bool) (hm : k.me.val < 32) (hk : Marked k)
    (hl : l.val < 32) (hp : l.val < k.pairs.val.length) (ne : l.val ≠ k.me.val) : sealed.Keys.tag k r g l guards ⦃ t => bytes t.val =
      if guards then sealTag k r.val (bytes g.val) l.val k.me.val l.val else sealTag k r.val (bytes g.val) l.val l.val k.me.val ⦄ := by
  have two : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 r)).val = le 2 r.val := by
    rw [u16_to_le, UScalar.cast_val_eq]; exact le_mod 2 r.val
  unfold sealed.Keys.tag
  cases guards
  all_goals
    simp only [lift, bind_tc_ok, if_true, Bool.false_eq_true, if_false, Array.to_slice_mut, uncurry_apply_pair]
    step with stream_spec k l "seed-engine/seal-tag" _ (by unfold Label; decide) (by omega) (by omega) hp (fun c => ne (by rw [c])) hk as ⟨st, G⟩
    step with squeeze_array st _ G as ⟨_, y, hy, _⟩
    rw [hy, sealTag]
    simp [joined, Rust.parts, two, ← Setup.byte_cast, Array.make]
/-- The places that a loop over the other members reads. -/
theorem member_at {k : keys.Keys} {U : U32} {all : alloc.vec.Vec Usize} (h : nats all.val = besides U.val k.me.val)
    (hU : U.val < 2 ^ k.pairs.val.length) {i : ℕ} (hi : i < all.val.length) : all.val.length ≤ 32 ∧ all.val[i].val < 32 ∧
    all.val[i].val < k.pairs.val.length ∧ all.val[i].val ≠ k.me.val ∧
    (besides U.val k.me.val).take (i + 1) = (besides U.val k.me.val).take i ++ [all.val[i].val] := by
  obtain ⟨a, b, c⟩ := besides_mem (U := U.val) (j := k.me.val) (l := all.val[i].val) (by
    rw [← h]; exact List.mem_map_of_mem (List.getElem_mem hi))
  refine ⟨?_, a, ?_, c, ?_⟩
  · rw [← nats_length, h]
    exact List.length_erase_le.trans ((List.length_filter_le ..).trans (by simp))
  · by_contra d
    rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at b
    cases b
  · rw [← h, List.take_succ_eq_append_getElem (by simpa using hi)]; simp [nats]
theorem tagsOut_spec (W : Words64) (k : keys.Keys) (r : Usize) (g : Array U8 64#usize) (U : U32) (hm : k.me.val < 32) (hk : Marked k)
    (hU : U.val < 2 ^ k.pairs.val.length) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 60) :
    sealed.Keys.tags_out k r g U out ⦃ t => bytes t.val = bytes out.val ++ tagsOut k r.val (bytes g.val) U.val ⦄ := by
  have big := usize_max W
  unfold sealed.Keys.tags_out
  step with others_spec k U hm as ⟨all, ha⟩
  unfold sealed.Keys.tags_out_loop
  refine index_loop _ (fun i (x : alloc.vec.Vec U8) => x.val.length = out.val.length + 32 * i ∧ bytes x.val = bytes out.val ++
    ((besides U.val k.me.val).take i).flatMap fun l => sealTag k r.val (bytes g.val) l k.me.val l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < all.val.length := by simpa using hi
    obtain ⟨m0, m1, m2, m3, m4⟩ := member_at ha hU hi
    simp only [sealed.Keys.tags_out_loop.body, e, bind_tc_ok, lift]
    step as ⟨l, hl⟩
    subst hl
    step with tag_spec k r _ g true hm hk m1 m2 m3 as ⟨t, ht⟩
    step with extend_spec x t.to_slice (by simp; omega) as ⟨y, hy⟩
    exact ⟨_, rfl, by simp [hy, h1]; omega, by simp [hy, h2, m4, ht]⟩
  · rintro it it' x e ⟨-, h2⟩
    simp only [sealed.Keys.tags_out_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← ha])] at h2⟩
theorem tagsIn_spec (W : Words64) (k : keys.Keys) (r : Usize) (g : Array U8 64#usize) (U : U32) (hm : k.me.val < 32) (hk : Marked k)
    (hU : U.val < 2 ^ k.pairs.val.length) : sealed.Keys.tags_in k r g U ⦃ t => bytes t.val.val = tagsIn k r.val (bytes g.val) U.val ⦄ := by
  have big := usize_max W
  unfold sealed.Keys.tags_in
  step with others_spec k U hm as ⟨all, ha⟩
  have few : all.val.length ≤ 32 := by
    by_contra c
    exact c (member_at ha hU (i := 0) (by omega)).1
  step as ⟨n, _⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  unfold sealed.Keys.tags_in_loop
  refine index_loop _ (fun i (x : zeroize.Zeroizing (alloc.vec.Vec U8)) => x.val.val.length = 32 * i ∧ bytes x.val.val =
    ((besides U.val k.me.val).take i).flatMap fun l => sealTag k r.val (bytes g.val) l l k.me.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < all.val.length := by simpa using hi
    obtain ⟨m0, m1, m2, m3, m4⟩ := member_at ha hU hi
    simp only [sealed.Keys.tags_in_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    step as ⟨l, hl⟩
    subst hl
    step with tag_spec k r _ g false hm hk m1 m2 m3 as ⟨t, ht⟩
    step with extend_spec x.val t.to_slice (by simp; omega) as ⟨y, hy⟩
    exact ⟨_, rfl, by simp [hy, h1]; omega, by simp [hy, h2, m4, ht]⟩
  · rintro it it' x e ⟨-, h2⟩
    simp only [sealed.Keys.tags_in_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← ha])] at h2⟩

/-- The sum of two bytes. -/
def plus (x y : Fin 256) : Fin 256 := .ofNat 256 (x.val ^^^ y.val)
theorem byte_xor (x y : U8) : byte (x ^^^ y) = plus (byte x) (byte y) := by
  have lt : x.val ^^^ y.val < 256 := Nat.xor_lt_two_pow (n := 8) x.hBounds y.hBounds
  exact Fin.ext (by simp [plus, Nat.mod_eq_of_lt lt])
theorem bytes_at (l : List U8) {i : ℕ} (h : i < l.length) : (bytes l)[i]! = byte l[i] := by simp [bytes, h]
theorem xor_at {a b : Bytes} {i : ℕ} (ha : i < a.length) (hb : i < b.length) : (xorBytes a b)[i]! = plus a[i]! b[i]! := by
  simp [xorBytes, ha, hb, plus]
theorem set_at (l : List U8) (i j : ℕ) (x : U8) (h : i < l.length) : (bytes (l.set i x))[j]! = if j = i then byte x else (bytes l)[j]! := by
  by_cases c : j = i
  · simp [bytes, c, h]
  · simp [bytes, c, List.getElem?_set_ne (Ne.symm c)]
theorem ext_at {a b : Bytes} (h : a.length = b.length) (e : ∀ i < a.length, a[i]! = b[i]!) : a = b :=
  List.ext_getElem h fun i h1 h2 => by simpa [h1, h2] using e i h1
theorem zero_at (j : ℕ) (hj : j < 32) : (List.replicate 32 (0 : Fin 256))[j]! = 0 := by
  rw [getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
/-- Byte j of the sum after k bytes. -/
def cell (t : Bytes) (j : ℕ) : ℕ → Fin 256
  | 0 => 0
  | k + 1 => if j = k % 32 then plus (cell t j k) t[k]! else cell t j k
theorem cell_add (t : Bytes) (j q : ℕ) : ∀ r ≤ 32, cell t j (32 * q + r) = if j < r then plus (cell t j (32 * q)) t[32 * q + j]! else cell t j (32 * q)
  | 0, _ => by simp
  | r + 1, h => by
    rw [← Nat.add_assoc, cell, cell_add t j q r (by omega), show (32 * q + r) % 32 = r by omega]
    by_cases c : j = r
    · simp [c]
    · simp [c, show j < r + 1 ↔ j < r by omega]
theorem sum_cells (t : Bytes) : ∀ q, 32 * q ≤ t.length →
    let s := (List.range q).foldl (fun sum i => xorBytes sum ((t.drop (32 * i)).take 32)) (List.replicate 32 0)
    s.length = 32 ∧ ∀ j < 32, s[j]! = cell t j (32 * q)
  | 0, _ => ⟨rfl, zero_at⟩
  | q + 1, h => by
    obtain ⟨a, b⟩ := sum_cells t q (by omega)
    have l : ((t.drop (32 * q)).take 32).length = 32 := by simp; omega
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Setup.xorBytes_length, a, l]; rfl, fun j hj => ?_⟩
    rw [xor_at (by omega) (by omega), b j hj, Nat.mul_succ, cell_add t j q 32 le_rfl, if_pos hj]
    simp [hj, show 32 * q + j < t.length by omega]
theorem sum_spec (tags : Slice U8) (h : 32 ∣ tags.val.length) : sealed.sum tags ⦃ s => bytes s.val = tagSum (bytes tags.val) ⦄ := by
  unfold sealed.sum sealed.sum_loop
  refine index_loop _ (fun k (x : Array U8 32#usize) => ∀ j < 32, (bytes x.val)[j]! = cell (bytes tags.val) j k) _ _ _ _ (by simp)
    zero_at ?_ ?_
  · intro i it it' x hi e I
    have hi : i.val < tags.val.length := by simpa using hi
    have lx : x.val.length = 32 := x.property
    simp only [sealed.sum_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨m, hm⟩
    have : m.val < 32 := by omega
    step as ⟨b, hb⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hy, Array.set_val_eq, set_at _ _ _ _ (by omega), cell, ← hm, byte_xor, ← I j hj, bytes_at _ hi, ← ha, hb, ← bytes_at]
    split <;> simp [*]
  · intro it it' x e I
    simp only [sealed.sum_loop.body, e, bind_tc_ok]
    obtain ⟨q, hq⟩ := h
    obtain ⟨a, b⟩ := sum_cells (bytes tags.val) q (by simp [hq])
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [tagSum, bytes_length, hq, Nat.mul_div_cancel_left _ (by norm_num)]
    exact ext_at (by rw [a]; simp) fun j hj => by rw [I j (by simpa using hj), b j (by simpa using hj), ← hq]; rfl

theorem block_spec (m : Slice U8) (block : Array U8 136#usize) (a len : Usize) (h : a.val + len.val ≤ m.val.length) (hl : len.val ≤ 136) :
    sealed.add_stream_loop0_loop0 ⟨0#usize, len⟩ m block a ⦃ r => r.val.length = m.val.length ∧ ∀ i, (bytes r.val)[i]! =
      if a.val ≤ i ∧ i < a.val + len.val then plus (bytes m.val)[i]! (bytes block.val)[i - a.val]! else (bytes m.val)[i]! ⦄ := by
  have := m.property
  have lb : block.val.length = 136 := block.property
  unfold sealed.add_stream_loop0_loop0
  refine index_loop _ (fun k (r : Slice U8) => r.val.length = m.val.length ∧ ∀ i, (bytes r.val)[i]! =
    if a.val ≤ i ∧ i < a.val + k then plus (bytes m.val)[i]! (bytes block.val)[i - a.val]! else (bytes m.val)[i]!) _ _ _ _ (by simp)
    ⟨rfl, fun i => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    simp only [sealed.add_stream_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨p, hp⟩
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, h1], fun j => ?_⟩
    rw [hy, Slice.set_val_eq, set_at _ _ _ _ (by omega), byte_xor, hv, hu, ← bytes_at, ← bytes_at, h2, h2,
      if_neg (c := a.val ≤ p.val ∧ p.val < a.val + i.val) (by omega)]
    by_cases c : j = p.val
    · rw [if_pos c, if_pos (by omega), c, hp, Nat.add_sub_cancel_left]
    · rw [if_neg c]
      exact if_congr (by omega) rfl rfl
  · rintro it it' x e I
    simp only [sealed.add_stream_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem head_mut {N : Usize} (u : Array U8 N) (b : Usize) (hb : b.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) u ⟨b⟩ ⦃ s back =>
      s.val.length = b.val ∧ ∀ s' : Slice U8, (back s').val = u.val.setSlice! 0 s'.val ⦄ := by
  unfold core.array.Array.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨b⟩ u.to_slice (by simpa using hb)) ?_
  rintro ⟨s, back⟩ ⟨-, l, eb⟩
  exact (spec_ok _).2 ⟨l, fun s' => by simp [eb, Array.from_slice]⟩
theorem blocks_spec (W : Words64) {f : Tape} (m : Slice U8) (hm : m.val.length < 2 ^ 62) (n : Usize) (hn : n.val = (m.val.length + 135) / 136)
    (st : mldsa.keccak.Stream) (G : Gives st f 0) (block : Array U8 136#usize) :
    sealed.add_stream_loop0 ⟨0#usize, n⟩ m st block ⦃ r _ => bytes r.val = xorBytes (bytes m.val) (read f 0 m.val.length) ⦄ := by
  have big := usize_max W
  unfold sealed.add_stream_loop0
  refine index_loop _ (fun k (x : Slice U8 × mldsa.keccak.Stream × Array U8 136#usize) => x.1.val.length = m.val.length ∧
    Gives x.2.1 f (min (136 * k) m.val.length) ∧ ∀ i < m.val.length, (bytes x.1.val)[i]! =
      if i < 136 * k then plus (bytes m.val)[i]! (f i) else (bytes m.val)[i]!) _ _ _ _ (by simp) ⟨rfl, by simpa using G, by simp⟩ ?_ ?_
  · rintro b it it' ⟨x, s, w⟩ hb e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [sealed.add_stream_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have lx : x.len.val = m.val.length := h1
    step as ⟨d, hd⟩
    refine spec_bind (Pₘ := fun l : Usize => l.val = min 136 (m.val.length - a.val)) ?_ fun len hl => ?_
    · split
      · step as ⟨l, e⟩
        scalar_tac
      · exact (spec_ok _).2 (by scalar_tac)
    step with head_mut w len (by simp; omega) as ⟨u, back, lu, hback⟩
    step with squeeze_spec s u h2 as ⟨s', y, y1, y2, y3⟩
    step with block_spec x (back y) a len (by omega) (by omega) as ⟨z, z1, z2⟩
    rw [lu] at y1 y2 y3
    refine ⟨_, rfl, z1.trans h1, by dsimp only; convert y3 using 1; omega, fun i hi => ?_⟩
    dsimp only
    rw [z2, h3 i hi]
    by_cases c : a.val ≤ i ∧ i < a.val + len.val
    · have lw : w.val.length = 136 := w.property
      have : (bytes (back y).val)[i - a.val]! = f i := by
        rw [hback, List.setSlice!, List.take_zero, List.nil_append, bytes_append, List.take_of_length_le (by omega), y2,
          getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp only [Refine.Mldsa.read, List.getElem_ofFn]
        congr 1; omega
      rw [if_pos c, if_neg (by omega), if_pos (by omega), this]
    · rw [if_neg c]
      exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨x, s, w⟩ e ⟨h1, -, h3⟩
    simp only [sealed.add_stream_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ext_at (by simpa [xorBytes] using h1) fun i hi => ?_⟩
    have hi : i < m.val.length := by simpa [show x.val.length = _ from h1] using hi
    rw [h3 i hi, if_pos (by omega), xor_at (by simpa) (by simpa)]
    simp [Refine.Mldsa.read, hi]
theorem stream_spec (W : Words64) (tags : Slice U8) (U : U32) (r j : Usize) (g : Array U8 64#usize) (b : Slice U8) (hb : b.val.length < 2 ^ 62) :
    sealed.add_stream U r g j tags b ⦃ c => bytes c.val = underSeal U.val r.val j.val (bytes g.val) (bytes tags.val) (bytes b.val) ⦄ := by
  have two : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 r)).val = le 2 r.val := by
    rw [u16_to_le, UScalar.cast_val_eq]; exact le_mod 2 r.val
  unfold sealed.add_stream
  simp only [lift, bind_tc_ok]
  step with head_mut (Array.repeat 7#usize 0#u8) 4#usize (by simp) as ⟨s, back, ls, hback⟩
  step as ⟨s2, e2⟩
  step as ⟨s3, back', _, l3, hback'⟩
  step as ⟨s5, e5⟩
  step as ⟨head, hh⟩
  have eh : bytes head.val = le 4 U.val ++ le 2 r.val ++ le 1 j.val := by
    rw [← u32_to_le, ← two, ← Setup.byte_cast, hh, Array.set_val_eq, hback', hback, e2, e5, to_slice_val, to_slice_val]
    generalize core.num.U32.to_le_bytes U = p
    generalize core.num.U16.to_le_bytes _ = q
    have lp : p.val.length = 4 := p.property
    have lq : q.val.length = 2 := q.property
    generalize p.val = p at lp
    generalize q.val = q at lq
    match p, lp, q, lq with
    | [_, _, _, _], _, [_, _], _ => simp [List.setSlice!]
  step with oracle_spec "seed-engine/seal" _ (by unfold Label; decide) as ⟨st, G⟩
  step as ⟨n, hn⟩
  step with blocks_spec W b hb n (by simpa using hn) st G as ⟨c, w, hc⟩
  obtain ⟨m, e⟩ := Deal.wipe_each w.val
  simp only [Array.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok, spec_ok]
  rw [hc, underSeal, ← eh]
  simp [joined, Rust.parts]
end Tags

theorem kinds_holds : Kinds := fun k => ⟨sealed_eq k, Fit.either⟩
theorem tags_holds : Tags := fun W => ⟨fun k => ⟨Tags.print_spec k, Tags.prints_spec k⟩,
  fun k r g U hm hk hU => ⟨Tags.tagsIn_spec W k r g U hm hk hU, Tags.tagsOut_spec W k r g U hm hk hU⟩,
  fun tags => ⟨Tags.sum_spec tags, fun U r j g b => Tags.stream_spec W tags U r j g b⟩⟩

end Refine.SeedEngine.Proof
