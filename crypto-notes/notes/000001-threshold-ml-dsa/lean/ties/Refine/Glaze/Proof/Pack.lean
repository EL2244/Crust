import Refine.Glaze.Proof.Base
import Fips204.Proof.Bits
/-! # Packed values -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
namespace Rd
end Rd
open Rd
open Fips204.Pack (joined Wrote)

theorem pack_length (w : ℕ) (x : List ℕ) : (pack w x).length = (x.length * w + 7) / 8 := by
  rw [pack, Fips204.bitsToBytes_length, Fips204.flatMap_length, Nat.mul_comm]
theorem Rd.number_pack (w : ℕ) (x : List ℕ) (h : ∀ v ∈ x, v < 2 ^ w) : number (pack w x) = joined w (x.getD · 0) x.length := by
  refine (Fips204.number_bitsToBytes _).trans ((Fips204.bitsToInteger_flatMap w x).trans (Fips204.Pack.joined_congr fun i hi => ?_))
  rw [List.getD_eq_getElem _ _ hi]
  exact Nat.mod_eq_of_lt (h _ (List.getElem_mem hi))
theorem Rd.getD_lt {w : ℕ} {x : List ℕ} (h : ∀ v ∈ x, v < 2 ^ w) (i : ℕ) (hi : i < x.length) : x.getD i 0 < 2 ^ w := by
  rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
theorem unpack_shape {w n b x} (h : unpack w n b = some x) : x.length = n ∧ ∀ v ∈ x, v < 2 ^ w := by
  unfold unpack at h
  split at h
  · cases h
    refine ⟨by simp, fun v hv => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    exact Nat.mod_lt _ (by positivity)
  · cases h
theorem unpack_pack (w : ℕ) (x : List ℕ) (h : ∀ v ∈ x, v < 2 ^ w) : unpack w x.length (pack w x) = some x := by
  rw [unpack, number_pack w x h, if_pos ⟨pack_length w x, Nat.mul_comm w _ ▸ Fips204.joined_lt _ (getD_lt h)⟩]
  refine congrArg some (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  rw [List.getElem_map, List.getElem_range, Fips204.joined_digit (getD_lt h) h2, List.getD_eq_getElem _ _ h2]

theorem Rd.shift_fits {x b n : ℕ} (hx : x < 2 ^ b) (h : n + b ≤ 48) : x <<< n % U128.size = x <<< n :=
  Nat.mod_eq_of_lt ((Fips204.Pack.shift_lt hx).trans_le
    ((Nat.pow_le_pow_right (by norm_num) h).trans (by simp [U128.size, U128.numBits])))

/-- The writer, after the bytes of out, has taken m values. -/
def Rd.Packed (b : ℕ) (v : ℕ → ℕ) (out : Vec U8) (m : ℕ) (s : Vec U8 × U128 × U32) : Prop :=
  ∃ x, text s.1 = text out ++ x ∧ Wrote b v m x s.2.1.val s.2.2.val
theorem Rd.pack_bytes_spec (hw : Words64) {b m : ℕ} {v : ℕ → ℕ} {out : Vec U8} (hm : out.length + b * m / 8 < 2 ^ 60)
    (z : Vec U8) (acc : U128) (n : U32) (h : Packed b v out m (z, acc, n)) :
    session.pack_bits_loop0_loop0 z acc n ⦃ r => r.2.2.val < 8 ∧ Packed b v out m r ⦄ := by
  have big := hw.max
  unfold session.pack_bits_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.2.2.val) (Packed b v out m) _ _ _ _ h
  rintro ⟨z, acc, n⟩ h
  dsimp only
  unfold session.pack_bits_loop0_loop0.body
  split
  · obtain ⟨x, h1, ht⟩ := h
    dsimp only at h1 ht
    have c : 8 ≤ n.val := by scalar_tac
    have hc := ht.count
    have hl : z.val.length = out.val.length + x.length := by simpa [text] using congrArg List.length h1
    step as ⟨y, ey⟩
    step as ⟨z1, ez⟩
    step as ⟨acc1, ea⟩
    step as ⟨n1, en⟩
    refine ⟨⟨x ++ [byte y], ?_, ?_⟩, by omega⟩ <;> dsimp only
    · rw [text, ez, bytes_append, ← text, h1, List.append_assoc]; rfl
    · rw [ea, en]; exact ht.send_byte _ c (by rw [byte_val, ey]; exact UScalar.cast_val_eq .U8 acc)
  · exact (spec_ok _).2 ⟨by scalar_tac, h⟩

@[step] theorem pack_bits_spec (hw : Words64) (vals : Slice U64) (bits : U32) (out : Vec U8) (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 32)
    (hv : ∀ v ∈ nats vals.val, v < 2 ^ bits.val) (h : out.length + 4 * vals.length < 2 ^ 60) :
    session.pack_bits vals bits out ⦃ v => text v = text out ++ pack bits.val (nats vals.val) ⦄ := by
  have big := hw.max
  have room (m : ℕ) (hm : m ≤ vals.val.length) : out.length + bits.val * m / 8 < 2 ^ 60 := by
    have : bits.val * m ≤ 32 * vals.val.length := Nat.mul_le_mul h2 hm
    scalar_tac
  have loop : session.pack_bits_loop0 ⟨vals, 0⟩ bits out 0#u128 0#u32 ⦃ r => r.2.2.val < 8 ∧
      Packed bits.val ((nats vals.val).getD · 0) out vals.val.length r ⦄ := by
    unfold session.pack_bits_loop0
    refine yields_loop _ vals.val (fun pre s => s.2.2.val < 8 ∧ Packed bits.val ((nats vals.val).getD · 0) out pre.length s) _ ?_ ?_
      (yields_slice_zero vals) [] _ rfl ⟨by simp, [], by simp, Wrote.start⟩
    · rintro it it' ⟨z, acc, n⟩ e hs
      simp only [session.pack_bits_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
    · rintro pre x rest it it' ⟨z, acc, n⟩ ep e ⟨hn, y, a1, a2⟩
      dsimp only at hn a1 a2 ⊢
      unfold session.pack_bits_loop0.body
      simp only [e, bind_tc_ok]
      have ex : (nats vals.val).getD pre.length 0 = x.val := by simp [ep, nats]
      have hx : x.val < 2 ^ bits.val := hv _ (by simp [ep, nats])
      step as ⟨x1, e1⟩
      step as ⟨x2, e2⟩
      step as ⟨acc1, ea⟩
      step as ⟨n1, en⟩
      rw [show x1.val = x.val by scalar_tac, shift_fits hx (by omega)] at e2
      have ht := a2.take (ex ▸ hx)
      rw [ex, ← e2, ← en, ← UScalar.val_or, ← ea] at ht
      apply spec_bind (pack_bytes_spec hw (room _ (by simp [ep])) z acc1 n1 ⟨y, a1, ht⟩)
      rintro ⟨z1, acc2, n2⟩ h
      exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [List.length_append]; exact h⟩)
  unfold session.pack_bits
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  step with loop as ⟨z, acc, n, hn, hp⟩
  obtain ⟨y, a1, a2⟩ := hp
  dsimp only at a1 a2
  have hc := a2.count
  have hl : z.val.length = out.val.length + y.length := by simpa [text] using congrArg List.length a1
  have hr := room _ le_rfl
  have fin (t : Bytes) (l : t.length = (bits.val * vals.val.length + 7) / 8)
      (e : Fips204.Pack.number t = joined bits.val ((nats vals.val).getD · 0) vals.val.length) : t = pack bits.val (nats vals.val) :=
    Fips204.eq_of_number (by rw [l, pack_length, nats_length, Nat.mul_comm])
      (e.trans ((number_pack _ _ hv).trans (by rw [nats_length])).symm)
  split
  · step as ⟨x, ex⟩
    step as ⟨v, ev⟩
    have c : 0 < n.val := by scalar_tac
    have s : acc.val < 256 := a2.small.trans_le (Nat.pow_le_pow_right (by norm_num) hn.le)
    have : x.val = acc.val := by rw [ex, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt s
    rw [text, ev, bytes_append, ← text, a1, List.append_assoc, fin (y ++ bytes [x]) (by simp; omega)]
    rw [Fips204.Pack.number_append, ← a2.value, bytes_cons, Fips204.Pack.number_cons, byte_val, this]; rfl
  · have c : n.val = 0 := by scalar_tac
    rw [c] at a2
    rw [spec_ok, a1, fin y (by omega) a2.done]

theorem Rd.unpack_bytes_spec {m cnt : ℕ} (b : Slice U8) (bits : U32) (h32 : bits.val ≤ 32) (hm : m < cnt)
    (hb : b.val.length = (cnt * bits.val + 7) / 8) (acc : U128) (n : U32) (k : Usize) (hn : n.val < bits.val + 8)
    (h : Fips204.Pack.Took bits.val (bytes b.val) m k.val acc.val n.val) :
    session.unpack_bits_loop0_loop0 b bits acc n k ⦃ r => bits.val ≤ r.2.1.val ∧ r.2.1.val < bits.val + 8 ∧
      Fips204.Pack.Took bits.val (bytes b.val) m r.2.2.val r.1.val r.2.1.val ⦄ := by
  unfold session.unpack_bits_loop0_loop0
  apply loop.spec_decr_nat (fun x => 40 - x.2.1.val) (fun x => x.2.1.val < bits.val + 8 ∧
    Fips204.Pack.Took bits.val (bytes b.val) m x.2.2.val x.1.val x.2.1.val) _ _ _ _ ⟨hn, h⟩
  rintro ⟨acc, n, k⟩ ⟨hn, ht⟩
  dsimp only at hn ht ⊢
  unfold session.unpack_bits_loop0_loop0.body
  split
  · have c : n.val < bits.val := by scalar_tac
    have hc := ht.count
    have hm' : bits.val * (m + 1) ≤ bits.val * cnt := Nat.mul_le_mul_left _ hm
    rw [mul_add, Nat.mul_comm _ cnt] at hm'
    have hk : k.val < b.val.length := by omega
    have ht' := ht.fill (by simpa using hk)
    step as ⟨x, ex⟩
    step as ⟨x1, e1⟩
    step as ⟨x2, e2⟩
    step as ⟨acc1, ea⟩
    step as ⟨k1, ek⟩
    step as ⟨n1, en⟩
    have e0 : ((bytes b.val)[k.val]'(by simpa using hk)).val = x1.val := by
      rw [show x1.val = x.val by scalar_tac, ex]; simp [bytes]
    rw [shift_fits (b := 8) (by scalar_tac) (by omega)] at e2
    rw [e0, ← e2, ← en, ← UScalar.val_or, ← ea, ← ek] at ht'
    exact ⟨by omega, ht', by omega⟩
  · exact (spec_ok _).2 ⟨by scalar_tac, hn, ht⟩

@[step] theorem unpack_bits_spec (hw : Words64) (b : Slice U8) (bits : U32) (n : Usize) (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 32)
    (hn : n.val < 2 ^ 40) : session.unpack_bits b bits n ⦃ r => r.map (nats ·.val) = unpack bits.val n.val (bytes b.val) ⦄ := by
  have big := hw.max
  unfold session.unpack_bits
  step as ⟨w, ew⟩
  have ew' : w.val = bits.val := by scalar_tac
  have : n.val * w.val ≤ 2 ^ 40 * 32 := Nat.mul_le_mul hn.le (by omega)
  step as ⟨m, em⟩
  step as ⟨c, ec⟩
  rw [em, ew'] at ec
  split
  · rename_i d
    rw [spec_ok, unpack, if_neg fun x => ?_]; · rfl
    have := x.1
    rw [bytes_length] at this
    scalar_tac
  rename_i d
  have hb : b.val.length = (n.val * bits.val + 7) / 8 := by scalar_tac
  have p1 := Nat.one_le_two_pow (n := bits.val)
  have loop : session.unpack_bits_loop0 ⟨0#usize, n⟩ b bits (alloc.vec.Vec.with_capacity U64 n) 0#u128 0#u32 0#usize ⦃ r =>
      nats r.1.val = ((List.range n.val).map fun i => number (bytes b.val) / 2 ^ (bits.val * i) % 2 ^ bits.val) ∧
      r.2.val = number (bytes b.val) / 2 ^ (n.val * bits.val) ⦄ := by
    unfold session.unpack_bits_loop0
    refine index_loop _ (fun m (s : Vec U64 × U128 × U32 × Usize) => s.2.2.1.val < 8 ∧
      Fips204.Pack.Took bits.val (bytes b.val) m s.2.2.2.val s.2.1.val s.2.2.1.val ∧
      nats s.1.val = (List.range m).map fun i => number (bytes b.val) / 2 ^ (bits.val * i) % 2 ^ bits.val)
      _ _ _ _ (by simp) ⟨by simp, Fips204.Pack.Took.start, rfl⟩ ?_ ?_
    · rintro j it it' ⟨v, acc, h, k⟩ hj e ⟨hh, ht, hv⟩
      dsimp only at hh ht hv ⊢
      unfold session.unpack_bits_loop0.body
      simp only [e, bind_tc_ok]
      have hl : v.val.length = j.val := by simpa using congrArg List.length hv
      apply spec_bind (unpack_bytes_spec b bits h2 hj hb acc h k (by omega) ht)
      rintro ⟨acc1, n1, k1⟩ ⟨a1, a2, a4⟩
      dsimp only at a1 a2 a4 ⊢
      step as ⟨o, eo⟩
      rw [shift_fits (b := 1) (by simp) (by omega), Nat.one_shiftLeft] at eo
      step as ⟨mask, em⟩
      step as ⟨x, ex⟩
      step as ⟨x1, e1⟩
      step as ⟨v1, ev⟩
      step as ⟨acc2, ea⟩
      step as ⟨n2, en⟩
      refine ⟨_, rfl, by dsimp only; omega, by dsimp only; rw [ea, en]; exact a4.give a1, ?_⟩
      dsimp only
      have p : 2 ^ bits.val ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have l := Nat.mod_lt acc1.val (show 0 < 2 ^ bits.val by omega)
      have : x1.val = number (bytes b.val) / 2 ^ (bits.val * j.val) % 2 ^ bits.val := by
        refine Eq.trans ?_ (a4.low a1)
        rw [e1, UScalar.cast_val_eq, ex, Scalar.and_low (by rw [em, eo])]
        exact Nat.mod_eq_of_lt (l.trans_le p)
      rw [ev, nats_append, hv, List.range_succ, List.map_append, List.map_singleton, ← this]; rfl
    · rintro it it' ⟨v, acc, h, k⟩ e ⟨hh, ht, hv⟩
      dsimp only at hh ht hv ⊢
      unfold session.unpack_bits_loop0.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, hv, ?_⟩
      have c1 := ht.count
      have c2 := ht.within
      rw [bytes_length] at c2
      rw [Nat.mul_comm bits.val] at c1
      have := ht.value
      rwa [List.take_of_length_le (by rw [bytes_length]; omega), Nat.mul_comm bits.val] at this
  step with loop as ⟨v, acc, q1, q2⟩
  have p0 : 0 < 2 ^ (n.val * bits.val) := by positivity
  split
  · rename_i z
    rw [spec_ok, unpack, if_neg fun x => ?_]; · rfl
    rw [Nat.div_eq_of_lt x.2] at q2
    scalar_tac
  · rename_i z
    have : acc.val = 0 := by scalar_tac
    rw [this, eq_comm, Nat.div_eq_zero_iff_lt p0] at q2
    rw [spec_ok, unpack, if_pos ⟨by rw [bytes_length, hb], q2⟩, ← q1]; rfl

theorem Rd.cellsOf_length (l : List (Std.Array U16 256#usize)) : (cellsOf l).length = l.length * 256 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cellsOf, List.flatMap_cons, List.length_append, ← cellsOf, ih]; simp; omega
theorem Rd.cellsOf_get (l : List (Std.Array U16 256#usize)) (x : ℕ) (h : x / 256 < l.length) :
    (cellsOf l)[x]! = (l[x / 256].val[x % 256]'(by simp; omega)).val := by
  induction l generalizing x with
  | nil => simp at h
  | cons a l ih =>
    have la : (nats a.val).length = 256 := by simp
    rw [cellsOf, List.flatMap_cons, ← cellsOf, List.getElem!_eq_getElem?_getD]
    by_cases c : x < 256
    · rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      simp [nats, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 256 := ⟨x - 256, by omega⟩
      have e1 : (y + 256) / 256 = y / 256 + 1 := by omega
      have e2 : (y + 256) % 256 = y % 256 := by omega
      rw [List.getElem?_append_right (by omega), la, Nat.add_sub_cancel, ← List.getElem!_eq_getElem?_getD,
        ih y (by simp at h; omega)]
      simp only [e1, e2, List.getElem_cons_succ]

@[step] theorem put_cells_spec (hw : Words64) (out : Vec U8) (cells : Slice (Std.Array U16 256#usize)) (pad : Slice U16) (k : Usize)
    (bits : U32) (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 15) (hk : k.val ≤ 8) (hc : cells.length = k.val) (hp : pad.length = k.val * 256)
    (hcv : ∀ v ∈ cellsOf cells.val, v < 2 ^ bits.val) (hpv : ∀ v ∈ nats pad.val, v < 2 ^ bits.val) (h : out.length < 2 ^ 50) :
    session.put_cells out cells pad k bits ⦃ v => text v = text out ++
      pack bits.val (List.zipWith (fun c r => (c + r) % 2 ^ bits.val) (cellsOf cells.val) (nats pad.val)) ⦄ := by
  have big := hw.max
  have p : 2 ^ bits.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) h2
  have p1 := Nat.one_le_two_pow (n := bits.val)
  have lc : (cellsOf cells.val).length = k.val * 256 := by rw [cellsOf_length]; scalar_tac
  unfold session.put_cells
  step as ⟨n0, e0⟩
  step as ⟨o, eo⟩
  have eo' : o.val = 2 ^ bits.val := by
    rw [eo, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp [U16.size, U16.numBits]; omega)
  step as ⟨mask, em⟩
  step as ⟨n, en⟩
  have loop : session.put_cells_loop ⟨0#usize, n⟩ cells pad (alloc.vec.Vec.with_capacity U64 n0) mask ⦃ v => nats v.val =
      (List.range n.val).map fun x => ((cellsOf cells.val)[x]! + (nats pad.val)[x]!) % 2 ^ bits.val ⦄ := by
    unfold session.put_cells_loop
    refine index_loop _ (fun m (v : Vec U64) => nats v.val =
      (List.range m).map fun x => ((cellsOf cells.val)[x]! + (nats pad.val)[x]!) % 2 ^ bits.val) _ _ _ _ (by simp) rfl ?_ ?_
    · intro x it it' v hx e hv
      have hl : v.val.length = x.val := by simpa using congrArg List.length hv
      simp only [session.put_cells_loop.body, e, bind_tc_ok]
      step as ⟨i, ei⟩
      step as ⟨j, ej⟩
      step as ⟨a, ea⟩
      step as ⟨c, ec⟩
      step as ⟨r, er⟩
      have g1 : (cellsOf cells.val)[x.val]! = c.val := by
        rw [cellsOf_get _ _ (by scalar_tac), ec]; simp only [ea, ei, ej]
      have g2 : (nats pad.val)[x.val]! = r.val := by
        rw [getElem!_pos _ x.val (by simp; scalar_tac), er]; simp [nats]
      have b1 : c.val < 2 ^ bits.val := by
        rw [← g1, getElem!_pos _ x.val (by omega)]; exact hcv _ (List.getElem_mem _)
      have b2 : r.val < 2 ^ bits.val := by
        rw [← g2, getElem!_pos _ x.val (by simp; scalar_tac)]; exact hpv _ (List.getElem_mem _)
      step as ⟨s, es⟩
      step as ⟨t, et⟩
      step as ⟨u, eu⟩
      step as ⟨w, ew⟩
      refine ⟨w, rfl, ?_⟩
      have : u.val = (c.val + r.val) % 2 ^ bits.val := by
        rw [show u.val = t.val by scalar_tac, et, Scalar.and_low (by rw [em, eo']), es]
      rw [ew, nats_append, hv, List.range_succ, List.map_append, List.map_singleton, g1, g2, ← this]; rfl
    · intro it it' v e hv
      simp only [session.put_cells_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  step with loop as ⟨v, hv⟩
  have hl : v.val.length = n.val := by simpa using congrArg List.length hv
  have ez : nats v.val = List.zipWith (fun c r => (c + r) % 2 ^ bits.val) (cellsOf cells.val) (nats pad.val) := by
    rw [hv]
    refine List.ext_getElem (by simp [lc]; scalar_tac) fun i a1 a2 => ?_
    have hi : i < n.val := by simpa using a1
    rw [List.getElem_map, List.getElem_range, List.getElem_zipWith, getElem!_pos _ i (by omega),
      getElem!_pos _ i (by simp; scalar_tac)]
  refine spec_mono (pack_bits_spec hw _ bits out h1 (by omega) ?_ (by simp; scalar_tac)) fun r hr => by rw [hr, deref_val, ez]
  rw [deref_val, hv]
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ (by omega)

end Refine.Glaze
