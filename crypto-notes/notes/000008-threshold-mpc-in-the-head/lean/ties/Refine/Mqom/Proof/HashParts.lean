import Refine.Mqom.Proof.HashState
/-! The eight hashes side by side in hash.rs -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}
open tf_core.shake

theorem dig_output {a : Digest} {x : Bits} (h : a.val = output x 0 32) : dig a = ofBits 256 (Standards.Fips202.SHAKE128 x 256).toList := by
  rw [dig, h, bits_output x (d := 256) (by omega), TfCore.ofBits_take _ (by omega), List.drop_zero]

/-- The bytes are the `n` strings `C 0, C 1, …` of `k` bytes each. -/
def Parts (d : Slice U8) (n k : Nat) (C : Nat → Bits) : Prop :=
  bits d.val = (List.range n).flatMap C ∧ ∀ e < n, (C e).length = 8 * k

theorem length_parts {C : Nat → Bits} {n k : Nat} (h : ∀ e < n, (C e).length = k) :
    ((List.range n).flatMap C).length = n * k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih fun e he => h e (by omega), h n (by omega), Nat.succ_mul]

theorem take_parts {C : Nat → Bits} {n k e : Nat} (h : ∀ e < n, (C e).length = k) (he : e < n) :
    (((List.range n).flatMap C).drop (e * k)).take k = C e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt he
  rw [Nat.add_assoc, List.range_add, List.flatMap_append, List.drop_left' (length_parts fun j hj => h j (by omega)),
    List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.take_left' (h _ (by omega)), Nat.add_zero]

variable {d : Slice U8} {n : Usize} {k : Nat} {C : Nat → Bits}

theorem Parts.length {n : Nat} (h : Parts d n k C) : d.val.length = n * k := by
  have := congrArg List.length h.1
  rw [length_bits, length_parts h.2, Nat.mul_left_comm] at this
  omega

theorem part_spec (h : Parts d n.val k C) (hn : 0 < n.val) (e : Usize) :
    hash.part d n e ⦃ s => bits s.val = C (min e.val (n.val - 1)) ⦄ := by
  have l := h.length
  unfold hash.part
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  replace ha : a.val = k := by rw [ha, Slice.len_val, Slice.length, l, Nat.mul_div_cancel_left _ hn]
  replace hc : c.val = min e.val (n.val - 1) := by scalar_tac
  have : (c.val + 1) * k ≤ n.val * k := Nat.mul_le_mul_right _ (by omega)
  have := Nat.succ_mul c.val k
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨s, hs, _⟩
  rw [hs, List.slice, bits_take, bits_drop, h.1, ← hc, show z.val - x.val = k by scalar_tac, hx, ha, Nat.mul_left_comm,
    take_parts h.2 (by omega)]

theorem eight_parts_spec (h : Parts d n.val k C) (hn : 0 < n.val) (e : Usize) (he : e.val + 7 ≤ Usize.max) :
    hash.eight_parts d n e ⦃ a => a.val.map (bits ·.val) = tab 8 fun j => C (min (e.val + j) (n.val - 1)) ⦄ := by
  unfold hash.eight_parts
  step with part_spec h hn
  iterate 7 step; step with part_spec h hn
  simp [Array.make, tab, List.range_succ, *]

theorem absorb_parts (h : Parts d n.val k C) (hn : 0 < n.val) {e : Nat} {a : Std.Array (Slice U8) 8#usize}
    (ha : a.val.map (bits ·.val) = tab 8 fun j => C (min (e + j) (n.val - 1))) (X : Nat → Bits) :
    ShakeTimes8.absorb (RATE := 168#usize) ⟨tab 8 X⟩ a ⦃ s back =>
      back s = ⟨tab 8 fun j => X j ++ C (min (e + j) (n.val - 1))⟩ ⦄ := by
  have (s) (hs : s ∈ a.val) : s.length = k := by
    obtain ⟨j, -, hj⟩ := List.mem_map.1 (ha ▸ List.mem_map_of_mem (f := fun s : Slice U8 => bits s.val) hs)
    have := h.2 _ (show min (e + j) (n.val - 1) < _ by omega)
    rw [hj, length_bits] at this
    show s.val.length = k; omega
  rw [ShakeTimes8.absorb, ite_eq_left fun s hs t ht => by rw [this s hs, this t ht],
    ← List.zipWith_map_right (g := (· ++ ·)), ha]
  simp [tab]

theorem finish_parts (X : Nat → Bits) : ShakeTimes8.finish (RATE := 168#usize) 32#usize ⟨tab 8 X⟩ ⦃ r =>
    r.val.map dig = tab 8 fun j => ofBits 256 (Standards.Fips202.SHAKE128 (X j) 256).toList ⦄ := by
  rw [ShakeTimes8.finish, ite_eq_left (by simp), spec_ok, Array.from_val, List.map_map]
  refine List.map_congr_left fun j hj => dig_output ((Array.from_val ..).trans ?_)
  simp [tab, List.mem_range.1 hj]

theorem heads_spec (n : Usize) (hn : n.val ≤ 17) (salt : K) :
    hash.commitments_loop0 ⟨0#usize, n⟩ salt (alloc.vec.Vec.new U8) ⦃ r =>
      Parts r.deref n.val 18 fun e => toBits 7#8 ++ toBits (BitVec.ofNat 8 e) ++ toBits salt.val ⦄ := by
  have := usize_big
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => Parts r.deref k 18 fun e =>
    toBits 7#8 ++ toBits (BitVec.ofNat 8 e) ++ toBits salt.val) _ _ _ _ (by simp) (by simp [Parts]) ?_ ?_
  · intro i it it' v hi e h
    have := h.length
    rw [deref_val] at this
    simp only [hash.commitments_loop0.body, e, Std.lift, bind_tc_ok]
    step with Sponge.extend_bytes as ⟨u, hu⟩
    step as ⟨a, ha⟩
    step with Sponge.extend_bytes as ⟨w, hw⟩
    refine ⟨_, rfl, ?_, fun _ _ => by simp⟩
    have : (UScalar.cast .U8 i).bv = BitVec.ofNat 8 i.val := (BitVec.ofNat_toNat ..).symm
    rw [deref_val, hw, hu, List.range_succ, List.flatMap_append, ← h.1]
    simp [ha, Array.make, bits_cons]
  · intro it it' v e h
    simp only [hash.commitments_loop0.body, e, bind_tc_ok]
    simpa using h

theorem groups_spec {heads tails : alloc.vec.Vec U8} {leaves : Slice U8} {a b c : Nat} {A B C : Nat → Bits}
    (hA : Parts heads.deref p.tau.val a A) (hB : Parts leaves p.tau.val b B) (hC : Parts tails.deref p.tau.val c C)
    (h0 : 0 < p.tau.val) (h1 : p.tau.val ≤ 17) (g : Usize) (hg : g.val = (p.tau.val + 7) / 8) :
    hash.commitments_loop1 p ⟨0#usize, g⟩ leaves heads tails (alloc.vec.Vec.with_capacity Digest p.tau) ⦃ r =>
      r.val.map dig = tab p.tau.val fun e => ofBits 256 (Standards.Fips202.SHAKE128 (A e ++ B e ++ C e) 256).toList ⦄ := by
  have := usize_big
  refine index_loop _ (fun k (r : alloc.vec.Vec Digest) => r.val.map dig = tab (min (8 * k) p.tau.val) fun e =>
    ofBits 256 (Standards.Fips202.SHAKE128 (A e ++ B e ++ C e) 256).toList) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' v hi e h
    simp only [hash.commitments_loop1.body, e, bind_tc_ok, show Shake.new 168#usize = ok ⟨[]⟩ from rfl,
      show ∀ s : Shake 168#usize, s.times8 = ok ⟨tab 8 fun _ => s.input⟩ from fun _ => rfl]
    step as ⟨f, hf⟩
    step with eight_parts_spec hA h0 as ⟨x, hx⟩
    step with absorb_parts hA h0 hx as ⟨s1, back1, h1⟩
    step with eight_parts_spec hB h0 as ⟨y, hy⟩
    rw [h1]
    step with absorb_parts hB h0 hy as ⟨s2, back2, h2⟩
    step with eight_parts_spec hC h0 as ⟨z, hz⟩
    rw [h2]
    step with absorb_parts hC h0 hz as ⟨s3, back3, h3⟩
    rw [h3]
    step with finish_parts as ⟨r, hr⟩
    step as ⟨m, hm⟩
    step as ⟨k, hk⟩
    replace hk : k.val = min (p.tau.val - f.val) 8 := by scalar_tac
    step as ⟨t, ht, _⟩
    have : v.val.length ≤ 17 := by have := congrArg List.length h; simp at this; omega
    refine spec_bind (extend_spec _ _ _ (fun a _ => ?_) (by scalar_tac)) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 a fun _ _ => rfl)
      exact e
    rw [hw, List.map_append, h, ht, List.slice, List.drop_zero, List.map_take, Array.val_to_slice, hr,
      show min (8 * (i.val + 1)) p.tau.val = f.val + k.val by omega, show min (8 * i.val) p.tau.val = f.val by omega]
    simp only [tab, List.range_add, List.map_append, ← List.map_take, List.take_range, List.map_map, List.nil_append,
      Nat.sub_zero, Nat.min_eq_left (show k.val ≤ 8 by omega)]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    rw [Function.comp, Nat.min_eq_left (by have := List.mem_range.1 hj; omega)]
  · intro it it' v e h
    simp only [hash.commitments_loop1.body, e, bind_tc_ok]
    rw [Nat.min_eq_right (by omega)] at h
    simpa using h

end Refine.Mqom
