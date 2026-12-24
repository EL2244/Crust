import Refine.RimeEarned.Proof.Respond.Tools
import Refine.RimeEarned.Proof.Prime
/-! # Values in bytes, and the forms of a reply -/
noncomputable section
namespace Refine.RimeEarned.Resp
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
theorem unpacked_range (m : ℕ) (b : Bytes) (p : ℕ) : 0 ≤ unpacked m b p ∧ unpacked m b p < 2 ^ m := by
  rw [unpacked, bitsToInteger_part]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt _ (Nat.two_pow_pos m)⟩
theorem Words.push {n v f} (h : Words n v f) (a : Poly) (ha : ∀ j < 256, ((a.val[j]!).val : ℤ) = f (256 * n + j)) :
    Words (n + 1) (v ++ [a]) f := by
  refine ⟨by simp [h.1], fun p hp => ?_⟩
  rw [wordAt, get_concat, h.1]
  split
  · rw [ha _ (Nat.mod_lt _ (by norm_num))]; congr 1; omega
  · exact h.2 p (by omega)
theorem values_spec (b : Slice U8) (i : Usize) (bits : U32) (n : Usize) {m} (hm : bits.val = m) (hm' : 1 ≤ m ∧ m ≤ 20) (hn : n.val ≤ 8)
    (hb : i.val + 32 * m * n.val ≤ b.val.length) :
    respond.values b i bits n ⦃ v => Words n.val v.val (unpacked m ((bytes b.val).drop i.val)) ⦄ := by
  have big := usize_big; have := b.property
  unfold respond.values respond.values_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec Poly) => Words k z.val (unpacked m ((bytes b.val).drop i.val))) _ _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (by simp)⟩ ?_ ?_
  · intro l it it' z hl e hz
    have le := Nat.mul_le_mul_left (32 * m) (Nat.succ_le_of_lt hl)
    rw [Nat.mul_succ] at le
    unfold respond.values_loop.body
    simp only [e, bind_tc_ok, lift]
    have c : (UScalar.cast .Usize bits).val = m := by rw [← hm]; simp
    refine spec_bind (Usize.mul_spec (x := 32#usize) (by rw [c]; simp; omega)) fun i1 h1 => ?_
    replace h1 : i1.val = 32 * m := by rw [h1, c]; rfl
    refine spec_bind (Usize.mul_spec (x := i1) (y := l) (by rw [h1]; omega)) fun i2 h2 => ?_
    rw [h1] at h2
    refine spec_bind (Usize.add_spec (x := i) (y := i2) (by omega)) fun i3 h3 => ?_
    refine spec_bind (Mldsa.unpack_spec b i3 bits (by omega) (by omega) (by omega)) fun w ⟨_, w2⟩ => ?_
    refine spec_bind (alloc.vec.Vec.push_spec z w (by rw [hz.1]; omega)) fun z' e' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e']
    refine hz.push w fun j hj => ?_
    rw [← unpack_entry _ m l.val j (by omega) hj, part, List.drop_drop, ← h2, ← h3, ← part, ← hm, ← w2, co, getElem!_pos (ri w) j hj]
    simp only [ri, Vector.getElem_ofFn]
  · intro it it' z e hz
    unfold respond.values_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
theorem put_values_spec (z : Slice Poly) (bits : U32) (out : alloc.vec.Vec U8) {m n Z} (hm : bits.val = m) (hm' : 1 ≤ m ∧ m ≤ 20) (hn : n ≤ 8)
    (hz : Words n z.val Z) (hZ : ∀ p < 256 * n, Z p < 2 ^ m) (ho : out.val.length ≤ 2 ^ 21) :
    respond.put_values z bits out ⦃ r => bytes r.val = bytes out.val ++ packed m n Z ⦄ := by
  have big := usize_big
  have le : 32 * m * n ≤ 32 * 20 * 8 := Nat.mul_le_mul (by omega) hn
  have lz : z.len.val = n := by simpa using hz.1
  have len (w : R) : (simpleBitPack w (2 ^ m - 1)).length = 32 * m := by rw [simpleBitPack_length, Mldsa.bitlen_mask]
  unfold respond.put_values
  step
  simp only [lift, bind_tc_ok]
  have c : (UScalar.cast .Usize bits).val = m := by rw [← hm]; simp
  refine spec_bind (Usize.mul_spec (x := 32#usize) (by rw [c]; simp; omega)) fun w hw => ?_
  replace hw : w.val = 32 * m := by rw [hw, c]; rfl
  refine spec_bind (Usize.mul_spec (x := w) (y := z.len) (by rw [hw, lz]; omega)) fun i2 h2 => ?_
  rw [hw, lz] at h2
  refine spec_bind (Usize.add_spec (x := out.len) (y := i2) (by rw [vec_len_val]; omega)) fun i3 h3 => ?_
  rw [vec_len_val, h2] at h3
  step as ⟨out1, ho1⟩
  obtain ⟨pad, e1, lpad⟩ : ∃ pad, out1.val = out.val ++ pad ∧ pad.length = 32 * m * n :=
    ⟨List.replicate (i3.val - out.val.length) 0#u8, by rw [ho1]; simp [List.resize, show out.val.length ≤ i3.val by omega],
      by rw [List.length_replicate]; omega⟩
  have l1 : out1.val.length = out.val.length + 32 * m * n := by rw [e1, List.length_append, lpad]
  refine spec_mono (P₀ := fun r : alloc.vec.Vec U8 => Mldsa.Written r.val out1.val out.len.val (packed m n Z)) ?_ fun r g => ?_
  swap
  · rw [g.1, packed_length m n Z (by omega), e1, bytes_append, vec_len_val, ← bytes_length out.val, List.take_left,
      List.drop_of_length_le (by simp [lpad]), List.append_nil]
  unfold respond.put_values_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => Mldsa.Written s.val out1.val out.len.val
    (((polys n Z).toList.take k).flatMap (simpleBitPack · (2 ^ m - 1)))) _ _ _ _ (by simp) (.nil _ (by rw [vec_len_val]; omega)) ?_ ?_
  · rintro l it it' s hl e h
    have hl : l.val < n := by omega
    have le' := Nat.mul_le_mul_left (32 * m) (Nat.succ_le_of_lt hl)
    rw [Nat.mul_succ] at le'
    have ls := h.length
    have lw := Mldsa.length_take_flatMap (polys n Z) _ len l.val hl.le
    unfold respond.put_values_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index _ l (by rw [hz.1]; exact hl)) fun t ht => ?_
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Usize.mul_spec (x := w) (y := l) (by rw [hw]; omega)) fun i1 h1 => ?_
    rw [hw] at h1
    refine spec_bind (Usize.add_spec (x := out.len) (y := i1) (by rw [vec_len_val]; omega)) fun i4 h4 => ?_
    have at' (j : ℕ) (hj : j < 256) : ((t.val[j]!).val : ℤ) = Z (256 * l.val + j) := by
      rw [← hz.2 _ (by omega), wordAt_at _ _ hj, ht]
    refine spec_bind (Mldsa.pack_spec t bits _ i4 (by omega) (by omega)
      (fun j hj => by have := hZ (256 * l.val + j) (by omega); rw [← at' j hj] at this; rw [hm]; exact_mod_cast this)
      (by show _ ≤ s.val.length; rw [vec_len_val] at h4; omega)) fun s1 g => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Mldsa.take_succ_flatMap _ _ _ hl]
    have er : (polys n Z)[l.val] = ri t := by
      ext j hj; simp only [polys, ri, Vector.getElem_ofFn]; exact (at' j hj).symm
    rw [er]
    rw [hm] at g
    exact h.append g (by rw [lw]; omega)
  · rintro it it' s e h
    unfold respond.put_values_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hz.1])] at h⟩
theorem response_len_spec (h : IsRow x ρ) :
    respond.response_len x ⦃ r => r.val = (if ρ.kind = .fixed then 608 else 640) * ρ.l ⦄ := by
  have big := usize_big; have := h.sizes.k
  unfold respond.response_len
  refine spec_bind (l1_spec h) fun i hi => ?_
  rw [kind_fixed h, bind_tc_ok]
  split_ifs with a b b <;> simp only [decide_eq_true_eq] at a <;> try contradiction
  all_goals
    rw [bind_tc_ok]
    exact spec_mono (Usize.mul_spec (by simp; omega)) fun r hr => by rw [hr, hi, Nat.mul_comm]; rfl
theorem room_spec (h : IsRow x ρ) (n : Usize) (hn : n.val ≤ 4) : respond.room x n ⦃ r => r.val ≤ 2 ^ 20 ⦄ := by
  have big := usize_big; have := h.sizes.k
  unfold respond.room
  refine spec_bind (response_len_spec h) fun i hi => ?_
  have : i.val ≤ 640 * 7 := by rw [hi]; split <;> omega
  have : i.val * n.val ≤ 640 * 7 * 4 := Nat.mul_le_mul ‹_› hn
  step as ⟨j, hj⟩
  step as ⟨r, hr⟩
  omega
theorem below_prime_spec (z : Slice Poly) {n f} (hn : n ≤ 8) (hz : Words n z.val f) :
    respond.below_prime z ⦃ r => r = true ↔ ∀ p < 256 * n, f p < prime ⦄ := by
  have lz : z.len.val = n := by simpa using hz.1
  unfold respond.below_prime respond.below_prime_loop
  refine spec_bind (places_spec _ (by omega)) fun k hk => ?_
  rw [lz] at hk
  refine spec_mono (all_loop _ (fun p => f p < prime) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa [hk] using hr
  · intro p it it' all _ hp e
    unfold respond.below_prime_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (div_spec p) fun i hi => spec_bind (rem_spec p) fun j hj => ?_
    refine spec_bind (slice_index z i (by rw [hz.1]; omega)) fun a ha => spec_bind (Mldsa.read_spec a j (show _ < 256 by omega)) fun u hu => ?_
    refine spec_bind prime_val fun m hm => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← hz.2 _ (by omega), wordAt, ← hi, ← hj, ← ha, ← hu, ← hm, Bool.and_eq_true, decide_eq_true_eq, Nat.cast_lt]; rfl
  · intro it it' all e
    simp [respond.below_prime_loop.body, e]
theorem framed_spec (h : IsRow x g.ρ) (b : Slice U8) : respond.framed x b ⦃ r => r = true ↔ g.Framed (bytes b.val) ⦄ := by
  have big := usize_big; have := h.sizes.k
  have one (a : U8) (n : Fin 256) (y : U8) (h : y.val = n.val) : byte a = n ↔ a = y :=
    ⟨fun e => by have : a.val = n.val := congrArg Fin.val e; scalar_tac, fun e => Fin.ext (e ▸ h)⟩
  unfold respond.framed Group.Framed
  refine spec_bind (response_len_spec h) fun len hlen => ?_
  have hk := h.kind
  cases e : x.kind <;> rw [e] at hk <;> simp only [← hk, kind, reduceCtorEq, if_true, if_false] at hlen ⊢
  · step as ⟨n, hn⟩
    rw [← hlen]
    have : 608 ≤ len.val := by omega
    obtain ⟨l, hl⟩ : ∃ l, b.val = l := ⟨_, rfl⟩
    have lb : (Slice.len b).val = l.length := by simp [hl]
    split <;> rename_i c
    · have c : l.length = 1 + len.val := by scalar_tac
      obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_pos (show 0 < l.length by omega)
      have ne : l ≠ [] := by rintro rfl; simp at c; omega
      step as ⟨y, hy⟩
      have hy : y = a := by simpa [hl] using hy
      subst hy
      split <;> rename_i d
      · rw [spec_ok, hl, bytes_length, c, d]; simp; exact .inl rfl
      · rw [if_neg (by scalar_tac), spec_ok, hl]
        simp [one y 1 1#u8 rfl, d, bytes, ne]
    · have c : l.length ≠ 1 + len.val := by scalar_tac
      split <;> rename_i d
      · have d : l.length = 1 := by scalar_tac
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 d
        step as ⟨y, hy⟩
        have hy : y = a := by simpa [hl] using hy
        subst hy
        rw [hl, bytes_length]
        simp only [c, false_and, false_or]
        simp [one y 0 0#u8 rfl]
      · have d : l.length ≠ 1 := by scalar_tac
        rw [spec_ok, hl]
        simp only [Bool.false_eq_true, bytes_length, c, false_and, false_or, false_iff]
        intro e; exact d (by simpa using congrArg List.length e)
  · rw [spec_ok, decide_eq_true_eq, bytes_length, ← hlen]; scalar_tac
  · rw [bytes_length]
    split <;> rename_i c
    · have c : b.val.length = 640 * g.ρ.l := by scalar_tac
      refine spec_bind (l1_spec h) fun i hi => ?_
      refine spec_bind (values_spec b 0#usize 20#u32 i (m := 20) rfl (by omega) (by omega) (by simp; omega)) fun v hv => ?_
      refine spec_mono (below_prime_spec v.deref (n := g.ρ.l) (by omega) (by rw [deref_val, ← hi]; exact hv)) fun r hr => ?_
      rw [hr]; simp [c]
    · have c : b.val.length ≠ 640 * g.ρ.l := by scalar_tac
      simp [c]
end Refine.RimeEarned.Resp
