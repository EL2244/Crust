import Refine.RimeEarned.Proof.Respond.Met
import Refine.RimeEarned.Proof.Respond.Values
import Refine.RimeEarned.Proof.Rows
/-! # Masks -/
noncomputable section
namespace Refine.RimeEarned.Resp
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {sx : signer.Signer} {a : Signer}
theorem byte_bit (u : U8) {q : ℕ} (h : 8 ≤ q) : u.val.testBit q = false :=
  Nat.testBit_lt_two_pow (u.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) h))
theorem twenty (l : List U8) (k : ℕ) : unpacked 20 (bytes l) k =
    (((l[5 * k / 2]!).val ||| (l[5 * k / 2 + 1]!).val <<< 8 ||| (l[5 * k / 2 + 2]!).val <<< 16) >>> (4 * (k % 2)) % 2 ^ 20 : ℕ) := by
  rw [unpacked, bitsToInteger_part]
  refine congrArg _ (Nat.eq_of_testBit_eq fun q => ?_)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, number_bit, bit_bytes, Nat.testBit_shiftRight]
  by_cases c : q < 20
  swap; · simp [c]
  rw [show q + 20 * k = 8 * (5 * k / 2) + (4 * (k % 2) + q) by omega]
  have : 4 * (k % 2) + q < 24 := by omega
  generalize 4 * (k % 2) + q = s at this
  generalize 5 * k / 2 = a
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases c1 : s < 8
  · rw [show (8 * a + s) / 8 = a by omega, show (8 * a + s) % 8 = s by omega]
    simp [show ¬ 8 ≤ s by omega, show ¬ 16 ≤ s by omega]
  rw [byte_bit l[a]! (by omega)]
  by_cases c2 : s < 16
  · rw [show (8 * a + s) / 8 = a + 1 by omega, show (8 * a + s) % 8 = s - 8 by omega]
    simp [show 8 ≤ s by omega, show ¬ 16 ≤ s by omega]
  · rw [byte_bit l[a + 1]! (q := s - 8) (by omega), show (8 * a + s) / 8 = a + 2 by omega, show (8 * a + s) % 8 = s - 16 by omega]
    simp [show 16 ≤ s by omega]
theorem shifted (y r : U32) (s : ℕ) (hs : s ≤ 24) (hy : y.val < 256) (e : r.val = y.val <<< s % U32.size) : r.val = y.val <<< s := by
  have : 2 ^ s ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hs
  rw [e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  simp only [U32.size, U32.numBits, UScalarTy.U32_numBits_eq]
  nlinarith
theorem mask_values_spec (C : Laws φ) (key lb) (n : Usize) (hn : n.val ≤ 64) : respond.mask_values key lb n ⦃ m =>
    m.val.length = 136 * n.val * 2 / 5 ∧ ∀ k < 136 * n.val * 2 / 5, ((m.val[k]!).val : ℤ) =
      unpacked 20 ((List.range n.val).flatMap (φ.block (bytes key.val) 18 · (bytes lb.val))) k ⦄ := by
  have big := usize_big
  unfold respond.mask_values
  step as ⟨v, hv, hv'⟩
  · exact array_clone _
  simp only [wipe.Wiped.new, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  have lv : v.slice.length = n.val := hv'
  refine spec_bind (C.f key frame.MASKS 0#u32 lb v.slice (by rw [lv]; simp; omega) (by rw [lv]; omega)) fun B hB => ?_
  have lB : B.val.length = n.val := by simpa [lv] using congrArg List.length hB
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => r.val = B.val.flatMap (·.val) ∧ r.val.length = 136 * n.val) ?_ fun w ⟨hw, lw⟩ => ?_
  · unfold respond.mask_values_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val = (B.val.take k).flatMap (·.val) ∧ r.val.length = 136 * k) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro j it it' s hj e ⟨a1, a2⟩
      unfold respond.mask_values_loop0.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (vec_index _ j (by rw [vec_mk_val]; omega)) fun y hy => ?_
      rw [vec_mk_val] at hy
      refine spec_bind (extend_spec s y.to_slice (by simp [a2]; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_, by simp [hu, a2]; omega⟩
      rw [hu, take_succ_get _ _ (by omega), List.flatMap_append, ← a1, ← hy]; simp
    · rintro it it' s e ⟨a1, a2⟩
      unfold respond.mask_values_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [a1, List.take_of_length_le (by omega)], a2⟩
  have ew : bytes w.val = (List.range n.val).flatMap (φ.block (bytes key.val) 18 · (bytes lb.val)) := by
    rw [lv, show frame.MASKS.val = 18 by unfold frame.MASKS; rfl] at hB
    rw [hw, List.flatMap_def, List.flatMap_def, bytes, List.map_flatten, List.map_map]
    refine (congrArg List.flatten hB).trans ?_
    simp
  rw [← ew]
  refine spec_bind (alloc.vec.Vec.push_spec w 0#u8 (by omega)) fun b hb => ?_
  have lb : b.val.length = 136 * n.val + 1 := by simp [hb, lw]
  have eb (j : ℕ) (hj : j < 136 * n.val) : b.val[j]! = w.val[j]! := by rw [hb, get_concat, if_neg (by omega)]
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨o, ho, lo⟩
  have lo : o.val.length = 136 * n.val * 2 / 5 := by rw [← h2, ← h3, ← h4]; exact lo
  refine spec_bind (Pₘ := fun m : alloc.vec.Vec U32 => m.val.length = 136 * n.val * 2 / 5 ∧
    ∀ k < 136 * n.val * 2 / 5, ((m.val[k]!).val : ℤ) = unpacked 20 (bytes w.val) k) ?_ fun m hm => (spec_ok _).2 hm
  unfold respond.mask_values_loop1
  refine spec_mono (fill_list (·.val) _ (fun k (u : U32) => (u.val : ℤ) = unpacked 20 (bytes w.val) k) _ _ o (by simp) (by simp) ?_ ?_)
    fun m hm => ⟨hm.1.trans lo, fun k hk => hm.2.1 k (by simp) (by rw [vec_len_val]; omega)⟩
  · intro k it it' y _ hk e ly _ _
    rw [vec_len_val, lo] at hk
    unfold respond.mask_values_loop1.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨j, ej⟩
    step as ⟨p, ep⟩
    refine spec_bind (vec_index b p (by omega)) fun x0 e0 => ?_
    step as ⟨p1, ep1⟩
    refine spec_bind (vec_index b p1 (by omega)) fun x1 e1 => ?_
    step as ⟨i6, ei6, _⟩
    step as ⟨p2, ep2⟩
    refine spec_bind (vec_index b p2 (by omega)) fun x2 e2 => ?_
    step as ⟨i11, ei11, _⟩
    step as ⟨i12, ei12⟩
    step as ⟨i13, ei13⟩
    step as ⟨i14, ei14, _⟩
    refine spec_bind (vec_mut y k (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hback⟩
    refine (spec_ok _).2 ⟨_, _, ?_, hback _, rfl⟩
    have small (y : U8) : (core.convert.num.FromU32U8.from y).val < 256 := by
      rw [core.convert.num.FromU32U8.from_val_eq]; exact y.hBounds
    rw [Scalar.and_low (k := 20) rfl, twenty, ei14, UScalar.val_or, UScalar.val_or, shifted _ _ 8 (by omega) (small _) ei6,
      shifted _ _ 16 (by omega) (small _) ei11, ei13, ei12, e0, e1, e2, eb _ (by omega), eb _ (by omega), eb _ (by omega), ep2, ep1, ep, ej]
    simp only [core.convert.num.FromU32U8.from_val_eq]
  · intro it it' y e
    simp [respond.mask_values_loop1.body, e]

/-- The words hold the values Z mod 2^32. -/
abbrev Wraps (n : ℕ) (z : List Poly) (Z : ℕ → ℤ) : Prop := Words n z (Z · % 2 ^ 32)
theorem moved (up : Bool) (a m : U32) {Z M : ℤ} (ha : (a.val : ℤ) = Z % 2 ^ 32) (hm : (m.val : ℤ) = M) :
    ((if up then core.num.U32.wrapping_add a m else core.num.U32.wrapping_sub a m).val : ℤ) = (Z + if up then M else -M) % 2 ^ 32 := by
  have := m.hBounds
  cases up <;> simp only [Bool.false_eq_true, if_false, if_true, core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_sub_val_eq,
    Scalar.size_eq, UScalarTy.numBits] at * <;> omega
theorem move_spec (up : Bool) (u : U32) (m : alloc.vec.Vec U32) (k : Usize) (hk : k.val < m.val.length) : (if up then do
      let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) m k; ok (core.num.U32.wrapping_add u w)
    else do let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) m k; ok (core.num.U32.wrapping_sub u w))
    ⦃ r => r = if up then core.num.U32.wrapping_add u m.val[k.val]! else core.num.U32.wrapping_sub u m.val[k.val]! ⦄ := by
  split_ifs <;> exact spec_bind (vec_index m k hk) fun w hw => (spec_ok _).2 (by rw [hw])
theorem add_mask_spec (C : Laws φ) (key lb) (up : Bool) (z : Slice Poly) {n Z} (hn : n ≤ 8) (hz : Wraps n z.val Z) :
    respond.add_mask key lb up z ⦃ r => let V := unpacked 20 ((List.range (640 * n ⌈/⌉ 136)).flatMap (φ.block (bytes key.val) 18 · (bytes lb.val)))
      Wraps n r.val fun p => Z p + if up then V p else -V p ⦄ := by
  have big := usize_big
  have lz : z.len.val = n := by simpa using hz.1
  unfold respond.add_mask
  refine spec_bind (Usize.mul_spec (x := 640#usize) (y := z.len) (by simp only [lz]; simp; omega)) fun i hi => ?_
  replace hi : i.val = 640 * n := by rw [hi, lz]; rfl
  refine spec_bind (core.num.Usize.div_ceil_spec i 136#usize (by simp)) fun c hc => ?_
  replace hc : c.val = (640 * n + 136 - 1) / 136 := by rw [hc, hi]; rfl
  refine spec_bind (mask_values_spec C key lb c (by omega)) fun m ⟨lm, hm⟩ => ?_
  rw [Nat.ceilDiv_eq_add_pred_div, ← hc]
  generalize unpacked 20 _ = V at hm
  refine spec_bind (places_spec _ (by omega)) fun k hk => ?_
  rw [lz] at hk
  unfold respond.add_mask_loop
  refine index_loop _ (fun k (r : Slice Poly × alloc.vec.Vec U32) => r.2 = m ∧ Words n r.1.val fun p =>
    if p < k then (Z p + if up then V p else -V p) % 2 ^ 32 else Z p % 2 ^ 32) _ _ _ _ (by simp) ⟨rfl, hz.start _⟩ ?_ ?_
  · rintro p it it' ⟨r, _⟩ hp e ⟨rfl, h⟩
    dsimp only at h lm hm
    have lr := h.1
    unfold respond.add_mask_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (div_spec p) fun i hi => spec_bind (rem_spec p) fun j hj => ?_
    refine spec_bind (slice_index r i (by omega)) fun a ha => spec_bind (Mldsa.read_spec a j (show _ < 256 by omega)) fun u hu => ?_
    refine spec_bind (move_spec up u _ p (by omega)) fun t ht => ?_
    refine spec_bind (div_spec p) fun i2 hi2 => spec_bind (rem_spec p) fun j2 hj2 => spec_bind (slice_mut r i2 (by omega)) ?_
    rintro ⟨a2, back⟩ ⟨e2, hback⟩
    refine spec_bind (Array.update_spec a2 j2 t (by simp; omega)) fun a3 e3 => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    dsimp only
    rw [hback]
    exact h.write (by omega) hi2 hj2 e2 e3 (ht ▸ moved up _ _ (h.read (by omega) hi hj ha hu) (hm _ (by omega)))
  · rintro it it' ⟨r, _⟩ e ⟨-, h⟩
    unfold respond.add_mask_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.stop hk⟩
omit [rime_earned.Ext] in
theorem filter_at (l : List ℤ) (P : ℤ → Bool) {k : ℕ} (hk : k < l.length) (h : P l[k]!) :
    (l.filter P)[((l.take k).filter P).length]! = l[k]! := by
  rw [getElem!_pos l k hk] at h ⊢
  conv_lhs => enter [1, 2]; rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  rw [List.filter_append, List.filter_cons_of_pos h]
  simp [List.getElem!_eq_getElem?_getD]
theorem add_prime_mask_spec (C : Laws φ) (c : Usize) (hc : c.val = 34) (key lb) (up : Bool) (z : Slice Poly) {n Z} (hn : n ≤ 8)
    (hz : Wraps n z.val Z) : respond.add_prime_mask c key lb up z ⦃ b r =>
      let v := ((List.range 1849).map (unpacked 20 ((List.range 34).flatMap (φ.block (bytes key.val) 18 · (bytes lb.val))))).filter (· < (prime : ℤ))
      (b = true ↔ 256 * n ≤ v.length) ∧ Wraps n r.val fun p => Z p + if up then v[p]! else -v[p]! ⦄ := by
  have big := usize_big
  have lz : z.len.val = n := by simpa using hz.1
  unfold respond.add_prime_mask
  refine spec_bind (mask_values_spec C key lb c (by omega)) fun m ⟨lm, hm⟩ => ?_
  rw [hc] at lm hm
  have small := fun k => (unpacked_range 20 ((List.range 34).flatMap (φ.block (bytes key.val) 18 · (bytes lb.val))) k).2
  generalize unpacked 20 _ = V at hm small
  have eL (k : ℕ) (hk : k < 1849) : ((List.range 1849).map V)[k]! = V k := by
    rw [getElem!_pos _ k (by simpa), List.getElem_map, List.getElem_range]
  have lL : ((List.range 1849).map V).length = 1849 := by simp
  generalize (List.range 1849).map V = L at eL lL
  refine spec_bind (places_spec _ (by omega)) fun k hk => ?_
  rw [lz] at hk
  generalize ev : L.filter (· < (prime : ℤ)) = v
  refine spec_bind (Pₘ := fun r : Slice Poly × Usize => r.2.val = min k.val v.length ∧ Words n r.1.val fun p =>
    if p < r.2.val then (Z p + if up then v[p]! else -v[p]!) % 2 ^ 32 else Z p % 2 ^ 32) ?_ ?_
  swap
  · rintro ⟨r, p⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    refine (spec_ok _).2 ⟨by rw [decide_eq_true_eq, UScalar.eq_equiv]; omega, h2.congr fun j hj => ?_⟩
    dsimp only
    split
    · rfl
    · rw [getElem!_neg v j (by omega)]; simp
  unfold respond.add_prime_mask_loop
  refine index_loop _ (fun j (r : Slice Poly × Usize) => r.2.val = min k.val ((L.take j).filter (· < (prime : ℤ))).length ∧ Words n r.1.val
    fun p => if p < r.2.val then (Z p + if up then v[p]! else -v[p]!) % 2 ^ 32 else Z p % 2 ^ 32) _ _ _ _ (by simp) ⟨by simp, hz.start _⟩ ?_ ?_
  · rintro j it it' ⟨r, p⟩ hj e ⟨h1, h⟩
    dsimp only at h1 h
    rw [vec_len_val, lm] at hj
    have lr := h.1
    have ej := hm _ hj
    have sj := small j.val
    have next : ((L.take (j.val + 1)).filter (· < (prime : ℤ))).length =
        ((L.take j.val).filter (· < (prime : ℤ))).length + if V j.val < prime then 1 else 0 := by
      rw [take_succ_get _ _ (by omega), List.filter_append, List.length_append, eL _ hj]
      split <;> simp [*]
    unfold respond.add_prime_mask_loop.body
    simp only [e, bind_tc_ok, lift, ct.open]
    refine spec_bind (vec_index m j (by omega)) fun w hw => spec_bind prime_val fun M hM => ?_
    rw [← hw] at ej
    step as ⟨t, ht⟩
    have et : t.val = if w.val < M.val then 1 else 0 := by
      rw [ht]; exact Scalar.top_of_sub (k := 31) rfl (by omega) (by rw [hM]; decide)
    split <;> rename_i d
    swap
    · have : ¬ w.val < M.val := fun c => d (by rw [if_pos c] at et; scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by rw [next, if_neg (by omega)]; exact h1, h⟩
    have lt : V j.val < prime := by
      have : w.val < M.val := by by_contra c; rw [if_neg c, d] at et; cases et
      omega
    rw [if_pos lt] at next
    split <;> rename_i d'
    swap
    · have : ¬ p.val < k.val := d'
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, h⟩
    have d' : p.val < k.val := d'
    have ep : v[p.val]! = V j.val := by
      rw [← ev, ← eL _ hj, ← filter_at L (· < (prime : ℤ)) (by omega) (by rw [eL _ hj]; simpa using lt)]; congr 1; omega
    refine spec_bind (div_spec p) fun i hi => spec_bind (rem_spec p) fun i' hi' => ?_
    refine spec_bind (slice_index r i (by omega)) fun a ha => spec_bind (Mldsa.read_spec a i' (show _ < 256 by omega)) fun u hu => ?_
    refine spec_bind (move_spec up u _ j (by omega)) fun s hs => ?_
    refine spec_bind (div_spec p) fun i2 hi2 => spec_bind (rem_spec p) fun j2 hj2 => spec_bind (slice_mut r i2 (by omega)) ?_
    rintro ⟨a2, back⟩ ⟨e2, hback⟩
    refine spec_bind (Array.update_spec a2 j2 s (by simp; omega)) fun a3 e3 => ?_
    refine spec_bind (Usize.add_spec (x := p) (y := 1#usize) (by simp; omega)) fun p' hp' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    replace hp' : p'.val = p.val + 1 := hp'
    dsimp only
    rw [hback, hp']
    exact ⟨by omega, h.write (by omega) hi2 hj2 e2 e3 (hs ▸ moved up _ _ (h.read (by omega) hi hi' ha hu) (by rw [ep, ← hw, ej]))⟩
  · rintro it it' ⟨r, p⟩ e h
    unfold respond.add_prime_mask_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [vec_len_val]; omega), ev] at h⟩

/-- The values of Mask(l), whether it is short or not. -/
def raw (φ : Fns) (a : Signer) (lb : Bytes) (l : ℕ) : ℕ → ℤ := if a.g.ρ.kind = .groups then
  ((((List.range 1849).map (a.values φ l 34 lb)).filter (· < (prime : ℤ)))[·]!) else a.values φ l (640 * a.g.ρ.l ⌈/⌉ 136) lb
theorem raw_of {lb l} (h : (a.mask φ lb l).isSome) : a.mask φ lb l = some (raw φ a lb l) := by
  unfold Signer.mask raw at *
  dsimp only at *
  split_ifs at * <;> first | rfl | cases h
theorem raw_range (lb l p) : |raw φ a lb l p| ≤ 2 ^ 20 := by
  have (n k : ℕ) : |a.values φ l n lb k| ≤ 2 ^ 20 := by
    have := unpacked_range 20 ((List.range n).flatMap (φ.block (a.pair l) 18 · lb)) k
    rw [Signer.values, abs_le]; omega
  unfold raw
  split
  · dsimp only
    generalize e : List.filter _ _ = v
    by_cases c : p < v.length
    · obtain ⟨k, -, ek⟩ := List.mem_map.1 (List.mem_of_mem_filter (e ▸ get_mem c))
      rw [e] at ek
      rw [← ek]; exact this _ _
    · rw [getElem!_neg v p c]; decide
  · exact this _ _
theorem add_masks_spec (C : Laws φ) (hs : IsSigner sx a) (nf : a.g.ρ.kind ≠ .fixed) (set : U64)
    (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) (lb) (z : Slice Poly) {Z} (hz : Wraps a.g.ρ.l z.val Z) :
    respond.add_masks sx set lb z ⦃ b r => (b.1 = true ↔ ∀ l ∈ a.others set.val, (a.mask φ (bytes lb.val) l).isSome) ∧
      (a.others set.val).length ≤ 16 ∧ Wraps a.g.ρ.l r.val fun p => Z p +
        ((a.others set.val).map fun l => if a.i < l then raw φ a (bytes lb.val) l p else -raw φ a (bytes lb.val) l p).sum ⦄ := by
  have := hs.group.row.sizes.k
  unfold respond.add_masks
  have zN := hs.group.row.sizes.N
  obtain ⟨p1, p2, p3⟩ := hs.party
  refine spec_bind (others_spec hs set hq) fun v ⟨v1, v2, v3⟩ => spec_bind (one_spec hs.group.row sx.i (by omega)) fun o _ => ?_
  rw [← v1]
  refine spec_bind (Pₘ := fun r : Slice Poly × Bool × U64 => (r.2.1 = true ↔ ∀ l ∈ nats v.val, (a.mask φ (bytes lb.val) l).isSome) ∧
    Wraps a.g.ρ.l r.1.val fun p => Z p + ((nats v.val).map fun l =>
      if a.i < l then raw φ a (bytes lb.val) l p else -raw φ a (bytes lb.val) l p).sum) ?_
    fun ⟨r, w, m⟩ h => (spec_ok _).2 ⟨h.1, by rwa [nats_length], h.2⟩
  unfold respond.add_masks_loop
  refine index_loop _ (fun k (r : Slice Poly × Bool × U64) => (r.2.1 = true ↔ ∀ l ∈ (nats v.val).take k, (a.mask φ (bytes lb.val) l).isSome) ∧
    Wraps a.g.ρ.l r.1.val fun p => Z p + (((nats v.val).take k).map fun l =>
      if a.i < l then raw φ a (bytes lb.val) l p else -raw φ a (bytes lb.val) l p).sum) _ _ _ _ (by simp) ⟨by simp, by simpa using hz⟩ ?_ ?_
  · rintro k it it' ⟨r, whole, met⟩ hk e ⟨a1, a2⟩
    dsimp only at a1 a2
    have hk : k.val < v.val.length := by simpa using hk
    have hk' : k.val < (nats v.val).length := by rwa [nats_length]
    have key := hs.pair nf _ (v3 _ hk).1 (v3 _ hk).2.1 (v3 _ hk).2.2
    have c (l : U16) : (decide (sx.i < l) = true) ↔ a.i < l.val := by rw [decide_eq_true_iff, ← hs.party.1]; rfl
    unfold respond.add_masks_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index v k hk) fun l hl => ?_
    have last := one_spec (sx := ⟨sx.g, sx.i, sx.secret⟩) hs.group.row l (by have := v3 _ hk; rw [hl]; omega)
    simp only [bind_tc_ok, kind_groups hs.group.row, decide_eq_true_eq, map_take _ _ hk', List.sum_append, List.sum_singleton]
    rw [take_succ_get _ _ hk', List.forall_mem_append, ← a1, nats_at, List.forall_mem_singleton]
    split <;> rename_i d
    · simp only [bind_assoc]
      refine spec_bind (mask_blocks_spec _) fun n hn => spec_bind (hl ▸ key) fun w hw => ?_
      refine spec_bind (add_prime_mask_spec C n hn w lb _ r (by omega) a2) ?_
      rintro ⟨b, r'⟩ ⟨g1, g2⟩
      simp only [uncurry_apply_pair, bind_tc_ok]
      refine spec_bind last fun _ _ => ?_
      simp only [lift, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_, g2.congr fun p _ => ?_⟩
      · rw [Bool.and_eq_true, g1, Signer.mask, if_pos d, hw, hl]
        exact and_congr_right fun _ => Option.isSome_ite.symm
      · simp only [raw, if_pos d, Signer.values, c, hw, hl, add_assoc]
    · simp only [bind_assoc]
      refine spec_bind (hl ▸ key) fun w hw => spec_bind (add_mask_spec C w lb _ r (by omega) a2) fun r' g2 => ?_
      simp only [uncurry_apply_pair, bind_tc_ok]
      refine spec_bind last fun _ _ => ?_
      simp only [lift, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_, g2.congr fun p _ => ?_⟩
      · rw [Signer.mask, if_neg d]; simp
      · simp only [raw, if_neg d, Signer.values, c, hw, hl, add_assoc]
  · rintro it it' ⟨r, whole, met⟩ e ⟨a1, a2⟩
    unfold respond.add_masks_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a1 a2
    exact (spec_ok _).2 ⟨_, rfl, a1, a2⟩
end Refine.RimeEarned.Resp
