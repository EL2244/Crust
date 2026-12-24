import Refine.SeedEngine.Proof.Terms.Form.Loops
import Refine.SeedEngine.Proof.Terms.Products
import Refine.SeedEngine.Proof.Dot.Pick
/-! # Sums of bits -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Terms
variable {P : Plan} {x u : ℕ → Vec}

/-- The vectors l hold x for all wires, with n planes for bits. -/
def Wires (P : Plan) (n : ℕ) (l : List store.Data) (x : ℕ → Vec) : Prop := l.length = P.nodes.val.length ∧
  ∀ w (h : w < l.length), IsVec (deg P) n (node P w).ring (node P w).count.val l[w] (x w)

/-- The rules that forming wire w reads. -/
structure Near (P : Plan) (w : ℕ) : Prop where
  terms : Valid P.terms
  rules : NodeOk P w
  counts : ∀ a < P.nodes.val.length, (node P a).count.val < cap
theorem near (h : Framed P) {w} (hw : w < P.nodes.val.length) : Near P w := ⟨h.terms, h.nodes _ hw, fun a ha => (h.nodes a ha).2.2.1⟩
theorem Near.degree {w} (h : Near P w) : Degree (deg P) := (degree_of h.terms).1

theorem at_eq {T : Type} (s : Slice T) (i : Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h); exact e
theorem node_read {w : Usize} (h : w.val < P.nodes.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Node) P.nodes w = ok (node P w.val) := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec P.nodes w h)
  rw [← node_eq h, ← e]; simp
theorem wire_words {n} {of : Slice store.Data} (h : Wires P n of.val x) (a : Usize) {w} (hw : w < P.nodes.val.length) (f : Feeds P w a.val)
    (t : (x a.val).There) : ∃ l y, Slice.index_usize of a = ok (.Words l) ∧ x a.val = .k y ∧ Planes (deg P) n (node P a.val).count.val l.val y := by
  have hl : a.val < of.val.length := by have := h.1; have := f.1; omega
  obtain ⟨l, y, e1, e2, e3⟩ := bits_of (f.2.1 ▸ h.2 a.val hl) t
  exact ⟨l, y, e1 ▸ at_eq of a hl, e2, e3⟩
theorem public_words {c} {of : Slice store.Data} (h : Shows P of.val u) (a : Usize) (f : IsShown P a.val .Bit c)
    (t : (u a.val).There) : ∃ l y, Slice.index_usize of a = ok (.Words l) ∧ u a.val = .k y ∧ Planes (deg P) 1 c l.val y := by
  have hl : a.val < of.val.length := by have := h.1; have := f.1; omega
  have v := h.2 a.val hl
  replace v := v.isVec f.2.2.2
  rw [f.2.1, f.2.2.1] at v
  obtain ⟨l, y, e1, e2, e3⟩ := bits_of v t
  exact ⟨l, y, e1 ▸ at_eq of a hl, e2, e3⟩
theorem copy_eq (l : alloc.vec.Vec U64) : alloc.slice.Slice.to_vec core.clone.CloneU64 l.deref ⦃ r => r.val = l.val ⦄ := by
  simpa using toVec_spec core.clone.CloneU64 (fun _ => rfl) l.deref
theorem deref_mut_eq {T : Type} (v : alloc.vec.Vec T) : ∃ s back, alloc.vec.Vec.deref_mut v = (s, back) ∧ s.val = v.val ∧
    ∀ y, (back y).val = y.val := ⟨_, _, rfl, by simp [alloc.vec.Vec.val], by simp [alloc.vec.Vec.val]⟩
theorem zip_swap (a b c : List K) : List.zipWith (· + ·) (List.zipWith (· + ·) a b) c = List.zipWith (· + ·) (List.zipWith (· + ·) a c) b :=
  List.ext_getElem (by simp; omega) fun _ _ _ => by simp; ring
theorem zip_zero {c} {a : List K} (h : a.length = c) : List.zipWith (· + ·) a (List.replicate c 0) = a :=
  List.ext_getElem (by simp [h]) fun _ _ _ => by simp

/-- The further parts of a sum. -/
theorem sum_spec {n c w} (of : Slice store.Data) (parts : alloc.vec.Vec Wire) (out : alloc.vec.Vec U64) (z y : List K) (h : Wires P n of.val x)
    (hw : w < P.nodes.val.length) (hp : ∀ a ∈ parts.val, Feeds P w a.val ∧ (node P a.val).count.val = c ∧ (x a.val).There)
    (h1 : 1 ≤ parts.val.length) (ho : Planes (deg P) n c out.val y)
    (hy : (parts.val.take 1).foldl (fun (sum : Vec) a => sum.add (x a.val)) (.k z) = .k (List.zipWith (· + ·) y z)) :
    terms.linear_loop1 ⟨1#usize, parts.len⟩ of parts out ⦃ r => ∃ y, Planes (deg P) n c r.val y ∧
      parts.val.foldl (fun (sum : Vec) a => sum.add (x a.val)) (.k z) = .k (List.zipWith (· + ·) y z) ⦄ := by
  unfold terms.linear_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => ∃ y, Planes (deg P) n c r.val y ∧
    (parts.val.take k).foldl (fun (sum : Vec) a => sum.add (x a.val)) (.k z) = .k (List.zipWith (· + ·) y z)) _ _ _ out (by simpa) ⟨y, ho, hy⟩ ?_ ?_
  · rintro i it it' s hi e ⟨y, p, q⟩
    have hi : i.val < parts.val.length := by simpa using hi
    obtain ⟨s1, back, e1, e2, e3⟩ := deref_mut_eq s
    simp only [terms.linear_loop1.body, e, bind_tc_ok, lift, e1]
    step as ⟨a, ha⟩
    obtain ⟨f, hc, t⟩ := hp a (ha ▸ List.getElem_mem _)
    obtain ⟨l, y', g1, g2, g3⟩ := wire_words h a hw f t
    simp only [g1, bind_tc_ok, store.Data.words]
    rw [hc] at g3
    refine spec_bind (xor_into_spec _ _ (by rw [e2, deref_val, g3.1, p.1])) fun r ⟨g4, g5⟩ => ?_
    rw [e2] at g4 g5
    refine spec_ok _ |>.2 ⟨_, rfl, _, e3 r ▸ planes_xor p g3 g4 (by simpa using g5), ?_⟩
    rw [List.take_add_one, List.foldl_append, q, List.getElem?_eq_getElem hi, ← ha, zip_swap]
    simp [g2, Vec.add]
  · rintro it it' s e ⟨y, p, q⟩
    simp only [terms.linear_loop1.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, y, p, by simpa using q⟩

/-- Runs of lanes, joined. -/
theorem concat_spec (W : Words64) {c w} (hP : Near P w) (of : Slice store.Data) (parts : alloc.vec.Vec (Wire × Usize × Usize)) (n k : Usize)
    (out : alloc.vec.Vec U64) (h : Wires P n.val of.val x) (hw : w < P.nodes.val.length) (hk : k.val = (c + 63) / 64) (hc : c < cap)
    (hs : (parts.val.map (·.2.2.val)).sum = c)
    (hp : ∀ a ∈ parts.val, Feeds P w a.1.val ∧ a.2.1.val + a.2.2.val ≤ (node P a.1.val).count.val ∧ (x a.1.val).There)
    (ho : out.val = List.replicate (n.val * k.val) 0#u64) :
    terms.linear_loop3 ⟨0#usize, parts.len⟩ P.nodes of n k parts out 0#usize ⦃ r => Planes (deg P) n.val c r.val
      (parts.val.flatMap fun a => ((x a.1.val).ks.drop a.2.1.val).take a.2.2.val) ⦄ := by
  unfold terms.linear_loop3
  have M := umax W
  rw [cap_eq] at hc
  refine index_loop _ (fun j (r : alloc.vec.Vec U64 × Usize) => r.2.val = ((parts.val.take j).map (·.2.2.val)).sum ∧ r.1.val.length = n.val * k.val ∧
    (∀ e < n.val, ∀ i, r.2.val ≤ i → i < 64 * k.val → bit r.1.val (64 * (e * k.val) + i) = false) ∧
    ((parts.val.take j).flatMap fun a => ((x a.1.val).ks.drop a.2.1.val).take a.2.2.val) = (List.range r.2.val).map (pt (deg P) n.val k.val r.1.val))
    _ _ _ (out, 0#usize) (by simp) ⟨by simp, by simp [ho], fun _ _ _ _ _ => ho ▸ bit_zeros .., by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, to'⟩ hi e ⟨p1, p2, p3, p4⟩
    dsimp only at p1 p2 p3 p4
    have hi : i.val < parts.val.length := by simpa using hi
    simp only [terms.linear_loop3.body, e, bind_tc_ok]
    step as ⟨a, from', len, ha⟩
    obtain ⟨f, hb, t⟩ := hp (a, from', len) (ha ▸ List.getElem_mem _)
    dsimp only at f hb t
    obtain ⟨l, y, g1, g2, g3⟩ := wire_words h a hw f t
    have ha' : a.val < P.nodes.val.length := f.1.trans hw
    have ca := hP.counts _ ha'
    rw [cap_eq] at ca
    have next : ((parts.val.take (i.val + 1)).map (·.2.2.val)).sum = to'.val + len.val := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, ← ha, p1]; simp
    have room : to'.val + len.val ≤ c := by
      rw [← next, ← hs]; exact ((List.take_sublist ..).map _).sum_le_sum (by simp)
    simp only [g1, bind_tc_ok, store.Data.words]
    step as ⟨nd, hn⟩
    rw [hn, node_eq ha']
    step as ⟨st, hst⟩
    have hst : st.val = ((node P a.val).count.val + 63) / 64 := by rw [hst]; rfl
    refine spec_bind (concat_run_spec W n k to' from' len st s l.deref (by omega) (by omega) p2 (by rw [deref_val, g3.1, hst]) (by omega) (by omega)
      fun e he j hj => p3 e he _ (by omega) (by omega)) fun r ⟨q1, q2⟩ => ?_
    step as ⟨to2, h2⟩
    refine ⟨_, rfl, by rw [next]; exact h2, q1, fun e he j h3 h4 => ?_, ?_⟩
    · dsimp only at h3 ⊢
      rw [q2 e he j h4, if_neg (by omega), p3 e he j (by omega) h4]
    · dsimp only
      rw [List.take_add_one, List.getElem?_eq_getElem hi, ← ha, List.flatMap_append, p4, h2, List.range_add, List.map_append]
      congr 1
      · refine List.map_congr_left fun j hj => Finset.sum_congr rfl fun e he => ?_
        have := List.mem_range.1 hj
        rw [q2 e (Finset.mem_range.1 he) j (by omega), if_neg (by omega)]
      · simp only [Option.toList_some, List.flatMap_singleton, g2, Vec.ks, g3.eq]
        refine List.ext_getElem (by simp; omega) fun j h5 h6 => ?_
        have : j < len.val := by simpa using h6
        simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [q2 e (Finset.mem_range.1 he) _ (by omega), if_pos (by omega), deref_val, hst, Nat.add_sub_cancel_left]
  · rintro it it' ⟨s, to'⟩ e ⟨p1, p2, p3, p4⟩
    simp only [terms.linear_loop3.body, e, bind_tc_ok]
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.take_length, hs] at p1 p4
    rw [hk] at p2 p3 p4
    exact spec_ok _ |>.2 ⟨_, rfl, p2, fun e he i h1 h2 => p3 e he i (p1 ▸ h1) h2, by rw [p4, p1]; rfl⟩

theorem bit_set {l : List U64} {a : ℕ} (h : a < l.length) (v : U64) (j : ℕ) :
    bit (l.set a v) j = if j / 64 = a then v.val.testBit (j % 64) else bit l j := by
  rw [bit_eq, bit_eq]
  split
  · subst_vars; simp [h]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
/-- The low bits of one plane. -/
theorem low_plane (W : Words64) (count k c : Usize) {n : ℕ} (out : alloc.vec.Vec U64) (v : Slice U64) (hc : c.val < n) (h8 : n ≤ 8)
    (hk : k.val = (count.val + 63) / 64) (small : count.val < cap) (lo : out.val.length = n * k.val) (lv : v.val.length = n * count.val) :
    terms.linear_loop0_loop0 ⟨0#usize, count⟩ count k out v c ⦃ r => r.val.length = n * k.val ∧ ∀ j, bit r.val j = (bit out.val j ||
      decide (64 * (c.val * k.val) ≤ j ∧ j < 64 * (c.val * k.val) + count.val) &&
        (nats v.val)[c.val * count.val + (j - 64 * (c.val * k.val))]!.testBit 0) ⦄ := by
  have M := umax W
  rw [cap_eq] at small
  have b1 := plane_le (w := k.val) hc
  have b2 := plane_le (w := count.val) hc
  have b3 : n * k.val ≤ 8 * k.val := Nat.mul_le_mul_right _ h8
  have b4 : n * count.val ≤ 8 * count.val := Nat.mul_le_mul_right _ h8
  unfold terms.linear_loop0_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec U64) => r.val.length = n * k.val ∧ ∀ j, bit r.val j = (bit out.val j ||
      decide (64 * (c.val * k.val) ≤ j ∧ j < 64 * (c.val * k.val) + i) &&
        (nats v.val)[c.val * count.val + (j - 64 * (c.val * k.val))]!.testBit 0)) _ _ _ out (by simp)
    ⟨lo, fun j => by rw [decide_eq_false (by simp), Bool.false_and, Bool.or_false]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, p⟩
    simp only [terms.linear_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (Residue.slice_at_spec v i2 (by omega)) fun i3 e3 => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have lt : i5.val < 64 := by omega
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨a, back, ea, eb⟩
    step as ⟨z, ez⟩
    have odd : i4.val = ((nats v.val)[c.val * count.val + i.val]!.testBit 0).toNat := by
      rw [e4, UScalar.val_and, Residue.nats_get, ← e1, ← e2, ← e3, Nat.toNat_testBit]; simp [Nat.and_one_is_mod]
    have e6 : i6.val = i4.val * 2 ^ i5.val := by
      have : 2 ^ i5.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : i4.val ≤ 1 := odd ▸ Bool.toNat_le _
      rw [e6, Nat.shiftLeft_eq, U64.size_eq, Nat.mod_eq_of_lt (by nlinarith)]
    refine ⟨_, rfl, by simp [eb, l], fun j => ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    rw [bit_set (by omega)]
    have old : j / 64 = i9.val → a.val.testBit (j % 64) = bit s.val j := fun q => by rw [bit_eq, q, ea, getElem!_pos]
    by_cases q : j = 64 * (c.val * k.val) + i.val
    · rw [if_pos (by omega), ez, UScalar.val_or, Nat.testBit_or, old (by omega), p, e6, Nat.testBit_mul_two_pow, odd,
        decide_eq_false (p := _ ∧ _) (by omega), decide_eq_true (p := _ ∧ _) (by omega), decide_eq_true (by omega),
        show j % 64 - i5.val = 0 by omega, show j - 64 * (c.val * k.val) = i.val by omega]
      cases (nats v.val)[c.val * count.val + i.val]!.testBit 0 <;> simp
    · rw [show decide (64 * (c.val * k.val) ≤ j ∧ j < 64 * (c.val * k.val) + (i.val + 1)) =
        decide (64 * (c.val * k.val) ≤ j ∧ j < 64 * (c.val * k.val) + i.val) from decide_eq_decide.2 (by omega), ← p]
      split
      · have : (i4.val * 2 ^ i5.val).testBit (j % 64) = false := by
          rw [Nat.testBit_mul_two_pow]
          by_cases u : i5.val ≤ j % 64
          · rw [Nat.testBit_lt_two_pow ((odd ▸ Bool.toNat_lt _ : i4.val < 2).trans_le
              (Nat.pow_le_pow_right (n := 2) (i := 1) (by norm_num) (by omega))), Bool.and_false]
          · rw [decide_eq_false u, Bool.false_and]
        rw [ez, UScalar.val_or, Nat.testBit_or, old ‹_›, e6, this, Bool.or_false]
      · rfl
  · rintro it it' s e h
    simp only [terms.linear_loop0_loop0.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩
theorem cast_bit (a : ℕ) : (a : K) = bitK (a.testBit 0) := by
  conv_lhs => rw [← Nat.mod_add_div a 2]
  rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : K) = 0 from CharTwo.two_eq_zero, zero_mul, add_zero, bitK, Nat.toNat_testBit]; simp
/-- The low bits of points modulo 2^h. -/
theorem low_spec (W : Words64) {m h : ℕ} (hm : Degree m) (h1 : 1 ≤ h) (count k n : Usize) (out : alloc.vec.Vec U64) (v : Slice U64) (h8 : n.val ≤ 8)
    (hk : k.val = (count.val + 63) / 64) (small : count.val < cap) (ho : out.val = List.replicate (n.val * k.val) 0#u64)
    (lv : v.val.length = n.val * count.val) : terms.linear_loop0 ⟨0#usize, n⟩ count k out v ⦃ r =>
      Planes m n.val count.val r.val ((pointsZ m h n.val count.val v.val).map (readAt gen)) ⦄ := by
  unfold terms.linear_loop0
  refine index_loop _ (fun c (r : alloc.vec.Vec U64) => r.val.length = n.val * k.val ∧ ∀ e < n.val, ∀ i < 64 * k.val,
    bit r.val (64 * (e * k.val) + i) = (decide (e < c ∧ i < count.val) && (nats v.val)[e * count.val + i]!.testBit 0)) _ _ _ out (by simp)
    ⟨by simp [ho], fun e _ i _ => by rw [ho, bit_zeros]; simp⟩ ?_ ?_
  · rintro c it it' s hc e ⟨l, p⟩
    simp only [terms.linear_loop0.body, e, bind_tc_ok]
    refine spec_bind (low_plane W count k c s v hc h8 hk small l lv) fun r ⟨q1, q2⟩ => spec_ok _ |>.2 ⟨_, rfl, q1, fun d hd i hi => ?_⟩
    rw [q2, p d hd i hi]
    rcases lt_trichotomy d c.val with u | rfl | u
    · have := plane_le (w := k.val) u
      rw [decide_eq_false (p := _ ≤ _ ∧ _) (by omega), Bool.false_and, Bool.or_false]
      exact congrArg (· && _) (decide_eq_decide.2 (by omega))
    · rw [decide_eq_false (p := _ < _ ∧ _) (by omega), Bool.false_and, Bool.false_or, Nat.add_sub_cancel_left]
      exact congrArg (· && _) (decide_eq_decide.2 (by omega))
    · have := plane_le (w := k.val) u
      rw [decide_eq_false (p := _ ≤ _ ∧ _) (by omega), decide_eq_false (p := _ < _ ∧ _) (by omega), decide_eq_false (p := _ < _ ∧ _) (by omega)]
      simp
  · rintro it it' s e ⟨l, p⟩
    simp only [terms.linear_loop0.body, e, bind_tc_ok]
    rw [hk] at l p
    refine spec_ok _ |>.2 ⟨_, rfl, l, fun d hd i a b => by rw [p d hd i b, decide_eq_false (by omega), Bool.false_and], ?_⟩
    rw [pointsZ, List.map_map]
    refine List.map_congr_left fun i hi => (readAt_low hm h1 _ _).trans (Finset.sum_congr rfl fun d hd => ?_)
    have := List.mem_range.1 hi
    rw [p d (Finset.mem_range.1 hd) i (by omega), decide_eq_true ⟨Finset.mem_range.1 hd, this⟩, Bool.true_and, cast_bit]

theorem linear_spec (W : Words64) (of publics : Slice store.Data) (w n : Usize) (hP : Near P w.val) (hw : w.val < P.nodes.val.length)
    (h : Wires P n.val of.val x) (hu : Shows P publics.val u) (h1 : 1 ≤ n.val) (h8 : n.val ≤ 8) (hl : Local (node P w.val).op)
    (hs : ∀ U, (node P w.val).op ≠ .OfSet U) (t1 : ∀ a ∈ operands (node P w.val).op, (x a).There)
    (t2 : ∀ p ∈ coefficients (node P w.val).op, (u p).There) :
    terms.linear P of publics w n ⦃ r => IsVec (deg P) n.val (node P w.val).ring (node P w.val).count.val (.Words r) (linear (node P w.val) x u) ⦄ := by
  have M := umax W
  obtain ⟨-, -, hc, -, ok⟩ := hP.rules
  have at' := node_read hw
  unfold terms.linear
  simp only [at', bind_tc_ok]
  step as ⟨k, hk⟩
  have hk : k.val = ((node P w.val).count.val + 63) / 64 := by rw [hk]; rfl
  have small : n.val * k.val ≤ 8 * 2 ^ 32 := Nat.mul_le_mul h8 (by rw [cap_eq] at hc; omega)
  unfold linear
  generalize hop : (node P w.val).op = op at *
  cases op with
  | Xor a b =>
    obtain ⟨hr, ⟨fa, ca⟩, fb, cb⟩ := ok
    obtain ⟨l, y, g1, g2, g3⟩ := wire_words h a hw fa (t1 _ (by simp [operands]))
    obtain ⟨l', y', g4, g5, g6⟩ := wire_words h b hw fb (t1 _ (by simp [operands]))
    rw [ca] at g3; rw [cb] at g6
    simp only [g1, g4, bind_tc_ok, store.Data.words]
    refine spec_bind (copy_eq l) fun out ho => ?_
    obtain ⟨s1, back, e1, e2, e3⟩ := deref_mut_eq out
    simp only [lift, e1, bind_tc_ok]
    refine spec_bind (xor_into_spec _ _ (by rw [e2, ho, deref_val, g3.1, g6.1])) fun r ⟨g7, g8⟩ => ?_
    rw [e2, ho] at g7 g8
    rw [spec_ok, g2, g5]
    exact ⟨hr, e3 r ▸ planes_xor g3 g6 g7 (by simpa using g8)⟩
  | Not a =>
    obtain ⟨hr, fa, ca⟩ := ok
    obtain ⟨l, y, g1, g2, g3⟩ := wire_words h a hw fa (t1 _ (by simp [operands]))
    rw [ca] at g3
    simp only [g1, bind_tc_ok, store.Data.words]
    refine spec_bind (copy_eq l) fun out ho => ?_
    obtain ⟨s1, back, e1, e2, e3⟩ := deref_mut_eq out
    simp only [lift, e1, bind_tc_ok]
    refine spec_bind (flip_all_spec _ _ (by rw [e2, ho, g3.1]; exact Nat.le_mul_of_pos_left _ h1)) fun r ⟨g7, g8⟩ => ?_
    rw [e2, ho] at g7 g8
    rw [spec_ok, g2]
    exact ⟨hr, e3 r ▸ planes_not g3 h1 g7 g8⟩
  | And a p =>
    obtain ⟨hr, ⟨fa, ca⟩, fp, -⟩ := ok
    obtain ⟨l, y, g1, g2, g3⟩ := wire_words h a hw fa (t1 _ (by simp [operands]))
    obtain ⟨l', y', g4, g5, g6⟩ := public_words hu p fp (t2 _ (by simp [coefficients]))
    rw [ca] at g3
    simp only [g1, g4, bind_tc_ok, store.Data.words]
    refine spec_bind (copy_eq l) fun out ho => ?_
    refine spec_mono (and_spec n k out _ (by rw [ho, g3.1, hk]) (by rw [deref_val, g6.1, hk, one_mul])) fun r ⟨g7, g8⟩ => ?_
    rw [ho, hk, deref_val] at g8
    rw [g2, g5]
    exact ⟨hr, planes_and g3 g6 (by rw [g7, g3.1, hk]) g8⟩
  | Flip a p =>
    obtain ⟨hr, ⟨fa, ca⟩, fp, -⟩ := ok
    obtain ⟨l, y, g1, g2, g3⟩ := wire_words h a hw fa (t1 _ (by simp [operands]))
    obtain ⟨l', y', g4, g5, g6⟩ := public_words hu p fp (t2 _ (by simp [coefficients]))
    rw [ca] at g3
    simp only [g1, g4, bind_tc_ok, store.Data.words]
    refine spec_bind (copy_eq l) fun out ho => ?_
    obtain ⟨s1, back, e1, e2, e3⟩ := deref_mut_eq out
    simp only [lift, e1, bind_tc_ok]
    refine spec_bind (xor_into_spec _ _ (by rw [e2, ho, deref_val, g3.1, g6.1]; exact Nat.mul_le_mul_right _ h1)) fun r ⟨g7, g8⟩ => ?_
    rw [e2, ho] at g7 g8
    rw [spec_ok, g2, g5]
    exact ⟨hr, e3 r ▸ planes_flip g3 g6 h1 g7 (by simpa using g8)⟩
  | Sum parts one =>
    obtain ⟨hr, ne, hp⟩ := ok
    have h0 : 0 < parts.val.length := List.length_pos_iff.2 ne
    have hp' : ∀ a ∈ parts.val, Feeds P w.val a.val ∧ (node P a.val).count.val = (node P w.val).count.val ∧ (x a.val).There :=
      fun a ha => ⟨(hp a ha).1, by rw [(hp a ha).2], t1 _ (List.mem_map_of_mem ha)⟩
    dsimp only
    step as ⟨a, ha⟩
    obtain ⟨fa, ca, t⟩ := hp' a (ha ▸ List.getElem_mem _)
    obtain ⟨l, y, g1, g2, g3⟩ := wire_words h a hw fa t
    rw [ca] at g3
    simp only [g1, bind_tc_ok, store.Data.words]
    refine spec_bind (copy_eq l) fun out ho => ?_
    refine spec_bind (sum_spec of parts out (List.replicate (node P w.val).count.val (bitK one)) y h hw hp' h0 (ho ▸ g3) ?_) fun r ⟨z, g4, g5⟩ => ?_
    · rw [List.take_add_one, List.getElem?_eq_getElem h0]
      have : parts.val[0] = a := ha.symm
      simp [this, g2, Vec.add, List.zipWith_comm_of_comm (f := (· + · : K → K → K)) add_comm (l := y)]
    rw [g5]
    cases one
    · rw [if_neg (by simp), spec_ok, bitK_false, zip_zero g4.length]
      exact ⟨hr, g4⟩
    · obtain ⟨s1, back, e1, e2, e3⟩ := deref_mut_eq r
      simp only [lift, e1, bind_tc_ok, if_true]
      refine spec_bind (flip_all_spec _ _ (by rw [e2, g4.1]; exact Nat.le_mul_of_pos_left _ h1)) fun r ⟨g7, g8⟩ => ?_
      rw [e2] at g7 g8
      rw [spec_ok, bitK_true]
      exact ⟨hr, e3 r ▸ planes_not g4 h1 g7 g8⟩
  | Concat parts =>
    obtain ⟨hr, sum, hp⟩ := ok
    dsimp only
    step as ⟨i, hi⟩
    refine spec_bind (fromElem_spec core.clone.CloneU64 0#u64 rfl i) fun out ho => ?_
    exact spec_mono (concat_spec W hP of parts n k out h hw hk hc sum
      (fun a ha => ⟨(hp a ha).1, (hp a ha).2, t1 _ (List.mem_map_of_mem (f := (·.1.val)) ha)⟩) (hi ▸ ho)) fun r g => ⟨hr, g⟩
  | Zero =>
    dsimp only
    step as ⟨i, hi⟩
    refine spec_mono (fromElem_spec core.clone.CloneU64 0#u64 rfl i) fun out ho => ⟨ok, ?_⟩
    rw [ho, hi, hk]; exact planes_zero
  | OfSet U => exact absurd rfl (hs U)
  | Low a =>
    obtain ⟨hr, lt, ⟨b, hb⟩, ca, -⟩ := ok
    have la : a.val < of.val.length := by have := h.1; omega
    obtain ⟨l, b', g1, g2, ⟨b1, b2, -⟩, g3, -⟩ := IsVec.z (hb ▸ h.2 a.val la) (t1 _ (by simp [operands]))
    rw [ca] at g2 g3
    dsimp only
    step as ⟨i, hi⟩
    refine spec_bind (fromElem_spec core.clone.CloneU64 0#u64 rfl i) fun out ho => ?_
    simp only [at_eq of a la, g1, bind_tc_ok, store.Data.wide]
    refine spec_mono (low_spec W hP.degree (b1.trans b2) _ k n out l.deref h8 hk hc (hi ▸ ho) (by rwa [deref_val])) fun r g => ⟨hr, ?_⟩
    rw [g2]
    rwa [deref_val] at g
  | Drawn | Second | Given | Shown => exact hl.elim
  | Pick l p =>
    obtain ⟨hr, -, hp, picks, cp, -, fd, sum⟩ := ok
    have lp : p.val < publics.val.length := hu.1 ▸ hp
    obtain ⟨v, e1, e2, e3⟩ := (hu.2 p.val lp).picks picks (t2 _ (by simp [coefficients]))
    have wires : ∀ a ∈ l.val, a.val < P.nodes.val.length ∧ ∃ z, of.val[a.val]? = some (.Words z) ∧
        Planes (deg P) n.val (node P a.val).count.val z.val (x a.val).ks := fun a ha => by
      have f := fd a ha
      have la : a.val < of.val.length := by have := h.1; have := f.1; omega
      obtain ⟨z, e, -, q⟩ := IsVec.bit (f.2.1 ▸ h.2 a.val la) (t1 _ (List.mem_map_of_mem ha))
      exact ⟨f.1.trans hw, z, by rw [List.getElem?_eq_getElem la, e], q⟩
    simp only [at_eq publics p lp, e1, bind_tc_ok, store.Data.residues]
    refine spec_mono (Dots.picksLanes_holds W P of l.deref v.deref n (deg P) (fun a => (x a).ks) h1 h8 (by rw [deref_val, e2, cp]; exact hc) ?_
      (by rw [deref_val]; exact wires)) fun r g => ⟨hr, ?_⟩
    · rw [deref_val, List.length_flatMap]
      refine lt_of_le_of_lt (List.sum_le_sum fun a ha => ?_) sum
      obtain ⟨-, z, -, q⟩ := wires a ha
      rw [q.length]; omega
    · rw [deref_val, deref_val, e2, cp] at g
      rw [e3]
      simpa only [nats, List.map_map, Function.comp_def] using g

end Terms
end Refine.SeedEngine.Batch.Proof
