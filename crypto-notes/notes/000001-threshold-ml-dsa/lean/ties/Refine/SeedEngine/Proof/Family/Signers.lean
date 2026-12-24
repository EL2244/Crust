import Refine.SeedEngine.Proof.Family.Covered
import Refine.SeedEngine.Proof.Family.Ranks
/-! # The code of the family for signers -/
noncomputable section
namespace Refine.SeedEngine.Proof.Kin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical SeedEngine.Kin

theorem pred_bit {x a : ℕ} (ha : x.testBit a = true) (hl : ∀ j < a, x.testBit j = false) (j : ℕ) :
    (x - 1).testBit j = if j < a then true else if j = a then false else x.testBit j := by
  have m : x % 2 ^ (a + 1) = 2 ^ a := bits_ext fun i => by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra c
      simp [hl i (by omega)] at h2
    · rintro rfl
      exact ⟨by omega, ha⟩
  have e := Nat.div_add_mod x (2 ^ (a + 1))
  have p : 0 < 2 ^ a := by positivity
  have q : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
  have e1 : x - 1 = 2 ^ (a + 1) * (x / 2 ^ (a + 1)) + (2 ^ a - 1) := by omega
  rw [e1, Nat.testBit_two_pow_mul_add _ (by omega)]
  by_cases c : j < a + 1
  · rw [if_pos c, Nat.testBit_two_pow_sub_one]
    split_ifs
    · simpa
    · simp; omega
    · omega
  · rw [if_neg c, if_neg (by omega), if_neg (by omega), Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem lowest_spec (x : U32) (c : Usize) : family.lowest x c ⦃ r => r.val = lowest 32 c.val x.val.testBit ⦄ := by
  set L := (List.range 32).filter x.val.testBit with hL
  have sorted : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  unfold family.lowest family.lowest_loop
  refine index_loop _ (fun k (s : U32 × U32) => (∀ j, s.1.val.testBit j = true ↔ j ∈ L.drop k) ∧
    ∀ j, s.2.val.testBit j = true ↔ j ∈ L.take k) _ _ _ _ (by simp) ⟨fun j => ?_, by simp⟩ ?_ ?_
  · show x.val.testBit j = true ↔ j ∈ L
    rw [hL, List.mem_filter, List.mem_range]
    exact ⟨fun b => ⟨bit_lt (n := 32) x.hBounds b, b⟩, fun b => b.2⟩
  · rintro i it it' ⟨s, o⟩ - e ⟨hs, ho⟩
    dsimp only at hs ho
    simp only [family.lowest_loop.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    dsimp only
    simp only [UScalar.val_and, UScalar.val_or, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true, ho]
    by_cases k : i.val < L.length
    · have d : L.drop i.val = L[i.val] :: L.drop (i.val + 1) := List.drop_eq_getElem_cons k
      have up : ∀ j ∈ L.drop (i.val + 1), L[i.val] < j := (List.pairwise_cons.1 (d ▸ sorted.drop (i := i.val))).1
      have on : s.val.testBit L[i.val] = true := (hs _).2 (d ▸ List.mem_cons_self)
      have a32 := bit_lt s.hBounds on
      have off : ∀ j < L[i.val], s.val.testBit j = false := fun j hj => by
        by_contra b
        rcases List.mem_cons.1 (d ▸ (hs j).1 (by simpa using b)) with b | b
        · omega
        · have := up j b; omega
      have pos : 0 < s.val := Nat.pos_of_ne_zero fun z => by simp [z] at on
      have sb : s.val < 2 ^ 32 := s.hBounds
      have w : (core.num.U32.wrapping_sub s 1#u32).val = s.val - 1 := by
        rw [core.num.U32.wrapping_sub_val_eq]
        simp only [U32.size, U32.numBits, UScalarTy.numBits, UScalar.size]
        norm_num
        omega
      have ey : y.val = 2 ^ 32 - (s.val - 1 + 1) := by rw [hy]; omega
      rw [w, ey, List.take_succ_eq_append_getElem k]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [pred_bit on off, hs, d, List.mem_cons]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · simp [h1] at h2
          · exact h1
        · intro h1
          have := up j h1
          rw [if_neg (by omega), if_neg (by omega)]
          exact ⟨.inr h1, (hs j).2 (d ▸ List.mem_cons_of_mem _ h1)⟩
      · rw [Nat.testBit_two_pow_sub_succ (by omega), pred_bit on off, List.mem_append, List.mem_singleton]
        refine or_congr_right ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
        · by_contra ne
          by_cases c : j < L[i.val]
          · simp [off j c] at h1
          · simp [c, ne, h1] at h2
        · rintro rfl
          simpa [on] using a32
    · have d : L.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp only [hs, d, List.drop_eq_nil_of_le (show L.length ≤ i.val + 1 by omega), List.take_of_length_le (not_lt.1 k),
        List.take_of_length_le (show L.length ≤ i.val + 1 by omega)]
      simp
  · rintro it it' ⟨s, o⟩ e ⟨-, ho⟩
    simp only [family.lowest_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, bits_ext fun j => (ho j).trans (ofMembers_bit _ (low_nodup 32 c.val _) j).symm⟩
theorem lowest_cut {n c x : ℕ} {p : ℕ → Bool} (hn : n ≤ 32) (h : ∀ j < 32, x.testBit j = true ↔ j < n ∧ p j = true) :
    lowest 32 c x.testBit = lowest n c p := by
  have : (List.range 32).filter x.testBit = (List.range n).filter p :=
    (List.pairwise_lt_range.filter _).eq_of_mem_iff (List.pairwise_lt_range.filter _) fun j => by
      simp only [List.mem_filter, List.mem_range]
      exact ⟨fun a => (h j a.1).1 a.2, fun a => ⟨by omega, (h j (by omega)).2 a⟩⟩
  rw [lowest, lowest, this]
theorem not_bit (x : U32) (j : ℕ) : (~~~x).val.testBit j = true ↔ j < 32 ∧ x.val.testBit j = false := by
  have e : (~~~x).val = 2 ^ 32 - (x.val + 1) := by
    have : (~~~x).val = 2 ^ 32 - 1 - x.val := BitVec.toNat_not
    omega
  rw [e, Nat.testBit_two_pow_sub_succ (n := 32) x.hBounds]
  simp
theorem or_grow {A n c : ℕ} {p : ℕ → Bool} (h : ∀ j < n, p j = true → A.testBit j = false) : A ||| lowest n c p = A + lowest n c p :=
  bits_ext fun j => by
    rw [grow_bit h, Nat.testBit_or, Bool.or_eq_true]
    exact or_congr_right (ofMembers_bit _ (low_nodup ..) j)
theorem shl_spec (j : Usize) (h : j.val < 32) : (1#u32 <<< j : Result U32) ⦃ r => r.val = 2 ^ j.val ⦄ := by
  have p : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) h
  step as ⟨i, hi⟩
  rw [hi, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)

theorem image_spec {n S : ℕ} (hn : n ≤ 32) (V : U32) (hV : V.val < 2 ^ n) (map : Slice Usize) (hm : nats map.val = order n S) :
    family.image V map ⦃ r => r.val = unranked n S V.val ⦄ := by
  have lm : map.val.length = n := by rw [← nats_length, hm, order_length]
  unfold family.image family.image_loop
  step with members_spec V as ⟨l, hl⟩
  have mem : ∀ i, i ∈ nats l.val ↔ i < n ∧ V.val.testBit i = true := fun i => by
    rw [hl, List.mem_filter, List.mem_range]
    exact ⟨fun a => ⟨bit_lt hV a.2, a.2⟩, fun a => ⟨by omega, a.2⟩⟩
  refine index_loop _ (fun k (o : U32) => ∀ j, o.val.testBit j = true ↔ ∃ i ∈ (nats l.val).take k, (order n S)[i]! = j) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro i it it' o lt e ho
    have lt : i.val < l.val.length := by simpa using lt
    simp only [family.image_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    have an : a.val < n := ((mem a.val).1 (by rw [ha]; exact List.mem_map_of_mem (List.getElem_mem _))).1
    step as ⟨b, hb⟩
    have eb : b.val = (order n S)[a.val]! := by rw [← hm, hb]; simp [nats, lm, an]
    step with shl_spec b (by have := order_lt (S := S) an; omega) as ⟨c, hc⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, ho, hc, List.take_succ_eq_append_getElem (by simpa using lt), Nat.testBit_two_pow, eb]
    simp [nats, ha, or_and_right, exists_or]
  · intro it it' o e ho
    simp only [family.image_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, bits_ext fun j => ?_⟩
    rw [ho, unranked_bit, List.take_of_length_le (by simp)]
    simp only [mem, and_assoc]

theorem picked_spec (W : Words64) (n t size : Usize) (c : family.Covered) (hn : n.val ≤ 26) (ht : t.val < n.val) (hf : 1 ≤ c.f.val)
    (hs : c.f.val < size.val) (hs' : size.val ≤ 31) (T : Tracks n.val c []) : family.picked (n, t, size) c ⦃ r c' =>
      nats r.val = picked n.val t.val size.val c.f.val ∧ c'.f = c.f ∧ Tracks n.val c' (picked n.val t.val size.val c.f.val) ⦄ := by
  have big := usize_max W
  unfold family.picked
  simp only [uncurry_apply_pair]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun x : Usize => x.val = min (size.val - c.f.val) (n.val - t.val)) ?_ fun m hm => ?_
  · split
    · step as ⟨x, hx⟩; scalar_tac
    · step as ⟨x, hx⟩; scalar_tac
  step as ⟨b', hb'⟩
  step with sets_spec W b' m 0#u32 (by omega) (by omega) (by omega) as ⟨H, hH⟩
  step with sets_spec W t c.f 0#u32 hf (by omega) (by omega) as ⟨A, hA⟩
  rw [hb', hm] at hH
  change _ = sets _ _ 0 at hH hA
  set P := picked n.val t.val size.val c.f.val with hP
  have lP : P.length = A.val.length := by rw [hP, picked, List.length_map, ← hA, nats_length]
  have pos : 0 < H.val.length := by rw [← nats_length, hH]; exact helpers_pos hn
  have few : H.val.length ≤ 2 ^ 26 := by
    rw [← nats_length, hH]; exact (sets_le ..).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have good := (picked_facts (size := size.val) (f := c.f.val) hn ht.le hs.le).1
  unfold family.picked_loop
  refine index_loop _ (fun k (s : family.Covered × alloc.vec.Vec U32) => s.1.f = c.f ∧ Tracks n.val s.1 (P.take k) ∧
    nats s.2.val = P.take k ++ (nats A.val).drop k) _ _ _ _ (by simp) ⟨rfl, by simpa using T, by simp⟩ ?_ ?_
  · rintro i it it' ⟨d, o⟩ lt e ⟨h1, h2, h3⟩
    have lt : i.val < A.val.length := by simpa using lt
    dsimp only at h1 h2 h3
    have lo : o.val.length = A.val.length := by
      have := congrArg List.length h3
      simp only [nats_length, List.length_append, List.length_take, List.length_drop] at this
      omega
    have at' : ∀ h, (o.val[i.val]'h).val = (A.val[i.val]).val := fun h => by
      have := congrArg (·[i.val]?) h3
      simp only [nats] at this
      rw [List.getElem?_append_right (by simp), List.length_take, min_eq_left (by omega)] at this
      simpa [h, lt] using this
    have inA : (A.val[i.val]).val ∈ sets t.val c.f.val 0 := hA ▸ List.mem_map_of_mem (List.getElem_mem _)
    have small := (mem_sets.1 inA).1
    simp only [family.picked_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    have ex : x.val = (A.val[i.val]).val := by rw [hx, at']
    have cx : (UScalar.cast .U64 x).val = x.val := by rw [U32.cast_U64_val_eq]
    have : x.val < 2 ^ 32 := x.hBounds
    step as ⟨x1, h4⟩
    step as ⟨x2, h5⟩
    step as ⟨x3, h6⟩
    have cl : (UScalar.cast .U64 H.len).val = H.val.length := by rw [usize_cast_u64]; simp
    step as ⟨x4, h7⟩
    have l4 : x4.val < H.val.length := by rw [h7, cl]; exact Nat.mod_lt _ pos
    have c4 : (UScalar.cast .Usize x4).val = x4.val := by
      rw [UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt ?_
      simp only [UScalarTy.numBits, show System.Platform.numBits = 64 from W]
      omega
    step as ⟨h, hh⟩
    have inH : h.val ∈ sets (n.val - t.val) (min (size.val - c.f.val) (n.val - t.val)) 0 := by
      rw [← hH, hh]; exact List.mem_map_of_mem (List.getElem_mem _)
    have pf := (pick_facts hn ht.le hs.le inA inH).1.1
    have p26 : 2 ^ n.val ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hn
    step as ⟨u, hu⟩
    have eu : u.val = 2 ^ t.val * h.val := by
      rw [hu, Nat.shiftLeft_eq, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
    step as ⟨old, back, ho, hback⟩
    have val : (old ||| u).val = P[i.val]'(by omega) := by
      rw [UScalar.val_or, ho, at', eu, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt small, Nat.add_comm]
      simp only [hP, picked, List.getElem_map, ← hA, ← hH]
      have e1 : (nats A.val)[i.val]'(by simpa using lt) = (A.val[i.val]).val := by simp [nats]
      rw [e1, nats_length, ← ex]
      congr 2
      rw [hh]
      simp only [c4]
      have : x4.val = ((x.val + 1) * 11400714819323198485 % 2 ^ 64 ^^^ (x.val + 1) * 11400714819323198485 % 2 ^ 64 / 2 ^ 32) *
          15485907386658061715 % 2 ^ 64 / 2 ^ 32 % H.val.length := by
        rw [h7, cl, h6, Nat.shiftRight_eq_div_pow, core.num.U64.wrapping_mul_val_eq, UScalar.val_xor, h5, Nat.shiftRight_eq_div_pow,
          core.num.U64.wrapping_mul_val_eq, h4, cx]
        simp [U64.size, U64.numBits, UScalar.size]
      rw [← this]
      simp [nats, l4]
    subst hback
    step as ⟨v, hv⟩
    have ev : v.val = P[i.val]'(by omega) := by rw [hv, ← val]; simp
    step with add_spec W h2 hn (by rw [h1]; omega) v (by rw [ev]; exact (good _ (List.getElem_mem _)).1) as ⟨d', k1, k2⟩
    refine ⟨_, rfl, k1.trans h1, by rwa [List.take_succ_eq_append_getElem (by omega), ← ev], ?_⟩
    dsimp only
    have : nats (o.set i (old ||| u)).val = (nats o.val).set i.val (old ||| u).val := by simp [nats, List.map_set]
    rw [this, h3, val, List.set_append_right _ _ (by simp), List.length_take, min_eq_left (by omega), Nat.sub_self,
      List.drop_eq_getElem_cons (by simpa using lt), List.set_cons_zero, List.take_succ_eq_append_getElem (l := P) (by omega), List.append_assoc]
    rfl
  · rintro it it' ⟨d, o⟩ e ⟨h1, h2, h3⟩
    simp only [family.picked_loop.body, e, bind_tc_ok]
    have l : P.length ≤ A.len.val := by simp [lP]
    rw [List.take_of_length_le l] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, by rw [h3, List.drop_eq_nil_of_le (by simp), List.append_nil], h1, h2⟩

theorem filled_spec (W : Words64) (n t size : Usize) (c : family.Covered) (all : alloc.vec.Vec U32) (hn : n.val ≤ 26) (ht : t.val < n.val)
    (hf : 1 ≤ c.f.val) (hs : c.f.val < size.val) (hs' : size.val ≤ 31) (T : Tracks n.val c (picked n.val t.val size.val c.f.val))
    (ha : nats all.val = picked n.val t.val size.val c.f.val) :
    family.fill (n, t, size) c all ⦃ _ r => nats r.val = byRank n.val t.val size.val c.f.val ⦄ := by
  have big := usize_max W
  have pt : 2 ^ t.val ≤ 2 ^ n.val := Nat.pow_le_pow_right (by norm_num) ht.le
  have p0 : 0 < 2 ^ t.val := by positivity
  have p26 : 2 ^ n.val ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hn
  unfold family.fill
  simp only [uncurry_apply_pair]
  step with shl_spec t (by omega) as ⟨a, e1⟩
  step as ⟨lo, e2⟩
  step with shl_spec n (by omega) as ⟨b, e3⟩
  step as ⟨b', e4⟩
  step with shl_spec t (by omega) as ⟨a', e5⟩
  step as ⟨lo', e6⟩
  simp only [lift, bind_tc_ok]
  have lob : ∀ j, lo.val.testBit j = true ↔ j < t.val := fun j => by rw [e2, e1, Nat.testBit_two_pow_sub_one]; simp
  have hib : ∀ j, (b' ^^^ lo').val.testBit j = true ↔ j < n.val ∧ t.val ≤ j := fun j => by
    rw [UScalar.val_xor, Nat.testBit_xor, e4, e3, e6, e5, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    by_cases x : j < n.val <;> by_cases y : j < t.val <;> simp [x, y] <;> omega
  generalize b' ^^^ lo' = hi at hib
  step with sets_spec W n c.f 0#u32 hf (by omega) (by omega) as ⟨E, hE⟩
  change _ = sets _ _ 0 at hE
  obtain ⟨g0, n0⟩ := picked_facts (size := size.val) (f := c.f.val) hn ht.le hs.le
  set P := picked n.val t.val size.val c.f.val
  set N := next n.val t.val size.val c.f.val with hN
  unfold family.fill_loop
  refine index_loop _ (fun k (s : family.Covered × alloc.vec.Vec U32) => s.1.f = c.f ∧ Tracks n.val s.1 (nats s.2.val) ∧
    nats s.2.val = ((nats E.val).take k).foldl N P) _ _ _ _ (by simp) ⟨rfl, ha ▸ T, by simpa using ha⟩ ?_ ?_
  · rintro i it it' ⟨d, o⟩ lt e ⟨h1, h2, h3⟩
    have lt : i.val < E.val.length := by simpa using lt
    dsimp only at h1 h2 h3
    obtain ⟨g, nd, -⟩ := filled_facts hn ht.le hs.le ((nats E.val).take i.val) P (fun U h => hE ▸ List.mem_of_mem_take h) g0 n0
    rw [← hN, ← h3] at g nd
    have lo' : o.val.length ≤ 2 ^ n.val := nats_length o.val ▸ nodup_le nd fun V h => (g V h).1
    simp only [family.fill_loop.body, e, bind_tc_ok, lift]
    step as ⟨U, hU⟩
    obtain ⟨u1, u2, -⟩ := mem_sets.1 (hE ▸ (show U.val ∈ nats E.val by rw [hU]; exact List.mem_map_of_mem (List.getElem_mem _)))
    have nx : ((nats E.val).take (i.val + 1)).foldl N P = N (nats o.val) U.val := by
      rw [List.take_succ_eq_append_getElem (by simpa using lt), List.foldl_append, ← h3, hU]; simp [nats]
    step with has_spec h2 U u1 as ⟨x, hx⟩
    rw [h1, Lies] at hx
    split
    · exact (spec_ok _).2 ⟨_, rfl, h1, h2, by rw [nx, hN, next, if_pos (hx.1 ‹_›).2]⟩
    have new : ¬ ∃ V ∈ nats o.val, members U.val ⊆ members V := fun k => ‹¬ x = true› (hx.2 ⟨u2, k⟩)
    step as ⟨U1, hU1⟩
    step as ⟨U2, hU2⟩
    obtain rfl : U = U1 := by rw [hU, hU1]
    obtain rfl : U = U2 := by rw [hU, hU2]
    step as ⟨m, hm⟩
    step with lowest_spec _ m as ⟨y, hy⟩
    rw [lowest_cut (n := n.val) (p := fun j => t.val ≤ j && !U.val.testBit j) (by omega) fun j hj => by
      simp [Nat.testBit_and, hib, not_bit, hj, and_assoc], hm] at hy
    have eV : (U ||| y).val = helped n.val t.val size.val c.f.val U.val := by
      rw [UScalar.val_or, hy, or_grow fun j _ b => by simp at b; exact b.2]; rfl
    generalize U ||| y = V at eV
    obtain ⟨⟨v1, v2, v3⟩, -⟩ := helped_facts (t := t.val) hn hs.le u1 u2
    rw [← eV] at v1 v2 v3
    step with count_members_spec V as ⟨k1, hk1⟩
    have c1 : (UScalar.cast .Usize k1).val = k1.val := U32.cast_Usize_val_eq _
    step as ⟨room, hroom⟩
    step with count_members_spec (V &&& lo) as ⟨k2, hk2⟩
    rw [show (V &&& lo).val = signersIn t.val V.val from bits_ext fun j => by
      rw [signersIn_bit, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true, lob, and_comm]] at hk2
    have c2 : (UScalar.cast .Usize k2).val = k2.val := U32.cast_Usize_val_eq _
    step as ⟨more, hmore⟩
    have tail : ∀ q : Usize, q.val = min room.val more.val → (do
        let i15 ← family.lowest (lo &&& ~~~V) q
        let all1 ← alloc.vec.Vec.push o (V ||| i15)
        let i18 ← all1.len - 1#usize
        let i19 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) all1 i18
        let covered1 ← family.Covered.add d i19
        ok (ControlFlow.cont (it', covered1, all1) : ControlFlow _ (family.Covered × alloc.vec.Vec U32))) ⦃ r => ∃ s', r = .cont (it', s') ∧
          s'.1.f = c.f ∧ Tracks n.val s'.1 (nats s'.2.val) ∧ nats s'.2.val = ((nats E.val).take (i.val + 1)).foldl N P ⦄ := fun q hq => by
      step with lowest_spec _ q as ⟨z, hz⟩
      rw [lowest_cut (n := t.val) (p := fun j => !V.val.testBit j) (by omega) fun j hj => by simp [Nat.testBit_and, lob, not_bit, hj]] at hz
      have eG : (V ||| z).val = grown n.val t.val size.val c.f.val U.val := by
        rw [UScalar.val_or, hz, or_grow fun j _ b => by simpa using b, hq, hroom, hmore, c1, c2, hk1, hk2, eV]; rfl
      step as ⟨w, hw⟩
      have lw : w.val.length = o.val.length + 1 := by simp [hw]
      step as ⟨l, hl⟩
      step as ⟨G, hG⟩
      have : G.val = grown n.val t.val size.val c.f.val U.val := by
        have : l.val = o.val.length := by scalar_tac
        rw [← eG, hG]; simp [hw, this]
      step with add_spec W h2 hn (by rw [h1]; omega) G (by rw [this]; exact (grown_facts hn ht.le hs.le u1 u2).1.1) as ⟨d', k1, k2⟩
      have nw : nats w.val = nats o.val ++ [G.val] := by rw [hw, nats_append, this, ← eG]; rfl
      exact ⟨_, rfl, k1.trans h1, nw ▸ k2, by rw [nx, hN, next, if_neg new, nw, this]⟩
    split
    · exact tail room (by scalar_tac)
    · exact tail more (by scalar_tac)
  · rintro it it' ⟨d, o⟩ e ⟨-, -, h3⟩
    simp only [family.fill_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, show nats o.val = _ by rw [show nats o.val = _ from h3, List.take_of_length_le (by simp), hE, byRank_eq]⟩

/-- Pairs as numbers. -/
def both (l : List (U32 × U32)) : List (ℕ × ℕ) := l.map fun x => (x.1.val, x.2.val)
theorem pairs_spec (W : Words64) {n t size S : ℕ} (f : Usize) (lo : U32) (all : alloc.vec.Vec U32) (map : alloc.vec.Vec Usize)
    (v : alloc.vec.Vec (U32 × U32)) (hv : v.val = []) (hn : n ≤ 26) (ht : t ≤ n) (hf : f.val ≤ t) (hl : lo.val = 2 ^ t - 1)
    (g : ∀ V ∈ nats all.val, Good n t size f.val V) (hm : nats map.val = order n S) :
    family.Family.for_signers_loop0 ⟨0#usize, all.len⟩ f lo all map v ⦃ r =>
      both r.val = (nats all.val).map fun V => (unranked n S V, unranked n S (signedBy t f.val V)) ⦄ := by
  have lob : ∀ j, lo.val.testBit j = true ↔ j < t := fun j => by rw [hl, Nat.testBit_two_pow_sub_one]; simp
  unfold family.Family.for_signers_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (U32 × U32)) =>
    both r.val = ((nats all.val).take k).map fun V => (unranked n S V, unranked n S (signedBy t f.val V))) _ _ _ _ (by simp)
    (by simp [both, hv]) ?_ ?_
  · intro i it it' o lt e ho
    have lt : i.val < all.val.length := by simpa using lt
    have := all.property
    have lo' : o.val.length ≤ i.val := by
      have := congrArg List.length ho
      simp only [both, List.length_map, List.length_take] at this
      omega
    simp only [family.Family.for_signers_loop0.body, e, bind_tc_ok, lift]
    step as ⟨V, hV⟩
    obtain ⟨v1, -, v3⟩ := g V.val (by rw [hV]; exact List.mem_map_of_mem (List.getElem_mem _))
    step as ⟨V1, hV1⟩
    obtain rfl : V = V1 := by rw [hV, hV1]
    have eL : (V &&& lo).val = signersIn t V.val := bits_ext fun j => by
      rw [signersIn_bit, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true, lob, and_comm]
    step with count_members_spec (V &&& lo) as ⟨k, hk⟩
    rw [eL] at hk
    have c1 : (UScalar.cast .Usize k).val = k.val := U32.cast_Usize_val_eq _
    step as ⟨m, hm'⟩
    step with lowest_spec _ m as ⟨z, hz⟩
    rw [lowest_cut (n := t) (p := fun j => !V.val.testBit j) (by omega) fun j hj => by simp [Nat.testBit_and, lob, not_bit, hj]] at hz
    step as ⟨V2, hV2⟩
    obtain rfl : V = V2 := by rw [hV, hV2]
    step with image_spec (S := S) (by omega) V v1 map.deref (by rw [deref_val]; exact hm) as ⟨x, hx⟩
    step as ⟨V3, hV3⟩
    obtain rfl : V = V3 := by rw [hV, hV3]
    have eB : (V &&& lo ||| z).val = signedBy t f.val V.val := by
      rw [UScalar.val_or, eL, hz, or_grow fun j _ b => by
        cases c : (signersIn t V.val).testBit j
        · rfl
        · simp [((signersIn_bit ..).1 c).2] at b, hm', c1, hk]
      rfl
    step with image_spec (S := S) (by omega) _ (eB ▸ (signedBy_facts (by omega) hf v3).1.trans_le (Nat.pow_le_pow_right (by norm_num) ht))
      map.deref (by rw [deref_val]; exact hm) as ⟨y, hy⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, List.take_succ_eq_append_getElem (by simpa using lt), List.map_append, ← ho]
    simp [both, nats, hx, hy, ← eB, ← hV]
  · intro it it' o e ho
    simp only [family.Family.for_signers_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩

theorem split_spec (p : alloc.vec.Vec (U32 × U32)) (a b : alloc.vec.Vec U32) (ha : a.val = []) (hb : b.val = []) :
    family.Family.for_signers_loop1 ⟨0#usize, p.len⟩ p a b ⦃ x y => x.val = p.val.map (·.1) ∧ y.val = p.val.map (·.2) ⦄ := by
  unfold family.Family.for_signers_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    r.1.val = (p.val.take k).map (·.1) ∧ r.2.val = (p.val.take k).map (·.2)) _ _ _ _ (by simp) (by simp [ha, hb]) ?_ ?_
  · rintro i it it' ⟨x, y⟩ lt e ⟨h1, h2⟩
    have lt : i.val < p.val.length := by simpa using lt
    have := p.property
    dsimp only at h1 h2
    have l1 : x.val.length = i.val := by rw [h1]; simp; omega
    have l2 : y.val.length = i.val := by rw [h2]; simp; omega
    simp only [family.Family.for_signers_loop1.body, e, bind_tc_ok]
    obtain ⟨⟨u, w⟩, e', hu⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec p i lt)
    simp only [alloc.vec.Vec.index_slice_index, e', bind_tc_ok, uncurry_apply_pair]
    step as ⟨x', hx⟩
    step as ⟨y', hy⟩
    refine ⟨_, rfl, ?_, ?_⟩ <;> dsimp only
    · rw [hx, h1, List.take_succ_eq_append_getElem lt, List.map_append, ← hu]; rfl
    · rw [hy, h2, List.take_succ_eq_append_getElem lt, List.map_append, ← hu]; rfl
  · rintro it it' ⟨x, y⟩ e h
    simp only [family.Family.for_signers_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

theorem put_pair (x : U32 × U32) (l : List (U32 × U32)) (h : l.Pairwise fun a b => a.1.val ≤ b.1.val) :
    core.slice.putSorted (seed_engine.Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32) x l
      ⦃ m => (m.val.Pairwise fun a b => a.1.val ≤ b.1.val) ∧ m.val.Perm (x :: l) ⦄ := by
  induction l with
  | nil => simp [core.slice.putSorted]
  | cons y l ih =>
    rw [List.pairwise_cons] at h
    rw [core.slice.putSorted]
    have e : (seed_engine.Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32).cmp y x =
        ok (if compare y.1.val x.1.val = .eq then compare y.2.val x.2.val else compare y.1.val x.1.val) := by
      show _root_.Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdU32 core.cmp.OrdU32 y x = _
      obtain ⟨r, e, rfl⟩ := spec_imp_exists (Pair.Insts.CoreCmpOrd.cmp_spec core.cmp.OrdU32 core.cmp.OrdU32 y x _ _ rfl rfl)
      exact e
    rw [e, bind_tc_ok]
    by_cases c : (if compare y.1.val x.1.val = .eq then compare y.2.val x.2.val else compare y.1.val x.1.val) = .lt
    · rw [if_pos c]
      have c : y.1.val ≤ x.1.val := by
        split at c
        exacts [(Nat.compare_eq_eq.1 ‹_›).le, (Nat.compare_eq_lt.1 c).le]
      refine spec_bind (ih h.2) fun m hm => (spec_ok _).2 ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, hm.1⟩, (hm.2.cons y).trans (.swap ..)⟩
      rcases List.mem_cons.1 (hm.2.subset hz) with rfl | hz
      exacts [c, h.1 z hz]
    · rw [if_neg c]
      have c : x.1.val ≤ y.1.val := by
        by_contra k
        have k := Nat.compare_eq_lt.2 (not_le.1 k)
        simp [k] at c
      refine (spec_ok _).2 ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩, .refl _⟩
      rcases List.mem_cons.1 hz with rfl | hz
      exacts [c, c.trans (h.1 z hz)]
theorem sort_pairs (s : Slice (U32 × U32)) : core.slice.Slice.sort_unstable (seed_engine.Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32) s
    ⦃ r => (r.val.Pairwise fun a b => a.1.val ≤ b.1.val) ∧ r.val.Perm s.val ⦄ := by
  have : ∀ l, core.slice.sorted (seed_engine.Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32) l
      ⦃ m => (m.val.Pairwise fun a b => a.1.val ≤ b.1.val) ∧ m.val.Perm l ⦄ := fun l => by
    induction l with
    | nil => simp [core.slice.sorted]
    | cons x l ih =>
      rw [core.slice.sorted]
      exact spec_bind ih fun m hm => spec_bind (put_pair x m.val hm.1) fun r hr => (spec_ok _).2 ⟨hr.1, hr.2.trans (hm.2.cons x)⟩
  exact spec_bind (this s.val) fun _ hm => (spec_ok _).2 (by rw [Slice.from_val]; exact hm)

theorem zip_both (l : List (U32 × U32)) : (nats (l.map (·.1))).zip (nats (l.map (·.2))) = both l := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [nats, both] using ih

end Refine.SeedEngine.Proof.Kin
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical SeedEngine.Kin Kin

theorem forSigners_holds : ForSigners := fun W n f d S => by
  have big := usize_max W
  have most : family.MOST.val = 26 := by simp [family.MOST]
  unfold family.Family.for_signers
  step with count_members_spec S as ⟨c, hc⟩
  simp only [lift, bind_tc_ok]
  have et : (UScalar.cast .Usize c).val = (members S.val).card := by rw [U32.cast_Usize_val_eq, hc]
  generalize UScalar.cast .Usize c = t at et
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ n.val ≤ 26 ∧ 1 ≤ f.val ∧ f.val < d.val ∧ d.val < n.val) ?_ fun b hb => ?_
  · split_ifs <;> simp only [spec_ok] <;> scalar_tac
  split
  swap
  · exact (spec_ok _).2 fun g => ‹¬ b = true› (hb.2 ⟨g.1, g.2.1, g.2.2.1, by omega⟩)
  obtain ⟨h1, h2, h3, h4⟩ := hb.1 ‹_›
  step as ⟨d2, e1⟩
  split
  · exact (spec_ok _).2 fun g => by have := g.2.2.2.1; scalar_tac
  have h5 : 2 * d.val < n.val := by scalar_tac
  step as ⟨x, e2⟩
  rw [Nat.shiftRight_eq_div_pow] at e2
  split
  · refine (spec_ok _).2 fun g => ?_
    rw [Nat.div_eq_of_lt g.2.2.2.2.1] at e2
    scalar_tac
  have h6 : S.val < 2 ^ n.val := by
    have : x.val = 0 := by scalar_tac
    rw [this, eq_comm, Nat.div_eq_zero_iff] at e2
    exact e2.resolve_left (by positivity)
  step as ⟨f2, e3⟩
  split
  · exact (spec_ok _).2 fun g => by have := g.2.2.2.2.2.1; scalar_tac
  have h7 : 2 * f.val < t.val := by scalar_tac
  step as ⟨d3, e4⟩
  split
  · exact (spec_ok _).2 fun g => by have := g.2.2.2.2.2.2; scalar_tac
  have h8 : t.val ≤ 2 * d.val := by scalar_tac
  step with span_spec W n d h4 (by omega) as ⟨size, es⟩
  have s1 : f.val < size.val ∧ size.val + 2 ≤ n.val := by rw [es, span]; omega
  step with shl_spec t (by omega) as ⟨a, e5⟩
  have p0 : 0 < 2 ^ t.val := by positivity
  step as ⟨lo, e6⟩
  step with new_spec W n f h1 as ⟨c0, k0, T0⟩
  subst k0
  step with picked_spec W n t size c0 h1 (by omega) h2 s1.1 (by omega) T0 as ⟨all, c1, k1, k2, T1⟩
  step with filled_spec W n t size c1 all h1 (by omega) (k2 ▸ h2) (k2 ▸ s1.1) (by omega) (k2 ▸ T1) (k2 ▸ k1) as ⟨c2, all', k3⟩
  rw [k2] at k3
  obtain ⟨g, nd, cov⟩ := byRank_facts (t := t.val) (size := size.val) (f := c0.f.val) h1 (by omega) s1.1.le
  step with members_spec S as ⟨m1, e7⟩
  step with shl_spec n (by omega) as ⟨b, e8⟩
  have p1 : 0 < 2 ^ n.val := by positivity
  step as ⟨b', e9⟩
  step with members_spec (b' &&& ~~~S) as ⟨m2, e10⟩
  have cut : ∀ {x : ℕ} {p : ℕ → Bool}, (∀ j < 32, x.testBit j = true ↔ j < n.val ∧ p j = true) →
      (List.range 32).filter x.testBit = (List.range n.val).filter p := fun h =>
    (List.pairwise_lt_range.filter _).eq_of_mem_iff (List.pairwise_lt_range.filter _) fun j => by
      simp only [List.mem_filter, List.mem_range]
      exact ⟨fun a => (h j a.1).1 a.2, fun a => ⟨by omega, (h j (by omega)).2 a⟩⟩
  rw [cut (p := S.val.testBit) fun j _ => ⟨fun b => ⟨bit_lt h6 b, b⟩, fun b => b.2⟩] at e7
  rw [cut (p := fun j => !S.val.testBit j) fun j hj => by
    simp [Nat.testBit_and, not_bit, hj, e9, e8, Nat.testBit_two_pow_sub_one]] at e10
  have lm : m1.val.length + m2.val.length = n.val := by
    rw [← nats_length, ← nats_length, e7, e10, ← List.length_append]; exact order_length ..
  step with extend_spec' core.clone.CloneUsize (fun _ => rfl) m1 m2.deref (by rw [deref_val]; omega) as ⟨map, e11⟩
  have em : nats map.val = order n.val S.val := by rw [e11, deref_val, nats_append, e7, e10]; rfl
  step with pairs_spec W (size := size.val) c0.f lo all' map _ (with_capacity_val _) h1 (by omega : t.val ≤ n.val) (by omega) (by rw [e6, e5])
    (k3 ▸ g) em as ⟨p, e12⟩
  rw [k3] at e12
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with sort_pairs p.slice as ⟨s, so, pm⟩
  step with split_spec ⟨s⟩ _ _ (with_capacity_val _) (with_capacity_val _) as ⟨A, B, eA, eB⟩
  replace eA : A.val = s.val.map (·.1) := eA
  replace eB : B.val = s.val.map (·.2) := eB
  have z : (nats A.val).zip (nats B.val) = both s.val := by rw [eA, eB, zip_both]
  have perm : (both s.val).Perm (both p.val) := pm.map _
  rw [e12] at perm
  have fst : (nats A.val).Perm ((byRank n.val t.val size.val c0.f.val).map (unranked n.val S.val)) := by
    have := perm.map (·.1)
    rw [List.map_map] at this
    rwa [show nats A.val = (both s.val).map (·.1) by rw [eA]; simp [nats, both]]
  have ndA : (nats A.val).Nodup := fst.nodup_iff.2 (nd.map_on fun x hx y hy => unranked_inj (g x hx).1 (g y hy).1)
  have each : ∀ V ∈ nats A.val, V < 2 ^ n.val ∧ (members V).card ≤ size.val := fun V hV => by
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 (fst.subset hV)
    exact ⟨unranked_lt .., (unranked_card (by omega) (g U hU).1).trans_le (g U hU).2.1⟩
  have lA := (nodup_le ndA fun V h => (each V h).1).trans (Nat.pow_le_pow_right (by norm_num) h1)
  rw [nats_length] at lA
  have lB : B.val.length = A.val.length := by rw [eA, eB]; simp
  refine spec_bind (named_spec W ⟨n, c0.f, size, S, A, B, _⟩ (by dsimp only; omega) (by dsimp only; omega)) fun F ⟨eF, dg⟩ => (spec_ok _).2 ?_
  dsimp only
  have nz : S.val ≠ 0 := fun e => by
    rw [e, show members 0 = ∅ by ext; simp] at et
    simp at et; omega
  rw [← et, ← es]
  refine ⟨h1, h2, h3, h5, h6, h7, h8, ?_, by rw [eF], by rw [eF], by rw [eF], by rw [eF], by rw [eF]; exact z ▸ perm, ?_⟩
  · rw [eF]
    refine ⟨⟨h1, h2, s1.1.le, s1.2⟩, ⟨?_, each⟩, by simpa [nz] using lB, dg, fun U hU hc => ?_, fun _ => et ▸ h7, fun V hV => ?_⟩
    · have le : (nats A.val).Pairwise (· ≤ ·) := by rw [eA]; simpa [nats, List.pairwise_map] using so
      exact (le.and ndA).imp fun h => lt_of_le_of_ne h.1 h.2
    · obtain ⟨U', hU', rfl⟩ := unranked_onto (S := S.val) (by omega : n.val ≤ 32) hU
      obtain ⟨V, hV, sub⟩ := cov U' hU' ((unranked_card (by omega) hU').symm.trans hc)
      refine ⟨_, fst.symm.subset (List.mem_map_of_mem hV), ?_⟩
      rw [unranked_members (by omega) hU', unranked_members (by omega) (g V hV).1]
      exact Finset.image_subset_image sub
    · have snd := perm.map (·.2)
      rw [List.map_map, show (both s.val).map (·.2) = nats B.val by rw [eB]; simp [nats, both]] at snd
      obtain ⟨U, -, rfl⟩ := List.mem_map.1 (snd.subset hV)
      exact unranked_lt ..
  · rw [eF]
    intro x hx
    obtain ⟨V, hV, rfl⟩ := List.mem_map.1 (perm.subset (z ▸ hx))
    have := unranked_signed (f := c0.f.val) (by omega : n.val ≤ 32) h6 (by omega) (g V hV).1 (et ▸ (g V hV).2.2)
    rwa [← et] at this

end Refine.SeedEngine.Proof
