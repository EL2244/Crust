import Refine.Aggregate.Proof.Field.Eq
import Refine.Aggregate.Proof.Messages.MathTable
import Rust.AggregateVerify.Funs.Messages
open Aggregate.Iop.MessageClaim Aggregate.Reader Refine.Aggregate.Field Refine.Aggregate.Math

namespace Refine.Aggregate.Messages
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Codes aggregate_verify Finset
open Aggregate.Iop.Fields (E4)

structure RowOk (x : messages.Row) (r : ℕ → E4) : Prop where
  len : x.bits.val.length = 64
  bits : ∀ b < 64, pt4 x.bits.val b = rowBits r b
  words : ∀ i < 27, pt4 x.words.val i = rowWords r i

theorem pt4_lt (l : List (field.E 4#usize)) (i : ℕ) (h : i < l.length) : pt4 l i = toE4 l[i] := by
  simp [pt4, pt, h]
theorem pt4_ge (l : List (field.E 4#usize)) (i : ℕ) (h : l.length ≤ i) : pt4 l i = 0 := by
  simp [pt4, pt, h]
theorem pt4_set (l : List (field.E 4#usize)) (i j : ℕ) (e : field.E 4#usize) (h : i < l.length) :
    pt4 (l.set i e) j = if j = i then toE4 e else pt4 l j := by
  unfold pt4 pt
  rw [List.map_set, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases c : i = j
  · subst c
    rw [if_pos rfl, if_pos rfl, if_pos (by rwa [List.length_map])]
    rfl
  · rw [if_neg c, if_neg (Ne.symm c), List.getD_eq_getElem?_getD]
theorem pt4_replicate (n j : ℕ) (e : field.E 4#usize) (h : j < n) : pt4 (List.replicate n e) j = toE4 e := by
  simp [pt4, pt, h]
theorem eqv_eqN (n : ℕ) (p : ℕ → E4) (j : ℕ) : eqv n p j = eqN n p j := Field.eqv_eq_sub n p j
theorem eqN_congr {n : ℕ} {p q : ℕ → E4} (h : ∀ b < n, p b = q b) (j : ℕ) : eqN n p j = eqN n q j := by
  rw [← eqv_eqN, ← eqv_eqN, Field.eqv_congr h]
theorem pt4_eqTab {v : List (field.E 4#usize)} {s : E4} {n : ℕ} {p : ℕ → E4}
    (h : v.map toE4 = Field.eqTab s n p) : v.length = 2 ^ n ∧ ∀ j < 2 ^ n, pt4 v j = s * eqN n p j := by
  refine ⟨by rw [← Field.length_eqTab s n p, ← h, List.length_map], fun j hj => ?_⟩
  rw [← eqv_eqN, ← Field.pt_eqTab s p hj, ← h]
  rfl

theorem pt4_drop (l : List (field.E 4#usize)) (a i : ℕ) : pt4 (l.drop a) i = pt4 l (a + i) := by
  simp [pt4, pt, List.map_drop]
theorem pt4_take (l : List (field.E 4#usize)) (a i : ℕ) (h : i < a) : pt4 (l.take a) i = pt4 l i := by
  simp [pt4, pt, List.map_take, h]

theorem new_first (row : Slice (field.E 4#usize)) (n : Usize) (r : Array (field.E 4#usize) 20#usize)
    (hn : n.val = min row.length 20) (h : ∀ j < 20, pt4 r.val j = 0) :
    messages.Row.new_loop0 { start := 0#usize, «end» := n } row r
    ⦃ r => ∀ j < 20, pt4 r.val j = pt4 row.val j ⦄ := by
  unfold messages.Row.new_loop0
  refine Field.range_loop _ n.val (fun k (r : Array (field.E 4#usize) 20#usize) =>
    ∀ j < 20, pt4 r.val j = if j < k then pt4 row.val j else 0) _ _ _ rfl (by simp) (by simpa using h) ?_ ?_
  · intro i it it' s hi e h1
    unfold messages.Row.new_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hs1, Array.set_val_eq, pt4_set _ _ _ _ (by scalar_tac), h1 j hj]
    by_cases c : j = i.val
    · rw [if_pos c, if_pos (by omega), c, ha, pt4_lt]
    · rw [if_neg c]
      exact if_congr (by omega) rfl rfl
  · intro it s e h1
    unfold messages.Row.new_loop0.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [h1 j hj]
    split_ifs with c
    · rfl
    · exact (pt4_ge _ _ (by scalar_tac)).symm

theorem new_second (r : ℕ → E4) (c : field.E 4#usize) (idx : alloc.vec.Vec (field.E 4#usize))
    (w : Array (field.E 4#usize) 27#usize) (hc : toE4 c = r 6) (il : idx.val.length = 2 ^ 6)
    (hi : ∀ x < 64, pt4 idx.val x = rowIdx r x) (h : pt4 w.val 26 = (1 + r 6) * rowIdx r 2) :
    messages.Row.new_loop1 { start := 0#usize, «end» := messages.LONG } c idx w
    ⦃ w => ∀ i < 27, pt4 w.val i = rowWords r i ⦄ := by
  unfold messages.Row.new_loop1
  refine Field.range_loop _ 26 (fun k (w : Array (field.E 4#usize) 27#usize) =>
    ∀ j, j < k ∨ j = 26 → pt4 w.val j = rowWords r j) _ _ _ (by simp [messages.LONG]) (by simp) ?_ ?_ ?_
  · rintro j (hj | rfl)
    · simp at hj
    · exact h
  · intro i it it' s hi' e h1
    unfold messages.Row.new_loop1.body
    simp only [e, bind_tc_ok]
    have : (if i < messages.SHORT then 8#usize + i else do
        let i2 ← 32#usize + i
        i2 - messages.SHORT : Result Usize) ⦃ j => j.val = if i.val < 9 then 8 + i.val else 32 + i.val - 9 ⦄ := by
      unfold messages.SHORT
      split
      · step as ⟨j, hj⟩
        rw [if_pos (by scalar_tac), hj]
      · step as ⟨j, hj⟩
        step as ⟨k, hk⟩
        rw [if_neg (by scalar_tac), hk, hj]
    step with this as ⟨j, hj⟩
    have hj' : j.val < 64 := by split_ifs at hj <;> omega
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, fun u hu => ?_⟩
    rw [hs1, Array.set_val_eq, pt4_set _ _ _ _ (by scalar_tac)]
    split_ifs with d
    · rw [d, hb, hc, ha, ← pt4_lt, hi _ hj', hj, rowWords]
      split_ifs <;> rfl
    · exact h1 u (by omega)
  · intro it s e h1
    unfold messages.Row.new_loop1.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by omega)⟩

@[step] theorem row_new_spec (row : Slice (field.E 4#usize)) :
    messages.Row.new row ⦃ x => RowOk x (pt4 row.val) ⦄ := by
  unfold messages.Row.new
  step as ⟨z, hz, _⟩
  step with Field.min_usize_spec as ⟨n, hn⟩
  have hn' : n.val = min row.length 20 := by simpa [messages.ROW] using hn
  step with new_first row n _ hn' (fun j hj => by rw [Array.repeat_val, pt4_replicate _ _ _ (by simpa using hj), hz])
    as ⟨r, hr⟩
  have hl : r.val.length = 20 := by simp
  step as ⟨c, hc⟩
  step as ⟨s, hs, hs'⟩
  step as ⟨s1, hs1, hs1'⟩
  step as ⟨e1, he1⟩
  step as ⟨idx, hidx⟩
  have l7 : s1.length = 7 := by scalar_tac
  have l6 : s.length = 6 := by scalar_tac
  obtain ⟨il, iv⟩ := pt4_eqTab hidx
  rw [l6] at il iv
  have c6 : toE4 c = pt4 row.val 6 := by rw [hc, ← pt4_lt, hr 6 (by omega)]
  have hi : ∀ x < 64, pt4 idx.val x = rowIdx (pt4 row.val) x := fun x hx => by
    rw [iv x hx, he1, l7, eqv_eqN, rowIdx]
    congr 1
    · refine eqN_congr (fun b hb => ?_) _
      rw [← hr _ (by omega), hs1, pt4_drop, Array.val_to_slice]
    · refine eqN_congr (fun b hb => ?_) _
      rw [← hr _ (by omega), hs, List.slice, pt4_take _ _ _ (by simpa using hb), pt4_drop, Array.val_to_slice]
  step as ⟨e2, he2⟩
  step as ⟨e3, he3⟩
  step as ⟨e4, he4⟩
  step as ⟨e5, he5⟩
  step with new_second (pt4 row.val) c idx _ c6 il hi (by
    rw [Array.repeat_val, pt4_replicate _ _ _ (by simp), he5, he3, he2, he4, ← pt4_lt, c6]
    exact congrArg _ (hi 2 (by omega))) as ⟨w, hw⟩
  step as ⟨s2, hs2, hs2'⟩
  step as ⟨e6, he6⟩
  step as ⟨v, hv⟩
  have l6' : s2.length = 6 := by scalar_tac
  obtain ⟨vl, vv⟩ := pt4_eqTab hv
  rw [l6'] at vl vv
  refine ⟨vl, fun b hb => ?_, hw⟩
  rw [vv b hb, he6, one_mul, rowBits]
  refine eqN_congr (fun b hb => ?_) _
  rw [← hr _ (by omega), hs2, List.slice, pt4_take _ _ _ (by simpa using hb), List.drop_zero, Array.val_to_slice]

theorem lowBit_eq {w : W} {t : ℕ} (h : Lowest w t) : core.num.lowBit 64 w.toNat = t := by
  unfold core.num.lowBit
  have : (List.range 64).find? w.toNat.testBit = some t := by
    rw [List.find?_range_eq_some]
    exact ⟨h.2.1, List.mem_range.2 h.1, fun j hj => by simpa [BitVec.getLsbD] using h.2.2 j hj⟩
  rw [this]
  rfl

@[step] theorem row_word_spec (x : messages.Row) (w : U64) (r : ℕ → E4) (h : RowOk x r) :
    messages.Row.word x w ⦃ e => toE4 e = setSum (rowBits r) w.bv ⦄ := by
  unfold messages.Row.word messages.Row.word_loop
  step as ⟨z, hz, _⟩
  refine loop.spec_decr_nat (fun y => y.1.val)
    (fun y => toE4 y.2 + setSum (rowBits r) y.1.bv = setSum (rowBits r) w.bv) _ _ _ ?_ (by simp [hz])
  rintro ⟨w1, s⟩ hI
  dsimp only at hI
  unfold messages.Row.word_loop.body
  split
  · rename_i hne
    have h0 : w1.bv ≠ 0 := by
      intro c
      apply (bne_iff_ne.mp hne)
      exact UScalar.eq_of_val_eq (by simp [UScalar.val, c])
    obtain ⟨t, ht⟩ := exists_lowest w1.bv h0
    have hz : core.num.U64.trailing_zeros w1 ⦃ i => i.val = t ⦄ := by
      have := ht.1
      rw [core.num.U64.trailing_zeros_eq, spec_ok]
      show (BitVec.ofNat 32 (core.num.lowBit 64 w1.bv.toNat)).toNat = t
      rw [lowBit_eq ht, BitVec.toNat_ofNat]
      omega
    have ht1 := ht.1
    have hl := h.len
    have hw1 : 0 < w1.val := by
      have : w1.val ≠ 0 := fun c => h0 (BitVec.eq_of_toNat_eq c)
      omega
    step with hz as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have e1 : i1.val = t := by rw [hi1]; scalar_tac
    step as ⟨e, he⟩
    step as ⟨s1, hs1⟩
    step as ⟨i2, hi2, hb2⟩
    step as ⟨w2, hw2, hb⟩
    have hb' : w2.bv = w1.bv &&& (w1.bv - 1) := hb.trans (congrArg _ (BitVec.eq_of_toNat_eq (hi2.trans (toNat_pred _ h0).symm)))
    constructor
    · rw [hs1, hb', he, ← pt4_lt, e1, h.bits t ht1, add_assoc, ← setSum_step _ ht, hI]
    · have := and_pred_lt h0
      rw [← hb'] at this
      exact this
  · rename_i hne
    have : w1 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hne)
    subst this
    simpa using hI

@[step] theorem row_at_spec (x : messages.Row) (words : Array U64 27#usize) (r : ℕ → E4) (h : RowOk x r) :
    messages.Row.«at» x words
    ⦃ e => toE4 e = Codes.rowAt (rowWords r) (rowBits r) fun i => (bvs words.val).getD i 0 ⦄ := by
  unfold messages.Row.«at» messages.Row.at_loop
  step as ⟨z, z1, _, z2⟩
  have : loop (fun (y : core.ops.range.Range Usize × field.Wide 4#usize) => messages.Row.at_loop.body x words y.1 y.2)
      ({ start := 0#usize, «end» := messages.WORDS }, z) ⦃ s => WOk s ∧
        toW s = Codes.rowAt (rowWords r) (rowBits r) fun i => (bvs words.val).getD i 0 ⦄ := by
    refine Field.range_loop _ 27 (fun i s => WOk s ∧
      toW s = ∑ j ∈ range i, rowWords r j * setSum (rowBits r) ((bvs words.val).getD j 0)) _ _ _
      (by simp [messages.WORDS]) (by simp) ⟨z1, by simp [z2]⟩ ?_ ?_
    · rintro i it it' s hi e ⟨h1, h2⟩
      unfold messages.Row.at_loop.body
      simp only [e, bind_tc_ok]
      have hb : (bvs words.val).getD i.val 0 = (words.val[i.val]'(by simpa using hi)).bv := by
        simp [bvs, hi]
      step as ⟨a, ha⟩
      split
      · step as ⟨e0, he0⟩
        step as ⟨a2, ha2⟩
        step as ⟨e1, he1⟩
        step as ⟨s1, k1, k2⟩
        refine ⟨_, rfl, k1, ?_⟩
        rw [sum_range_succ, k2, h2, he1, hb, ha2, he0, ← pt4_lt, h.words _ hi]
      · rename_i hne
        have : a = 0#u64 := UScalar.eq_of_val_eq (by simpa using hne)
        refine ⟨_, rfl, h1, ?_⟩
        rw [sum_range_succ, h2, hb, ← ha, this]
        simp
    · rintro it s e ⟨h1, h2⟩
      unfold messages.Row.at_loop.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, h1, h2⟩
  step with this as ⟨s, h1, h2⟩
  step as ⟨e, he⟩
  rw [he, h2]

@[step] theorem below_spec (slot : Slice (field.E 4#usize)) (t : Usize) (h : slot.length ≤ 31) :
    messages.below slot t ⦃ e => toE4 e = below (pt4 slot.val) slot.length t.val ⦄ := by
  unfold messages.below
  have hB : 32 ≤ (UScalar.cast .Usize core.num.Usize.BITS).val := by
    cases System.Platform.numBits_eq <;> simp [core.num.Usize.BITS, *]
  step as ⟨i1, hi1⟩
  have hn : slot.len.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> scalar_tac
  rw [if_pos (by subst hi1; scalar_tac)]
  step as ⟨i3, hi3⟩
  unfold below
  have e3 : i3.val = t.val / 2 ^ slot.length := by rw [hi3, Nat.shiftRight_eq_div_pow]; rfl
  split
  · rename_i hne
    rw [if_pos (by rw [← e3]; simpa using hne)]
    step as ⟨e, he⟩
    exact he
  · rename_i hne
    rw [if_neg (by rw [← e3]; simpa using hne)]
    step as ⟨z, hz, _⟩
    step as ⟨o, ho⟩
    unfold messages.below_loop0
    refine loop.spec_decr_nat (fun y => y.2.2.val) (fun y => y.2.2.val ≤ slot.length ∧
      belowGo (pt4 slot.val) t.val y.2.2.val (toE4 y.1) (toE4 y.2.1) = belowGo (pt4 slot.val) t.val slot.length 0 1)
      _ _ _ ?_ ⟨Nat.le_of_eq (Slice.len_val _), by dsimp only; rw [hz, ho]; rfl⟩
    rintro ⟨s, p, k⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    unfold messages.below_loop0.body
    dsimp only
    split
    · step as ⟨k1, hk1⟩
      have hk : k.val = k1.val + 1 := by scalar_tac
      step as ⟨e, he⟩
      step as ⟨e1, he1⟩
      step as ⟨e2, he2⟩
      step as ⟨low, hlow⟩
      have hn : k1.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hl : toE4 low = toE4 p * (1 + pt4 slot.val k1.val) := by rw [hlow, he2, he1, he, ← pt4_lt]
      have hb : i1 = 1#usize ↔ t.val.testBit k1.val = true := by
        rw [← Field.shift_and_one, ← hi, UScalar.eq_equiv, hi1, UScalar.val_and]
        rfl
      rw [hk, belowGo] at h2
      split
      · rename_i c
        step as ⟨s1, hs1⟩
        step as ⟨p1, hp1⟩
        rw [if_pos (hb.1 c)] at h2
        exact ⟨by omega, by rw [hs1, hp1, hl, h2], by omega⟩
      · rename_i c
        rw [if_neg (mt hb.2 c)] at h2
        rw [spec_ok]
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · omega
        · rw [hl, h2]
        · omega
    · have : k.val = 0 := by scalar_tac
      rw [this, belowGo] at h2
      rw [spec_ok]
      exact h2

theorem one_shl (b : Usize) (hb : b.val < 4) : (1#usize <<< b : Result Usize) ⦃ n => n.val = 2 ^ b.val ⦄ := by
  have hn : b.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨n, h⟩
  have h8 : 2 ^ b.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem nibble_inner (f : ℕ → E4) (b : Usize) (y : field.E 4#usize) (t : Array (field.E 4#usize) 16#usize) (n : Usize)
    (hb : b.val < 4) (hn : n.val = 2 ^ b.val) (h : ∀ v < 2 ^ b.val, pt4 t.val v = nib f v) (hy : toE4 y = f b.val) :
    messages.nibble_loop0_loop0 { start := 0#usize, «end» := n } t b y
    ⦃ t => ∀ v < 2 ^ (b.val + 1), pt4 t.val v = nib f v ⦄ := by
  unfold messages.nibble_loop0_loop0
  have h8 : 2 ^ b.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  refine Field.range_loop _ (2 ^ b.val) (fun k (t : Array (field.E 4#usize) 16#usize) => ∀ v < 2 ^ b.val + k, pt4 t.val v = nib f v) _ _ _ hn (by simp) h ?_ ?_
  · intro v it it' s hv e h1
    unfold messages.nibble_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step with one_shl b hb as ⟨m, hm⟩
    step as ⟨j, hj⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, fun u hu => ?_⟩
    rw [hs1, Array.set_val_eq, pt4_set _ _ _ _ (by scalar_tac)]
    split_ifs with c
    · rw [c, hj, hm, nib_step f _ _ hb hv, ha1, ha, ← pt4_lt, h1 _ (by omega), hy]
    · exact h1 u (by omega)
  · intro it s e h1
    unfold messages.nibble_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, fun v hv => h1 v (by omega)⟩

@[step] theorem nibble_spec (x : messages.Row) (i p : Usize) (r : ℕ → E4) (h : RowOk x r)
    (hi : i.val < 27) (hp : p.val < 16) : messages.nibble x i p
    ⦃ t => ∀ v < 16, pt4 t.val v = nibTab (rowWords r i.val) (rowBits r) p.val v ⦄ := by
  unfold messages.nibble messages.nibble_loop0
  step as ⟨z, hz, _⟩
  have hl := h.len
  refine Field.range_loop _ 4 (fun n t => ∀ v < 2 ^ n,
    pt4 t.val v = nibTab (rowWords r i.val) (rowBits r) p.val v) _ _ _ rfl (by simp) ?_ ?_ ?_
  · intro v hv
    have : v = 0 := by simpa using hv
    rw [this, nibTab, nib_zero, Array.repeat_val, pt4_replicate _ _ _ (by simp), hz]
  · intro b it it' s hb e h1
    unfold messages.nibble_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨f, hf⟩
    step as ⟨y, hy⟩
    have h8 : 2 ^ b.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    step with one_shl b hb as ⟨n, hn⟩
    step with nibble_inner (fun b => rowWords r i.val * rowBits r (4 * p.val + b)) b y s n hb hn h1 as ⟨t, ht⟩
    · rw [hy, hw, hf, ← pt4_lt, ← pt4_lt, h.words _ hi, hi2, hi1, h.bits _ (by omega)]
    · exact ⟨_, rfl, ht⟩
  · intro it s e h1
    unfold messages.nibble_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h1⟩

def TableOk (t : Array (Array (field.E 4#usize) 16#usize) 16#usize) (r : ℕ → E4) (i : ℕ) : Prop :=
  ∀ p < 16, ∀ v < 16, pt4 t.val[p]!.val v = nibTab (rowWords r i) (rowBits r) p v

@[step] theorem table_spec (x : messages.Row) (i : Usize) (r : ℕ → E4) (h : RowOk x r) (hi : i.val < 27) :
    messages.table x i ⦃ t => TableOk t r i.val ⦄ := by
  unfold messages.table messages.table_loop
  step as ⟨z, _⟩
  refine Field.range_loop _ 16 (fun n t => ∀ p < n, ∀ v < 16,
    pt4 t.val[p]!.val v = nibTab (rowWords r i.val) (rowBits r) p v) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · intro p it it' s hp e h1
    unfold messages.table_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine ⟨_, rfl, fun q hq v hv => ?_⟩
    by_cases c : q = p.val
    · rw [c, ← ha v hv, hb]
      simp_lists
    · rw [← h1 q (by omega) v hv, hb]
      simp_lists
  · intro it s e h1
    unfold messages.table_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h1⟩

@[step] theorem weighed_spec (t : Array (Array (field.E 4#usize) 16#usize) 16#usize) (w : U64) (sum : field.E 4#usize)
    (r : ℕ → E4) (i : ℕ) (h : TableOk t r i) : messages.weighed t w sum
    ⦃ e => toE4 e = toE4 sum + rowWords r i * setSum (rowBits r) w.bv ⦄ := by
  unfold messages.weighed messages.weighed_loop
  refine Field.range_loop _ 16 (fun p s => toE4 s = toE4 sum +
    ∑ j ∈ range p, nibTab (rowWords r i) (rowBits r) j (nibble w.bv j)) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · intro p it it' s hp e h1
    unfold messages.weighed_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb, hb2⟩
    step as ⟨c, hc, hc2⟩
    step as ⟨d, hd⟩
    have e1 : c.val = nibble w.bv p.val := by
      rw [hb2, ha] at hc2
      exact congrArg BitVec.toNat hc2
    have e2 := nibble_lt w.bv p.val
    have e3 : d.val = nibble w.bv p.val := by
      rw [hd, ← e1]
      rw [← e1] at e2
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp only [UScalarTy.numBits, *] <;> omega)
    step as ⟨row, hrow⟩
    step as ⟨x, hx⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, ?_⟩
    rw [sum_range_succ, hs1, h1, add_assoc, hx, ← pt4_lt, e3, ← h _ hp _ e2, hrow, getElem!_pos]
  · intro it s e h1
    unfold messages.weighed_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rw [h1, sum_nibTab]⟩

end Refine.Aggregate.Messages
