import Refine.Gyre.Proof.Basic
import Gyre.Party.Proof.Formats
import Refine.Gyre.Statement.Records
import Rust.Gyre.Funs.Wire
/-! # wire.rs: values of 23 bits, lists of parties, and fixed parts of messages -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust
open _root_.Gyre.Party (packedLen pack unpack cut putParties heads upTo parties packNum pack_length pack_injective unpack_some unpack_pack unpack_pack_at val_lt_23 packNum_lt packNum_append)

/-! ## The code -/
@[step] theorem packed_len_spec (n : Usize) (hn : n.val ≤ 2 ^ 27) : wire.packed_len n ⦃ r => r.val = packedLen n.val ⦄ := by
  unfold wire.packed_len
  have := @usize_big
  step*
  simp only [packedLen]; scalar_tac
/-- The first `j` bytes of the number `N`. -/
def spell (N j : ℕ) : Bytes := (List.range j).map fun i => _root_.Gyre.Party.byte (N / 256 ^ i)
theorem pack_spell (w : List Fq) : pack w = spell (packNum w) (packedLen w.length) := _root_.Gyre.Party.pack_eq w
theorem spell_succ (N j : ℕ) : spell N (j + 1) = spell N j ++ [_root_.Gyre.Party.byte (N / 256 ^ j)] := by
  simp [spell, List.range_succ]
theorem spell_add (N M j : ℕ) : spell (N + 256 ^ j * M) j = spell N j := by
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (List.mem_range.1 hi)
  rw [add_assoc, pow_add, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), pow_succ', mul_assoc]
  simp [_root_.Gyre.Party.byte, Fin.ext_iff]
theorem cast_byte {ty : UScalarTy} (x : UScalar ty) : byte (UScalar.cast .U8 x) = _root_.Gyre.Party.byte x.val := by
  simp [_root_.Gyre.Party.byte, Fin.ext_iff]
/-- Of the `B` bits of `N`, whole bytes have gone out after `pre`, and the rest is held. -/
def Spelt (pre : Bytes) (N B : ℕ) (s : alloc.vec.Vec U8 × U64 × I32) : Prop :=
  ∃ j, bytes s.1.val = pre ++ spell N j ∧ s.2.1.val = N / 256 ^ j ∧ (B : ℤ) = 8 * j + s.2.2.val ∧ 0 ≤ s.2.2.val
theorem pack_inner (pre : Bytes) (N B : ℕ) (o : alloc.vec.Vec U8) (held : U64) (bits : I32) (h : Spelt pre N B (o, held, bits))
    (hl : pre.length + B / 8 ≤ Usize.max) : wire.pack_loop0_loop0 o held bits ⦃ s => Spelt pre N B s ∧ s.2.2.val < 8 ⦄ := by
  unfold wire.pack_loop0_loop0
  refine loop.spec_decr_nat (fun s : alloc.vec.Vec U8 × U64 × I32 => s.2.2.val.toNat) (Spelt pre N B) _ _ _ ?_ h
  rintro ⟨o, held, bits⟩ ⟨j, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  show wire.pack_loop0_loop0.body o held bits ⦃ _ ⦄
  unfold wire.pack_loop0_loop0.body
  have hl1 := congrArg List.length h1
  simp only [bytes_length, List.length_append, spell, List.length_map, List.length_range] at hl1
  split
  · have h8 : 8 ≤ bits.val := by scalar_tac
    step as ⟨x, ex⟩
    step as ⟨o', eo⟩
    step as ⟨h', eh⟩
    step as ⟨b', eb⟩
    refine ⟨⟨j + 1, ?_, ?_, by push_cast; omega, by dsimp only; omega⟩, by omega⟩
    · rw [eo, bytes_append, h1, spell_succ, ← h2, ex, List.append_assoc, ← cast_byte]; rfl
    · show h'.val = _
      rw [eh, h2, pow_succ, ← Nat.div_div_eq_div_mul, Nat.shiftRight_eq_div_pow]
  · exact (spec_ok _).2 ⟨⟨j, h1, h2, h3, h4⟩, by scalar_tac⟩
/-- The values from place `a` to place `b`, packed after `out`. -/
@[step] theorem pack_spec (out : alloc.vec.Vec U8) (v : Slice U32) (a b : Usize) (w : List Fq) (hab : a.val ≤ b.val)
    (hb : b.val ≤ v.val.length) (hw : Holds ((v.val.drop a.val).take (b.val - a.val)) w)
    (hl : out.val.length + packedLen w.length ≤ Usize.max) :
    wire.pack out v a b ⦃ r => bytes r.val = bytes out.val ++ pack w ⦄ := by
  unfold wire.pack wire.pack_loop0
  have hn : w.length = b.val - a.val := by rw [← hw.length]; simp; omega
  refine spec_bind (span_loop stepsSize _ (fun k (s : alloc.vec.Vec U8 × U64 × I32) =>
      Spelt (bytes out.val) (packNum (w.take (k - a.val))) (23 * (k - a.val)) s ∧ s.2.2.val < 8)
    (fun s => Spelt (bytes out.val) (packNum w) (23 * w.length) s ∧ s.2.2.val < 8) a b _
    ⟨⟨0, by simp [spell], by simp [packNum], by simp, by simp⟩, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨o, held, bits⟩ ha hi e ⟨⟨j, h1, h2, h3, h4⟩, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [wire.pack_loop0.body, e, bind_tc_ok]
    set k := i.val - a.val with hk
    have hkw : k < w.length := by omega
    step as ⟨x, ex⟩
    have hx : x.val = (w[k]).val := by
      have := (hw.place hkw).val
      rw [List.getD_eq_getElem _ _ hkw, getElem!_pos _ _ (by simp; omega)] at this
      rw [← this, ex]; simp [hk, Nat.add_sub_cancel' ha]
    have hx23 := val_lt_23 w[k]
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le h4
    have hN := packNum_lt (w.take k)
    rw [List.length_take, min_eq_left hkw.le, show 23 * k = 8 * j + t by omega, pow_add, pow_mul] at hN
    have hh : held.val < 2 ^ t := by rw [h2]; exact Nat.div_lt_of_lt_mul hN
    have ht8 : 2 ^ t ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm : x.val * 2 ^ t ≤ 2 ^ 23 * 2 ^ 7 := Nat.mul_le_mul (by omega) ht8
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    have ez : z.val = x.val * 2 ^ t := by
      have : bits.val.toNat = t := by simp [ht]
      rw [ez, ey, this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U64.size, U64.numBits]
      omega
    step as ⟨h', eh⟩
    step as ⟨b', eb⟩
    have hN' : packNum (w.take (i.val + 1 - a.val)) = packNum (w.take k) + 256 ^ j * (x.val * 2 ^ t) := by
      rw [show i.val + 1 - a.val = k + 1 by omega, List.take_succ_eq_append_getElem hkw, packNum_append, List.length_take,
        min_eq_left hkw.le, show 23 * k = 8 * j + t by omega, pow_add, pow_mul, hx]
      simp [packNum]; ring
    refine spec_bind (pack_inner (bytes out.val) (packNum (w.take (i.val + 1 - a.val))) (23 * (i.val + 1 - a.val)) o h' b'
      ⟨j, by rw [h1, hN', spell_add], ?_, by dsimp only; omega, by dsimp only; omega⟩ (by simp only [bytes_length, packedLen] at *; omega)) ?_
    · rw [hN', Nat.add_mul_div_left _ _ (by positivity), eh, ez, h2]
    · rintro ⟨o', h'', b''⟩ h
      exact (spec_ok _).2 (Or.inl ⟨_, rfl, h⟩)
  · rintro it it' ⟨o, held, bits⟩ e h
    simp only [wire.pack_loop0.body, e, bind_tc_ok]
    rw [max_eq_right hab, ← hn, List.take_length] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨o, held, bits⟩ ⟨⟨j, h1, h2, h3, h4⟩, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    show (if bits > 0#i32 then _ else _) ⦃ _ ⦄
    have hl1 := congrArg List.length h1
    simp only [bytes_length, List.length_append, spell, List.length_map, List.length_range] at hl1
    split
    · have : packedLen w.length = j + 1 := by unfold packedLen; scalar_tac
      step as ⟨x, ex⟩
      step as ⟨o', eo⟩
      rw [eo, bytes_append, h1, pack_spell, this, spell_succ, ← h2, ex, List.append_assoc, ← cast_byte]; rfl
    · have : packedLen w.length = j := by unfold packedLen; scalar_tac
      exact (spec_ok _).2 (by rw [h1, pack_spell, this])
@[step] theorem packed_spec (v : Slice U32) (w : List Fq) (hw : Holds v.val w) (hl : w.length ≤ 2 ^ 27) :
    wire.packed v ⦃ r => bytes r.val = pack w ⦄ := by
  unfold wire.packed
  have := hw.length
  have := @usize_big
  step as ⟨n, hn⟩
  refine spec_mono (pack_spec _ v _ _ w (by simp) (by simp) (by simpa using hw)
    (by simp [alloc.vec.Vec.with_capacity, packedLen]; omega)) fun r h => by simpa [alloc.vec.Vec.with_capacity] using h
/-- The number with the digits `l` in base `β`, low end first. -/
def digitsNum (β : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x n => x + β * n) 0
theorem digitsNum_push (β : ℕ) (l : List ℕ) (x : ℕ) : digitsNum β (l ++ [x]) = digitsNum β l + β ^ l.length * x := by
  induction l with
  | nil => simp [digitsNum]
  | cons y l ih => simp only [digitsNum, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢; rw [ih]; ring
theorem digitsNum_lt {β : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < β) : digitsNum β l < β ^ l.length := by
  induction l with
  | nil => simp [digitsNum]
  | cons y l ih =>
    have h1 := h y (by simp); have h2 := ih fun x hx => h x (by simp [hx])
    simp only [digitsNum, List.foldr_cons, List.length_cons, pow_succ'] at h2 ⊢
    nlinarith
theorem digitsNum_inj {β : ℕ} : ∀ {l m : List ℕ}, l.length = m.length → (∀ x ∈ l, x < β) → (∀ x ∈ m, x < β) →
    digitsNum β l = digitsNum β m → l = m
  | [], [], _, _, _, _ => rfl
  | x :: l, y :: m, hl, h1, h2, h => by
    have hx := h1 x (by simp); have hy := h2 y (by simp)
    simp only [digitsNum, List.foldr_cons] at h
    have e := congrArg (· % β) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e
    subst e
    rw [digitsNum_inj (by simpa using hl) (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz]))
      (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h))]
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
theorem packNum_digits (v : List Fq) : packNum v = digitsNum (2 ^ 23) (v.map ZMod.val) := by
  induction v with
  | nil => rfl
  | cons x v ih => rw [packNum, ih]; rfl
theorem digits_spell (N j : ℕ) : digitsNum 256 ((spell N j).map Fin.val) = N % 256 ^ j := by
  induction j with
  | zero => simp [spell, digitsNum, Nat.mod_one]
  | succ j ih =>
    rw [spell_succ, List.map_append, List.map_singleton, digitsNum_push, ih, Nat.mod_pow_succ]
    simp [spell, _root_.Gyre.Party.byte]
/-- A string of the right length is the packing of `v` exactly if both spell one number. -/
theorem pack_eq_iff (v : List Fq) (c : Bytes) (hc : c.length = packedLen v.length) :
    pack v = c ↔ packNum v = digitsNum 256 (c.map Fin.val) := by
  have e : digitsNum 256 ((pack v).map Fin.val) = packNum v := by
    rw [pack_spell, digits_spell, Nat.mod_eq_of_lt ((packNum_lt v).trans_le (_root_.Gyre.Party.two_pow_le_packed _))]
  refine ⟨fun h => by rw [← h, e], fun h => List.map_injective_iff.2 Fin.val_injective
    (digitsNum_inj (β := 256) (by simp [pack_length, hc]) (by simp) (by simp) (e.trans h))⟩
/-- The first `j` bytes from place `i` spell `P` on `B` bits, and above it what is held. -/
def Read (b : List U8) (i P B : ℕ) (s : U64 × I32 × Usize) : Prop := ∃ j t : ℕ, s.2.2.val = i + j ∧ s.2.1.val = t ∧ 8 * j = B + t ∧
  s.1.val < 2 ^ t ∧ digitsNum 256 ((cut (bytes b) i j).map Fin.val) = P + 2 ^ B * s.1.val
theorem unpack_inner (b : Slice U8) (i P B : ℕ) (held : U64) (bits : I32) (next : Usize) (h : Read b.val i P B (held, bits, next))
    (h8 : bits.val < 31) (hb : 8 * i + B + 23 ≤ 8 * b.val.length) :
    wire.unpack_loop0_loop0 b held bits next ⦃ s => Read b.val i P B s ∧ 23 ≤ s.2.1.val ∧ s.2.1.val < 31 ⦄ := by
  unfold wire.unpack_loop0_loop0
  refine loop.spec_decr_nat (fun s : U64 × I32 × Usize => (31 - s.2.1.val).toNat) (fun s => Read b.val i P B s ∧ s.2.1.val < 31)
    _ _ _ ?_ ⟨h, h8⟩
  rintro ⟨held, bits, next⟩ ⟨⟨j, t, h1, h2, h3, h4, h5⟩, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6
  show wire.unpack_loop0_loop0.body b held bits next ⦃ _ ⦄
  unfold wire.unpack_loop0_loop0.body
  split
  · have h23 : bits.val < 23 := by scalar_tac
    have hj : i + j < b.val.length := by omega
    have ht : 2 ^ t ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
    step as ⟨x, ex⟩
    have hx : x.val < 256 := by scalar_tac
    have hm : x.val * 2 ^ t ≤ 255 * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    have ez : z.val = x.val * 2 ^ t := by
      have : bits.val.toNat = t := by simp [h2]
      rw [ez, ey, this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U64.size, U64.numBits]
      omega
    step as ⟨h', eh⟩
    have eh : h'.val = held.val + z.val := by
      rw [eh, core.num.U64.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨n', en⟩
    step as ⟨b', eb⟩
    refine ⟨⟨j + 1, t + 8, by dsimp only; omega, by dsimp only; omega, by omega, by dsimp only; rw [pow_add]; omega, ?_⟩,
      by omega, by omega⟩
    have : cut (bytes b.val) i (j + 1) = cut (bytes b.val) i j ++ [byte x] := by
      unfold cut
      rw [List.take_succ_eq_append_getElem (by simp; omega), ex]; simp [bytes, h1]
    have l : ((cut (bytes b.val) i j).map Fin.val).length = j := by simp [cut]; omega
    rw [this, List.map_append, List.map_singleton, digitsNum_push, h5, l, show (256 : ℕ) ^ j = 2 ^ (8 * j) by rw [pow_mul]; rfl, h3, pow_add]
    show _ = P + 2 ^ B * h'.val
    rw [eh, ez, byte_val]; ring
  · exact (spec_ok _).2 ⟨⟨j, t, h1, h2, h3, h4, h5⟩, by scalar_tac, h6⟩
theorem unpack_wipe (v : alloc.vec.Vec U32) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  have each (l : List U32) : zeroize.each (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes).zeroize l ⦃ _ => True ⦄ := by
    induction l with
    | nil => simp [zeroize.each]
    | cons x l ih =>
      unfold zeroize.each
      exact spec_bind (Pₘ := fun _ => True) ((spec_ok _).2 trivial) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
  exact spec_bind (each _) fun _ _ => (spec_ok _).2 trivial
@[step] theorem unpack_spec (b : Slice U8) (i n : Usize) (hn : n.val ≤ 2 ^ 27) :
    wire.unpack b i n ⦃ r => Option.Rel (fun v w => Holds v.val w) r (unpack (bytes b.val) i.val n.val) ⦄ := by
  have short (h : ¬ i.val + packedLen n.val ≤ b.val.length) : unpack (bytes b.val) i.val n.val = none :=
    Option.eq_none_iff_forall_ne_some.2 fun v hv => h (by simpa using (unpack_some hv).2.2)
  unfold wire.unpack wire.unpack_loop0
  dsimp only
  split
  · exact (spec_ok _).2 (by rw [short (by scalar_tac)]; exact .none)
  step as ⟨d, ed⟩
  step as ⟨p, ep⟩
  split
  · exact (spec_ok _).2 (by rw [short (by scalar_tac)]; exact .none)
  have hb : i.val + packedLen n.val ≤ b.val.length := by scalar_tac
  have hq := Mldsa.Q_val
  have := @usize_big
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × U64 × I32 × Usize × Bool) => s.1.val.length = k ∧
      (∀ x ∈ s.1.val, x.val < 2 ^ 23) ∧ (s.2.2.2.2 = true ↔ ∀ x ∈ s.1.val, x.val < q) ∧
      Read b.val i.val (digitsNum (2 ^ 23) (nats s.1.val)) (23 * k) (s.2.1, s.2.2.1, s.2.2.2.1) ∧ s.2.2.1.val < 8)
    (fun s => s.1.val.length = n.val ∧ (∀ x ∈ s.1.val, x.val < 2 ^ 23) ∧ (s.2.2 = true ↔ ∀ x ∈ s.1.val, x.val < q) ∧
      digitsNum 256 ((cut (bytes b.val) i.val (packedLen n.val)).map Fin.val) =
        digitsNum (2 ^ 23) (nats s.1.val) + 2 ^ (23 * n.val) * s.2.1.val) 0#usize n _ (by simp)
    ⟨rfl, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity],
      ⟨0, 0, rfl, rfl, rfl, by simp, by simp [cut, digitsNum, alloc.vec.Vec.with_capacity, nats]⟩, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨o, held, bits, next, ok1⟩ hk e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [wire.unpack_loop0.body, e, bind_tc_ok]
    refine spec_bind (unpack_inner b _ _ _ held bits next h4 (by omega) (by unfold packedLen at hb; omega)) ?_
    rintro ⟨held, bits, next⟩ ⟨⟨j, t, g1, g2, g3, g4, g5⟩, g6, g7⟩
    dsimp only at g1 g2 g3 g4 g5 g6 g7
    step as ⟨m, em⟩
    have em : m.val = 2 ^ 23 := by rw [em]; simp [U64.size, U64.numBits]
    step as ⟨y, ey⟩
    step as ⟨x, ex⟩
    have ex : x.val = held.val % 2 ^ 23 := by rw [ex, UScalar.cast_val_eq, ey, em]; simp; omega
    have key : (if x ≥ mldsa.ring.Q then ok false else ok ok1 : Result Bool) ⦃ c => c = true ↔ ok1 = true ∧ x.val < q ⦄ := by
      split <;> refine (spec_ok _).2 ?_ <;> simp only [q] <;> scalar_tac
    simp only [ct.open, bind_tc_ok, decide_eq_true_eq]
    refine spec_bind key fun c hc => ?_
    step as ⟨o', eo⟩
    step as ⟨h', eh⟩
    step as ⟨b', eb⟩
    have eh : h'.val = held.val / 2 ^ 23 := by rw [eh, Nat.shiftRight_eq_div_pow]
    refine ⟨_, rfl, by simp [eo, h1], ?_, ?_, ⟨j, t - 23, g1, by dsimp only; omega, by omega, ?_, ?_⟩, by dsimp only; omega⟩
    · intro z hz
      rcases List.mem_append.1 (eo ▸ hz) with c | c
      · exact h2 z c
      · rw [List.mem_singleton.1 c, ex]; omega
    · simp only [hc, h3, eo, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
    · show h'.val < _
      rw [eh, Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add, show t - 23 + 23 = t by omega]; exact g4
    · show _ = _ + _ * h'.val
      rw [g5, eo, nats_append, show nats [x] = [x.val] from rfl, digitsNum_push, nats_length, h1, ← pow_mul, Nat.mul_succ, pow_add,
        ex, eh, add_assoc, mul_assoc, ← mul_add, Nat.mod_add_div]
  · rintro it it' ⟨o, held, bits, next, ok1⟩ e ⟨h1, h2, h3, ⟨j, t, g1, g2, g3, g4, g5⟩, h5⟩
    dsimp only at h1 h2 h3 h5 g1 g2 g3 g4 g5
    simp only [wire.unpack_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, by rw [show packedLen n.val = j by unfold packedLen; omega]; exact g5⟩
  · rintro ⟨o, held, ok1⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hc : (cut (bytes b.val) i.val (packedLen n.val)).length = packedLen n.val := by simp [cut]; omega
    have bad (h : ¬ (ok1 = true ∧ held = 0#u64)) : unpack (bytes b.val) i.val n.val = none :=
      Option.eq_none_iff_forall_ne_some.2 fun v hv => h (by
        obtain ⟨l, e, -⟩ := unpack_some hv
        have lt := packNum_lt v
        rw [pack_eq_iff v _ (l ▸ hc), h4] at e
        rw [l] at lt
        have h0 : held.val = 0 := by
          by_contra c
          have : 2 ^ (23 * n.val) * 1 ≤ 2 ^ (23 * n.val) * held.val := Nat.mul_le_mul_left _ (by omega)
          omega
        rw [h0, mul_zero, add_zero, packNum_digits] at e
        have : Holds o.val v := (digitsNum_inj (by simp [l, h1]) (by simpa using fun x _ => val_lt_23 x)
          (by simpa [nats] using h2) e).symm
        exact ⟨h3.2 fun x hx => this.bound hx, UScalar.eq_of_val_eq h0⟩)
    simp only [ct.open, bind_tc_ok, decide_eq_true_eq]
    show (if ok1 = true then (if held = 0#u64 then ok (some o) else _) else _) ⦃ _ ⦄
    split_ifs with c1 c2
    · have hw := holds_of_bound (h3.1 c1)
      have l : (o.val.map fun x => (x.val : Fq)).length = n.val := by simp [h1]
      refine (spec_ok _).2 ?_
      rw [← l, unpack_pack_at _ _ _ ((pack_eq_iff _ _ (l ▸ hc)).2 ?_).symm (by simp; omega)]
      · exact .some hw
      · rw [l, h4, c2, packNum_digits, ← hw]; simp
    · exact spec_bind (unpack_wipe o) fun _ _ => (spec_ok _).2 (by rw [bad (by simp [c2])]; exact .none)
    · exact spec_bind (unpack_wipe o) fun _ _ => (spec_ok _).2 (by rw [bad (by simp [c1])]; exact .none)
@[step] theorem digest_at_spec (b : Slice U8) (i : Usize) (h : i.val + 64 ≤ b.val.length) :
    wire.digest_at b i ⦃ r => bytes r.val = cut (bytes b.val) i.val 64 ⦄ := by
  unfold wire.digest_at
  step*
  rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by scalar_tac), s2_post, s1_post, i_post]
  simp only [List.slice, cut, bytes_take, bytes_drop, Nat.add_sub_cancel_left]
@[step] theorem seed_at_spec (b : Slice U8) (i : Usize) (h : i.val + 32 ≤ b.val.length) :
    wire.seed_at b i ⦃ r => bytes r.val = cut (bytes b.val) i.val 32 ⦄ := by
  unfold wire.seed_at
  step*
  rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by scalar_tac), s2_post, s1_post, i_post]
  simp only [List.slice, cut, bytes_take, bytes_drop, Nat.add_sub_cancel_left]
theorem or_zero_iff (x y : U8) : (x ||| y) = 0#u8 ↔ x = 0#u8 ∧ y = 0#u8 := by
  simp only [UScalar.eq_equiv, UScalar.val_or]; exact Nat.or_eq_zero_iff
theorem xor_zero_iff (x y : U8) : (x ^^^ y) = 0#u8 ↔ x = y := by
  simp only [UScalar.eq_equiv, UScalar.val_xor]; exact Nat.xor_eq_zero_iff
@[step] theorem equal_spec (a b : Array U8 32#usize) : wire.equal a b ⦃ r => r = decide (a = b) ⦄ := by
  unfold wire.equal wire.equal_loop
  refine spec_bind (index_loop _ (fun k (g : U8) => g = 0#u8 ↔ ∀ j < k, a.val[j]! = b.val[j]!)
    (fun g => g = 0#u8 ↔ ∀ j < 32, a.val[j]! = b.val[j]!) 0#usize 32#usize 0#u8 (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' g hi e hg
    simp only [wire.equal_loop.body, e, bind_tc_ok]
    step*
    have e3 : i3 = i1 ^^^ i2 := UScalar.eq_of_val_eq i3_post
    have e4 : gap1 = g ||| i3 := UScalar.eq_of_val_eq gap1_post
    refine ⟨_, rfl, ?_⟩
    have hi' : i.val < 32 := by simpa using hi
    rw [e4, or_zero_iff, hg, e3, xor_zero_iff, i1_post, i2_post, ← getElem!_pos a.val i.val (by simpa using hi'),
      ← getElem!_pos b.val i.val (by simpa using hi')]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      exacts [h1 j c, h2]
    · intro h; exact ⟨fun j hj => h j (by omega), h _ (by omega)⟩
  · rintro it it' g e hg
    simp only [wire.equal_loop.body, e, bind_tc_ok]
    exact ⟨g, rfl, by simpa using hg⟩
  · intro g hg
    step*
    have ea : a = b ↔ ∀ j < 32, a.val[j]! = b.val[j]! := by
      constructor
      · rintro rfl; simp
      · intro h
        refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun j h1 h2 => ?_)
        have := h j (by simpa using h1)
        rwa [getElem!_pos _ j h1, getElem!_pos _ j h2] at this
    rw [r_post]; exact decide_eq_decide.2 (hg.trans ea.symm)
@[step] theorem wire_same_spec (a b : Array U8 64#usize) : wire.same a b ⦃ r => r = decide (a = b) ⦄ := by
  unfold wire.same wire.same_loop
  refine spec_bind (index_loop _ (fun k (g : U8) => g = 0#u8 ↔ ∀ j < k, a.val[j]! = b.val[j]!)
    (fun g => g = 0#u8 ↔ ∀ j < 64, a.val[j]! = b.val[j]!) 0#usize 64#usize 0#u8 (by scalar_tac) (by simp) ?_ ?_) ?_
  · rintro i it it' g hi e hg
    simp only [wire.same_loop.body, e, bind_tc_ok]
    step*
    have e3 : i3 = i1 ^^^ i2 := UScalar.eq_of_val_eq i3_post
    have e4 : gap1 = g ||| i3 := UScalar.eq_of_val_eq gap1_post
    refine ⟨_, rfl, ?_⟩
    have hi' : i.val < 64 := by simpa using hi
    rw [e4, or_zero_iff, hg, e3, xor_zero_iff, i1_post, i2_post, ← getElem!_pos a.val i.val (by simpa using hi'),
      ← getElem!_pos b.val i.val (by simpa using hi')]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      exacts [h1 j c, h2]
    · intro h; exact ⟨fun j hj => h j (by omega), h _ (by omega)⟩
  · rintro it it' g e hg
    simp only [wire.same_loop.body, e, bind_tc_ok]
    exact ⟨g, rfl, by simpa using hg⟩
  · intro g hg
    step*
    have ea : a = b ↔ ∀ j < 64, a.val[j]! = b.val[j]! := by
      constructor
      · rintro rfl; simp
      · intro h
        refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun j h1 h2 => ?_)
        have := h j (by simpa using h1)
        rwa [getElem!_pos _ j h1, getElem!_pos _ j h2] at this
    rw [r_post]; exact decide_eq_decide.2 (hg.trans ea.symm)
@[step] theorem put_parties_spec (out : alloc.vec.Vec U8) (l : Slice U32) (h : out.val.length + 1 + l.val.length ≤ Usize.max) :
    wire.put_parties out l ⦃ r => bytes r.val = bytes out.val ++ putParties (nats l.val) ⦄ := by
  unfold wire.put_parties wire.put_parties_loop
  step*
  refine spec_mono (index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out1.val ++ ((nats l.val).take k).map _root_.Gyre.Party.byte ∧
    o.val.length = out1.val.length + k)
    (fun o => bytes o.val = bytes out1.val ++ ((nats l.val).take l.val.length).map _root_.Gyre.Party.byte)
    0#usize (Slice.len l) out1 (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' o hi e ⟨ho, hl⟩
    simp only [wire.put_parties_loop.body, e, bind_tc_ok]
    have hi' : i.val < l.val.length := by simpa using hi
    have hb : o.val.length + 1 ≤ Usize.max := by rw [hl, out1_post]; simp; omega
    step as ⟨x1, hx1⟩
    step as ⟨x2, hx2⟩
    step as ⟨o2, ho2⟩
    refine ⟨_, rfl, ?_, by simp [ho2, hl]; omega⟩
    rw [ho2, bytes_append, ho, List.take_succ_eq_append_getElem (by simpa using hi')]
    simp [_root_.Gyre.Party.byte, byte, Fin.ext_iff, hx2, hx1, nats]
  · rintro it it' o e ⟨ho, -⟩
    simp only [wire.put_parties_loop.body, e, bind_tc_ok]
    exact ⟨o, rfl, by simpa using ho⟩
  · intro o ho
    rw [ho, out1_post, List.take_of_length_le (by simp)]
    simp [putParties, _root_.Gyre.Party.byte, byte, Fin.ext_iff, i1_post, nats]
theorem heads_succ (b : Bytes) (i n keep size : ℕ) :
    heads b i (n + 1) keep size = heads b i n keep size ++ cut b (i + n * size) keep := by
  simp [heads, List.range_succ, List.flatMap_append]
theorem slice_cut (b : List U8) (i j n : ℕ) (h : j = i + n) : bytes (List.slice i j b) = cut (bytes b) i n := by
  simp [h, List.slice, _root_.Gyre.Party.cut, bytes_take, bytes_drop]
/-- The list of parties at place `i` and the first `keep` bytes of each of their records of `size` bytes. -/
@[step] theorem put_unsigned_spec (out : alloc.vec.Vec U8) (b : Slice U8) (i keep size : Usize) (hi : i.val < b.val.length)
    (hk : keep.val ≤ size.val)
    (hb : i.val + 1 + (bytes b.val).getD i.val 0 + (bytes b.val).getD i.val 0 * size.val ≤ b.val.length)
    (hl : out.val.length + b.val.length ≤ Usize.max) :
    wire.put_unsigned out b i keep size ⦃ r =>
      let count := ((bytes b.val).getD i.val 0).val
      r.1.val = i.val + 1 + count + count * size.val ∧ bytes r.2.val = bytes out.val ++ cut (bytes b.val) i.val (1 + count) ++
        heads (bytes b.val) (i.val + 1 + count) count keep.val size.val ⦄ := by
  unfold wire.put_unsigned wire.put_unsigned_loop
  have hg : ((bytes b.val).getD i.val 0).val = (b.val[i.val]).val := by
    simp [bytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  step as ⟨x, ex⟩
  step as ⟨n, en⟩
  have en : n.val = ((bytes b.val).getD i.val 0).val := by rw [hg, en, ex]; simp
  rw [← en] at hb ⊢
  step as ⟨j, ej⟩
  step as ⟨a, ea⟩
  step as ⟨s, es, ls⟩
  have ls : s.val.length = 1 + n.val := by scalar_tac
  step as ⟨o1, e1⟩
  have l1 : o1.val.length = out.val.length + (1 + n.val) := by rw [e1, List.length_append, ls]
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U8) =>
      bytes o.val = bytes o1.val ++ heads (bytes b.val) a.val k keep.val size.val ∧ o.val.length ≤ o1.val.length + k * size.val)
    (fun o => bytes o.val = bytes o1.val ++ heads (bytes b.val) a.val n.val keep.val size.val) 0#usize n o1 (by simp)
    (by simp [heads]) ?_ ?_) ?_
  · rintro k it it' o hk' e ⟨ho, hol⟩
    simp only [wire.put_unsigned_loop.body, e, bind_tc_ok]
    have h1 : (k.val + 1) * size.val ≤ n.val * size.val := Nat.mul_le_mul_right _ hk'
    rw [Nat.succ_mul] at h1
    step as ⟨x1, e1⟩
    step as ⟨x2, e2⟩
    step as ⟨x3, e3⟩
    step as ⟨x4, e4⟩
    step as ⟨x5, e5⟩
    step as ⟨s, es, ls⟩
    have ls : s.val.length = keep.val := by scalar_tac
    step as ⟨o2, eo⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [eo, bytes_append, ho, heads_succ, es, List.append_assoc, slice_cut _ _ _ keep.val (by omega), e2, e1]
    · rw [eo, List.length_append, Nat.succ_mul]; omega
  · rintro it it' o e ⟨ho, -⟩
    simp only [wire.put_unsigned_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨o, rfl, ho⟩
  · intro o ho
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    refine ⟨by omega, ?_⟩
    rw [ho, e1, bytes_append, es, slice_cut _ _ _ (1 + n.val) (by omega), show a.val = i.val + 1 + n.val by omega]
@[step] theorem put_heads_spec (out : alloc.vec.Vec U8) (b : Slice U8) (i keep size : Usize) (hi : i.val ≤ b.val.length)
    (hs : 0 < size.val) (hk : keep.val ≤ size.val) (hl : out.val.length + b.val.length ≤ Usize.max) :
    wire.put_heads out b i keep size ⦃ r =>
      bytes r.val = bytes out.val ++ heads (bytes b.val) i.val ((b.val.length - i.val) / size.val) keep.val size.val ⦄ := by
  unfold wire.put_heads wire.put_heads_loop
  step as ⟨d, hd⟩
  step as ⟨n, hn⟩
  have hn : n.val = (b.val.length - i.val) / size.val := by rw [hn, hd]; simp
  have hm : n.val * size.val ≤ b.val.length - i.val := by rw [hn]; exact Nat.div_mul_le_self _ _
  rw [← hn]
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ heads (bytes b.val) i.val k keep.val size.val ∧
      o.val.length ≤ out.val.length + k * size.val) _ 0#usize n out (by simp) (by simp [heads]) ?_ ?_
  · rintro k it it' o hk' e ⟨ho, hol⟩
    simp only [wire.put_heads_loop.body, e, bind_tc_ok]
    have h1 : (k.val + 1) * size.val ≤ b.val.length - i.val := le_trans (Nat.mul_le_mul_right _ hk') hm
    rw [Nat.succ_mul] at h1
    step as ⟨x1, e1⟩
    step as ⟨x2, e2⟩
    step as ⟨x3, e3⟩
    step as ⟨x4, e4⟩
    step as ⟨x5, e5⟩
    step as ⟨s, es, ls⟩
    have ls : s.val.length = keep.val := by scalar_tac
    step as ⟨o2, eo⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [eo, bytes_append, ho, heads_succ, es, List.append_assoc, slice_cut _ _ _ keep.val (by omega), e2, e1]
    · rw [eo, List.length_append, Nat.succ_mul]; omega
  · rintro it it' o e ⟨ho, -⟩
    simp only [wire.put_heads_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨o, rfl, ho⟩
@[step] theorem numbers_spec (n : Usize) (h : n.val < 2 ^ 32 - 1) : wire.numbers n ⦃ r => nats r.val = upTo n.val ⦄ := by
  unfold wire.numbers wire.numbers_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => nats o.val = upTo k ∧ o.val.length = k) _ 0#usize n _ (by simp)
    (by simp [upTo, nats]) ?_ ?_
  · rintro i it it' o hi e ⟨ho, hl⟩
    simp only [wire.numbers_loop.body, e, bind_tc_ok]
    have := @usize_big
    have hb : o.val.length + 1 ≤ Usize.max := by omega
    step*
    refine ⟨_, rfl, ?_, by simp [out1_post, hl]⟩
    rw [out1_post, nats_append, ho]
    simp only [upTo, List.range'_concat, nats, List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
    rw [i2_post, i1_post]; simp; scalar_tac
  · rintro it it' o e ⟨ho, -⟩
    simp only [wire.numbers_loop.body, e, bind_tc_ok]
    exact ⟨o, rfl, ho⟩
/-- The place of a party in a list without repeats, or the list's length. -/
@[step] theorem place_spec (l : Slice U32) (x : U32) (h : (nats l.val).Nodup) :
    wire.place l x ⦃ r => r.val = (nats l.val).idxOf x.val ⦄ := by
  unfold wire.place wire.place_loop
  refine spec_mono (index_loop _ (fun k (f : Usize) => f.val = if x.val ∈ (nats l.val).take k then (nats l.val).idxOf x.val else l.val.length)
    (fun f => f.val = if x.val ∈ (nats l.val).take l.val.length then (nats l.val).idxOf x.val else l.val.length)
    0#usize (Slice.len l) (Slice.len l) (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' f hi e hf
    simp only [wire.place_loop.body, e, bind_tc_ok]
    have hi' : i.val < l.val.length := by simpa using hi
    have hm : x.val ∈ (nats l.val).take (i.val + 1) ↔ x.val ∈ (nats l.val).take i.val ∨ (nats l.val)[i.val]'(by simpa using hi') = x.val := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi'), List.mem_append, List.mem_singleton, eq_comm]
    step*
    · rename_i c
      refine ⟨_, rfl, ?_⟩
      have : (nats l.val)[i.val]'(by simpa using hi') = x.val := by simp [nats, ← i1_post, c]
      rw [if_pos (hm.2 (Or.inr this)), ← this, h.idxOf_getElem]
    · rename_i c
      refine ⟨_, rfl, ?_⟩
      have : (nats l.val)[i.val]'(by simpa using hi') ≠ x.val := by
        intro e; apply c; apply UScalar.eq_of_val_eq; simpa [nats, i1_post] using e
      rw [hf]; congr 1; exact propext (by rw [hm]; simp [this])
  · rintro it it' f e hf
    simp only [wire.place_loop.body, e, bind_tc_ok]
    exact ⟨f, rfl, by simpa using hf⟩
  · intro f hf
    rw [hf, List.take_of_length_le (by simp)]
    split_ifs with c
    · rfl
    · rw [List.idxOf_eq_length_iff.2 c, nats_length]
/-- In any list, the place is the length exactly when the party is absent. -/
theorem place_absent (l : Slice U32) (x : U32) : wire.place l x ⦃ r => (r.val = l.val.length ↔ x.val ∉ nats l.val) ∧
    r.val ≤ l.val.length ⦄ := by
  unfold wire.place wire.place_loop
  refine spec_mono (index_loop _ (fun k (f : Usize) => (f.val = l.val.length ↔ x.val ∉ (nats l.val).take k) ∧ f.val ≤ l.val.length)
    (fun f => (f.val = l.val.length ↔ x.val ∉ (nats l.val).take l.val.length) ∧ f.val ≤ l.val.length)
    0#usize (Slice.len l) (Slice.len l) (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' f hi e hf
    simp only [wire.place_loop.body, e, bind_tc_ok]
    have hi' : i.val < l.val.length := by simpa using hi
    have hm : x.val ∈ (nats l.val).take (i.val + 1) ↔ x.val ∈ (nats l.val).take i.val ∨ (nats l.val)[i.val]'(by simpa using hi') = x.val := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi'), List.mem_append, List.mem_singleton, eq_comm]
    step*
    · rename_i c
      refine ⟨_, rfl, ?_, by omega⟩
      have : (nats l.val)[i.val]'(by simpa using hi') = x.val := by simp [nats, ← i1_post, c]
      simp only [hm, this, or_true, not_true_eq_false, iff_false]; omega
    · rename_i c
      refine ⟨_, rfl, ?_, hf.2⟩
      have : (nats l.val)[i.val]'(by simpa using hi') ≠ x.val := by
        intro e; apply c; apply UScalar.eq_of_val_eq; simpa [nats, i1_post] using e
      rw [hf.1, hm]; simp [this]
  · rintro it it' f e hf
    simp only [wire.place_loop.body, e, bind_tc_ok]
    exact ⟨f, rfl, by simpa using hf⟩
  · intro f hf
    rwa [List.take_of_length_le (by simp)] at hf
theorem chain_step (L : List ℕ) (k : ℕ) (hk : k < L.length) :
    List.IsChain (· < ·) (0 :: L.take (k + 1)) ↔ List.IsChain (· < ·) (0 :: L.take k) ∧ (if k = 0 then 0 else L[k - 1]!) < L[k]! := by
  rw [List.take_succ_eq_append_getElem hk, ← List.cons_append, List.isChain_append]
  have hl : (0 :: L.take k).getLast? = some (if k = 0 then 0 else L[k - 1]!) := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · simp
    · rw [List.getLast?_cons, List.getLast?_take]
      simp [Nat.ne_of_gt hp, getElem!_pos L (k - 1) (by omega), List.getElem?_eq_getElem (show k - 1 < L.length by omega)]
  simp [hl, getElem!_pos L k hk]
theorem chain_zero_iff (L : List ℕ) : List.IsChain (· < ·) (0 :: L) ↔ L.Pairwise (· < ·) ∧ ∀ x ∈ L, 0 < x := by
  rw [List.isChain_iff_pairwise, List.pairwise_cons, and_comm]
@[step] theorem parties_at_spec (b : Slice U8) (i : Usize) (within : Slice U32) :
    wire.parties_at b i within ⦃ r => r.map (nats ·.val) = parties (bytes b.val) i.val (nats within.val) ⦄ := by
  unfold wire.parties_at wire.parties_at_loop
  dsimp only
  split
  · have : ¬ i.val < b.val.length := by scalar_tac
    refine (spec_ok _).2 ?_
    rw [Option.map_none]; unfold parties; dsimp only; rw [if_neg (fun h => this (by simpa using h.1))]
  have hi : i.val < b.val.length := by scalar_tac
  have hg : (bytes b.val).getD i.val 0 = byte (b.val[i.val]) := by
    simp [bytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  step*
  · -- the count does not fit
    have : ¬ ((cut (bytes b.val) (i.val + 1) ((bytes b.val).getD i.val 0).val).map Fin.val).length = ((bytes b.val).getD i.val 0).val := by
      simp only [List.length_map, _root_.Gyre.Party.cut, List.length_take, List.length_drop, bytes_length, hg, byte_val]
      scalar_tac
    rw [Option.map_none]; unfold parties; dsimp only; rw [if_neg (fun h => this h.2.1)]
  -- the count fits
  have hc : (b.val[i.val]).val ≤ b.val.length - i.val - 1 := by
    have : ¬ i3.val < i5.val := by scalar_tac
    rw [i3_post, i2_post, i5_post, i4_post] at this; simp at this; scalar_tac
  have h7 : i7.val = (b.val[i.val]).val := by rw [i7_post, i6_post]; simp
  have hc256 : (b.val[i.val]).val < 256 := by scalar_tac
  set c := (b.val[i.val]).val with hcdef
  set L : List ℕ := ((b.val.drop (i.val + 1)).take c).map (·.val) with hL
  have hLl : L.length = c := by simp [hL]; omega
  have hLk (k : ℕ) (hk : k < c) : L[k]! = (b.val[i.val + 1 + k]'(by omega)).val := by
    rw [getElem!_pos L k (by omega)]; simp [hL, List.getElem_drop, add_comm]
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × U32 × Bool) => nats s.1.val = L.take k ∧ s.1.val.length = k ∧
      s.2.1.val = (if k = 0 then 0 else L[k - 1]!) ∧
      (s.2.2 = true ↔ List.IsChain (· < ·) (0 :: L.take k) ∧ ∀ x ∈ L.take k, x ∈ nats within.val))
    (fun r : alloc.vec.Vec U32 × Bool => nats r.1.val = L ∧ (r.2 = true ↔ List.IsChain (· < ·) (0 :: L) ∧ ∀ x ∈ L, x ∈ nats within.val))
    0#usize i7 _ (by simp) (by simp [nats]) ?_ ?_) ?_
  · rintro k it it' ⟨o, last, ok1⟩ hk e ⟨h1, h2, h3, h4⟩
    simp only [wire.parties_at_loop.body, e, bind_tc_ok]
    have hk' : k.val < c := h7 ▸ hk
    have := @usize_big
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨party, hp⟩
    have hpv : party.val = L[k.val]! := by rw [hLk _ hk', hp, ha3]; simp [ha2, ha1, add_assoc]
    have hch := chain_step L k.val (by omega)
    have htake : L.take (k.val + 1) = L.take k.val ++ [L[k.val]!] := by
      rw [List.take_succ_eq_append_getElem (by omega), getElem!_pos L k.val (by omega)]
    split
    · rename_i hle
      have hb : o.val.length + 1 ≤ Usize.max := by rw [h2]; omega
      step as ⟨o2, ho2⟩
      refine ⟨_, rfl, ?_, by simp [ho2, h2], ?_, ?_⟩
      · rw [ho2, nats_append, h1, htake]; simp [nats, hpv]
      · simp [hpv]
      · simp only [Bool.false_eq_true, false_iff, hch, ← h3, ← hpv]; scalar_tac
    · rename_i hle
      step with place_absent within party as ⟨a4, ha4⟩
      have hb : o.val.length + 1 ≤ Usize.max := by rw [h2]; omega
      split
      · rename_i e4
        step as ⟨o2, ho2⟩
        refine ⟨_, rfl, ?_, by simp [ho2, h2], ?_, ?_⟩
        · rw [ho2, nats_append, h1, htake]; simp [nats, hpv]
        · simp [hpv]
        · have : party.val ∉ nats within.val := ha4.1 (by scalar_tac)
          simp only [Bool.false_eq_true, false_iff, htake, List.mem_append, List.mem_singleton, not_and, not_forall]
          intro _; exact ⟨_, Or.inr rfl, hpv ▸ this⟩
      · rename_i e4
        step as ⟨o2, ho2⟩
        refine ⟨_, rfl, ?_, by simp [ho2, h2], ?_, ?_⟩
        · rw [ho2, nats_append, h1, htake]; simp [nats, hpv]
        · simp [hpv]
        · have hin : party.val ∈ nats within.val := by
            by_contra hn; exact e4 (UScalar.eq_of_val_eq (by rw [ha4.mpr hn]; simp))
          have hlt : (if k.val = 0 then 0 else L[k.val - 1]!) < L[k.val]! := by rw [← h3, ← hpv]; scalar_tac
          rw [h4, hch, htake]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨a, b'⟩; exact ⟨⟨a, hlt⟩, fun x hx => hx.elim (b' x) (fun h => h ▸ hpv ▸ hin)⟩
          · rintro ⟨⟨a, -⟩, b'⟩; exact ⟨a, fun x hx => b' x (Or.inl hx)⟩
  · rintro it it' ⟨o, last, ok1⟩ e ⟨h1, -, -, h4⟩
    simp only [wire.parties_at_loop.body, e, bind_tc_ok]
    rw [h7, ← hLl, List.take_of_length_le le_rfl] at h1 h4
    exact ⟨_, rfl, h1, h4⟩
  · rintro ⟨o, ok1⟩ ⟨h1, h4⟩
    have hcnt : ((bytes b.val).getD i.val 0).val = c := by rw [hg, byte_val]
    have hcut : (cut (bytes b.val) (i.val + 1) ((bytes b.val).getD i.val 0).val).map Fin.val = L := by
      rw [hcnt]; simp [_root_.Gyre.Party.cut, hL, bytes, List.map_take, List.map_drop, Function.comp_def]
    unfold parties; dsimp only
    rw [hcut, hcnt]
    show (if ok1 = true then ok (some o) else ok none) ⦃ r => _ ⦄
    by_cases hok : ok1 = true
    · rw [if_pos hok]
      refine (spec_ok _).2 ?_
      obtain ⟨hc1, hc2⟩ := h4.1 hok
      rw [chain_zero_iff] at hc1
      rw [if_pos ⟨by simpa using hi, hLl, hc1.1, fun x hx => ⟨hc1.2 x hx, hc2 x hx⟩⟩]
      simp [h1]
    · rw [if_neg hok]
      refine (spec_ok _).2 ?_
      rw [if_neg, Option.map_none]
      rintro ⟨-, -, hp, hw⟩
      exact hok (h4.2 ⟨(chain_zero_iff L).2 ⟨hp, fun x hx => (hw x hx).1⟩, fun x hx => (hw x hx).2⟩)
end Refine.Gyre
