-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Oracle
import Rust.FlatVerifyRegistered.Funs.Keys
/-! # The packed rows and the packed pair of a key -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Aggregate.Oracle Refine.Flat aggregate_flat_verify_registered
open Common (Bytes)

theorem set_get (l : List U8) {i : ℕ} (x : U8) (j : ℕ) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst j; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem cast8 {ty : UScalarTy} (x : UScalar ty) : (UScalar.cast .U8 x).val = x.val % 256 := by rw [UScalar.cast_val_eq]; rfl
theorem vec_get (v : alloc.vec.Vec U8) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]

/-! ## Rows -/

/-- The place of value i of the polynomial in row k and column m. -/
def keyPlace (k m i : ℕ) : ℕ := (16 * m + i % 32 / 2) * 288 + 48 * k + 3 * (i % 2 * 8 + i / 32)
/-- The number in three bytes from place a. -/
def threeAt (b : List U8) (a : ℕ) : ℕ := b[a]!.val + 256 * b[a + 1]!.val + 65536 * b[a + 2]!.val
theorem threeAt_congr {b w : List U8} {a : ℕ} (h : ∀ d < 3, b[a + d]! = w[a + d]!) : threeAt b a = threeAt w a := by
  rw [threeAt, threeAt, h 1 (by omega), h 2 (by omega), (show b[a]! = w[a]! from h 0 (by omega))]

theorem keyPlace_place {k m i u : ℕ} (hk : k < 6) (hm : m < 6) (hi : i < 256) (hu : u < 3) :
    (keyPlace k m i + u) % 288 / 48 = k ∧ (keyPlace k m i + u) / 4608 = m ∧ keyPlace k m i + u < 27648 := by
  obtain ⟨x, hx, e⟩ : ∃ x < 48, 3 * (i % 2 * 8 + i / 32) + u = x := ⟨_, by omega, rfl⟩
  obtain ⟨y, hy, e'⟩ : ∃ y < 16, i % 32 / 2 = y := ⟨_, by omega, rfl⟩
  rw [keyPlace, Nat.add_assoc, e, e']
  omega
theorem keyPlace_apart {k m i j u v : ℕ} (hi : i < 256) (hj : j < 256) (hu : u < 3) (hv : v < 3) (h : i ≠ j) :
    keyPlace k m i + u ≠ keyPlace k m j + v := by
  intro e
  have split : ∀ i < 256, ∃ a < 8, ∃ b < 16, ∃ c < 2, i = 32 * a + 2 * b + c ∧ i / 32 = a ∧ i % 32 / 2 = b ∧ i % 2 = c :=
    fun i hi => ⟨i / 32, by omega, i % 32 / 2, by omega, i % 2, by omega, by omega, rfl, rfl, rfl⟩
  obtain ⟨a, ha, b, hb, c, hc, e0, e1, e2, e3⟩ := split i hi
  obtain ⟨a', ha', b', hb', c', hc', f0, f1, f2, f3⟩ := split j hj
  rw [keyPlace, keyPlace, e1, e2, e3, f1, f2, f3] at e
  clear e1 e2 e3 f1 f2 f3 split
  obtain rfl : b = b' := by omega
  obtain rfl : c = c' := by omega
  omega

theorem row_at_spec (k m i : Usize) (hk : k.val < 6) (hm : m.val < 6) (hi : i.val < 256) :
    keys.row_at k m i ⦃ r => r.val = keyPlace k.val m.val i.val ⦄ := by
  unfold keys.row_at keys.ROW_BLOCK mldsa.K
  step*
  simp only [keyPlace, *]

theorem put_entry_spec (rows : Slice U8) (k m : Usize) (p : Array U32 256#usize) (hk : k.val < 6) (hm : m.val < 6)
    (hl : 27648 ≤ rows.length) (hp : ∀ i < 256, p.val[i]!.val < 2 ^ 24) : keys.put_entry rows k m p ⦃ r =>
      r.length = rows.length ∧ (∀ i < 256, threeAt r.val (keyPlace k.val m.val i) = p.val[i]!.val) ∧
        ∀ a, ¬ (a % 288 / 48 = k.val ∧ a / 4608 = m.val) → r.val[a]! = rows.val[a]! ⦄ := by
  unfold keys.put_entry keys.put_entry_loop
  refine Rust.range_loop _ 256 (fun n (r : Slice U8) => r.length = rows.length ∧
    (∀ i < n, threeAt r.val (keyPlace k.val m.val i) = p.val[i]!.val) ∧
    ∀ a, ¬ (a % 288 / 48 = k.val ∧ a / 4608 = m.val) → r.val[a]! = rows.val[a]!) _ _ _ (by simp [mldsa.N]) (by simp)
    (by simp) ?_ ?_
  · intro i it it' s hi e ⟨h1, h2, h3⟩
    simp only [keys.put_entry_loop.body, e, bind_tc_ok, lift]
    step with row_at_spec k m i hk hm hi as ⟨a, ha⟩
    have hs : a.val + 2 < s.val.length := by
      have := (keyPlace_place hk hm hi (u := 2) (by omega)).2.2
      simp only [Slice.length] at h1 hl; omega
    step as ⟨x, hx⟩
    step as ⟨s1, e1⟩
    step as ⟨x', hx'⟩
    step as ⟨y, hy⟩
    step as ⟨a1, ha1⟩
    step as ⟨s2, e2⟩
    step as ⟨x'', hx''⟩
    step as ⟨z, hz⟩
    step as ⟨a2, ha2⟩
    step as ⟨s3, e3⟩
    have g : ∀ j, s3.val[j]! = if j = a.val + 2 then UScalar.cast .U8 z else if j = a.val + 1 then UScalar.cast .U8 y
        else if j = a.val then UScalar.cast .U8 x else s.val[j]! := fun j => by
      rw [e3, e2, e1]
      simp only [Slice.set_val_eq, ha1, ha2]
      rw [set_get _ _ _ (by simp; omega), set_get _ _ _ (by simp; omega), set_get _ _ _ (by omega)]
    have hv := hp i.val hi
    have ev : p.val[i.val]! = x := by rw [hx, getElem!_pos]
    refine ⟨_, rfl, by simp [e3, e2, e1, ← h1], fun j hj => ?_, fun b hb => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [← h2 j c]
        refine threeAt_congr fun d hd => ?_
        have : ∀ u < 3, keyPlace k.val m.val j + d ≠ a.val + u := fun u hu => by
          rw [ha]; exact keyPlace_apart (by omega) hi hd hu (by omega)
        rw [g, if_neg (this 2 (by omega)), if_neg (this 1 (by omega)), if_neg (c := _ = a.val) (this 0 (by omega))]
      · rw [threeAt, ← ha, g, g, g, if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl, if_pos rfl,
          cast8, cast8, cast8, hy, hz, hx', hx'', ← hx, ev]
        rw [ev] at hv
        simp only [Nat.shiftRight_eq_div_pow]
        omega
    · have : ∀ u < 3, b ≠ a.val + u := fun u hu c => by
        have := keyPlace_place hk hm hi hu
        rw [← ha, ← c] at this
        exact hb ⟨this.1, this.2.1⟩
      rw [g, if_neg (this 2 (by omega)), if_neg (this 1 (by omega)), if_neg (c := _ = a.val) (this 0 (by omega)), h3 b hb]
  · intro it s e hI
    simp only [keys.put_entry_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem put_row_spec (rows : Slice U8) (k : Usize) (a : Array (Array U32 256#usize) 5#usize) (t : Array U32 256#usize)
    (v : ℕ → ℕ → ℕ) (hk : k.val < 6) (hl : 27648 ≤ rows.length) (hv : ∀ m < 6, ∀ i < 256, v m i < 2 ^ 24)
    (ha : ∀ m < 5, ∀ i < 256, a.val[m]!.val[i]!.val = v m i) (ht : ∀ i < 256, t.val[i]!.val = v 5 i) :
    keys.put_row rows k a t ⦃ r => r.length = rows.length ∧ (∀ m < 6, ∀ i < 256, threeAt r.val (keyPlace k.val m i) = v m i) ∧
      ∀ b, b % 288 / 48 ≠ k.val → r.val[b]! = rows.val[b]! ⦄ := by
  have next : ∀ (s : Slice U8) (m : Usize) (p : Array U32 256#usize), m.val < 6 → (∀ i < 256, p.val[i]!.val = v m i) →
      (s.length = rows.length ∧ (∀ j < m.val, ∀ i < 256, threeAt s.val (keyPlace k.val j i) = v j i) ∧
        ∀ b, b % 288 / 48 ≠ k.val → s.val[b]! = rows.val[b]!) → keys.put_entry s k m p ⦃ r => r.length = rows.length ∧
      (∀ j < m.val + 1, ∀ i < 256, threeAt r.val (keyPlace k.val j i) = v j i) ∧
        ∀ b, b % 288 / 48 ≠ k.val → r.val[b]! = rows.val[b]! ⦄ := by
    intro s m p hm hp ⟨h1, h2, h3⟩
    refine spec_mono (put_entry_spec s k m p hk hm (by omega) fun i hi => by rw [hp i hi]; exact hv _ hm i hi) fun r ⟨g1, g2, g3⟩ =>
      ⟨g1.trans h1, fun j hj i hi => ?_, fun b hb => (g3 b fun c => hb c.1).trans (h3 b hb)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [← h2 j c i hi]
      exact threeAt_congr fun d hd => g3 (keyPlace k.val j i + d) fun e => by have := keyPlace_place hk (m := j) (by omega) hi hd; omega
    · rw [g2 i hi, hp i hi]
  have l5 : mldsa.L.val = 5 := by simp [mldsa.L]
  unfold keys.put_row keys.put_row_loop
  refine spec_bind (Rust.range_loop _ 5 (fun n (s : Slice U8) => s.length = rows.length ∧
    (∀ j < n, ∀ i < 256, threeAt s.val (keyPlace k.val j i) = v j i) ∧ ∀ b, b % 288 / 48 ≠ k.val → s.val[b]! = rows.val[b]!)
    (fun s => s.length = rows.length ∧
    (∀ j < 5, ∀ i < 256, threeAt s.val (keyPlace k.val j i) = v j i) ∧ ∀ b, b % 288 / 48 ≠ k.val → s.val[b]! = rows.val[b]!)
    _ _ l5 (by simp) (by simp) ?_ ?_) fun s hs => ?_
  · intro m it it' s hm e hI
    simp only [keys.put_row_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step with next s m p (by omega) (fun i hi => by rw [← ha _ hm i hi, hp, getElem!_pos a.val]) hI as ⟨r, g⟩
    exact ⟨_, rfl, by assumption, by assumption, by assumption⟩
  · intro it s e hI
    simp only [keys.put_row_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · simpa only [l5] using next s mldsa.L t (by omega) (l5 ▸ ht) (l5 ▸ hs)

theorem pack_rows_spec (a : Array (Array (Array U32 256#usize) 5#usize) 6#usize) (t : Array (Array U32 256#usize) 6#usize)
    (v : ℕ → ℕ → ℕ → ℕ) (hv : ∀ k < 6, ∀ m < 6, ∀ i < 256, v k m i < 2 ^ 24)
    (ha : ∀ k < 6, ∀ m < 5, ∀ i < 256, a.val[k]!.val[m]!.val[i]!.val = v k m i)
    (ht : ∀ k < 6, ∀ i < 256, t.val[k]!.val[i]!.val = v k 5 i) : keys.pack_rows a t ⦃ r => r.val.length = 27712 ∧
      ∀ k < 6, ∀ m < 6, ∀ i < 256, threeAt r.val (keyPlace k m i) = v k m i ⦄ := by
  unfold keys.pack_rows keys.ROW_BLOCK keys.ROW_BLOCKS keys.SPARE mldsa.L mldsa.N keys.pack_rows_loop
  have k6 : mldsa.K.val = 6 := by simp [mldsa.K]
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have e5 : i5.val = 27712 := by simp [*]
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 i5 rfl as ⟨z, hz⟩
  refine Rust.range_loop _ 6 (fun n (r : alloc.vec.Vec U8) => r.val.length = 27712 ∧
    ∀ k < n, ∀ m < 6, ∀ i < 256, threeAt r.val (keyPlace k m i) = v k m i) _ _ _ k6 (by simp) ⟨by rw [hz, List.length_replicate, e5], by simp⟩ ?_ ?_
  · intro k it it' s hk e ⟨g1, g2⟩
    simp only [keys.pack_rows_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step with put_row_spec s.slice k p q (v k) hk (g1 ▸ by decide : 27648 ≤ s.val.length) (hv _ hk)
      (fun m hm i hi => by rw [← ha _ hk m hm i hi, hp, getElem!_pos a.val])
      (fun i hi => by rw [← ht _ hk i hi, hq, getElem!_pos t.val]) as ⟨r, r1, r2, r3⟩
    refine ⟨_, rfl, r1.trans g1, fun j hj m hm i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [← g2 j c m hm i hi]
      exact threeAt_congr fun d hd => r3 (keyPlace j m i + d) (by have := keyPlace_place (k := j) (by omega) hm hi hd; omega)
    · exact r2 m hm i hi
  · intro it s e hI
    simp only [keys.pack_rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem key_value_spec (key : keys.Key) (k m i : Usize) (hk : k.val < 6) (hm : m.val < 6) (hi : i.val < 256)
    (hl : 27648 ≤ key.rows.val.length) : key.value k m i ⦃ x => x.val = threeAt key.rows.val (keyPlace k.val m.val i.val) ⦄ := by
  unfold keys.Key.value
  step with row_at_spec k m i hk hm hi as ⟨a, ha⟩
  have hs : a.val + 2 < 27648 := ha ▸ (keyPlace_place hk hm hi (u := 2) (by omega)).2.2
  step with vec_get key.rows a (by omega) as ⟨x, hx⟩
  step as ⟨a1, h1⟩
  step with vec_get key.rows a1 (by omega) as ⟨y, hy⟩
  step as ⟨a2, h2⟩
  step with vec_get key.rows a2 (by omega) as ⟨z, hz⟩
  rw [Rust.u32_from_le, threeAt, ← ha, ← h1, ← h2, ← hx, ← hy, ← hz]
  simp [Rust.number, Rust.bytes, Nat.ofDigits]
  ring

/-! ## The pair -/

/-- The number in five bytes from place a. -/
def five (b : List U8) (a : ℕ) : ℕ :=
  b[a]!.val + 2 ^ 8 * b[a + 1]!.val + 2 ^ 16 * b[a + 2]!.val + 2 ^ 24 * b[a + 3]!.val + 2 ^ 32 * b[a + 4]!.val
/-- The value in lane l of half h of a block. -/
def lane (b : List U8) (block h l : ℕ) : ℕ :=
  five b (82 * block + 40 * h + 5 * l) + 2 ^ 40 * (b[82 * block + 80 + h]!.val.testBit l).toNat
theorem five_congr {b w : List U8} {a : ℕ} (h : ∀ d < 5, b[a + d]! = w[a + d]!) : five b a = five w a := by
  rw [five, five, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), (show b[a]! = w[a]! from h 0 (by omega))]
/-- The places of half h of a block. -/
def InHalf (block h a : ℕ) : Prop := 82 * block + 40 * h ≤ a ∧ a < 82 * block + 40 * h + 40 ∨ a = 82 * block + 80 + h
theorem lane_congr {b w : List U8} {block h l : ℕ} (hl : l < 8) (e : ∀ a, InHalf block h a → b[a]! = w[a]!) :
    lane b block h l = lane w block h l := by
  rw [lane, lane, five_congr fun d hd => e _ (by unfold InHalf; omega), e _ (by unfold InHalf; omega)]

theorem blocks_eq : keys.MATRIX_BLOCKS = ok 512#usize := by
  unfold keys.MATRIX_BLOCKS matrix.DEGREE
  rfl

theorem put_half_spec (b : Slice U8) (block h : Usize) (values : Slice U64) (hb : block.val < 512) (hh : h.val < 2)
    (hl : 82 * 512 ≤ b.length) (lv : values.length = 4096) (hv : ∀ t < 4096, values.val[t]!.val < 2 ^ 41) :
    keys.put_half b block h values ⦃ r => r.length = b.length ∧
      (∀ l < 8, lane r.val block.val h.val l = values.val[block.val + 512 * l]!.val) ∧
      ∀ a, ¬ InHalf block.val h.val a → r.val[a]! = b.val[a]! ⦄ := by
  have m82 : keys.MATRIX_BLOCK.val = 82 := by simp [keys.MATRIX_BLOCK]
  simp only [Slice.length] at hl lv
  unfold keys.put_half keys.put_half_loop
  refine spec_bind (Rust.range_loop _ 8 (fun n (r : Slice U8 × U8) => r.1.length = b.length ∧
    (∀ l < n, five r.1.val (82 * block.val + 40 * h.val + 5 * l) = values.val[block.val + 512 * l]!.val % 2 ^ 40) ∧
    (∀ l, r.2.val.testBit l = (decide (l < n) && values.val[block.val + 512 * l]!.val.testBit 40)) ∧
    ∀ a, ¬ InHalf block.val h.val a → r.1.val[a]! = b.val[a]!) (fun r => r.1.length = b.length ∧
    (∀ l < 8, five r.1.val (82 * block.val + 40 * h.val + 5 * l) = values.val[block.val + 512 * l]!.val % 2 ^ 40) ∧
    (∀ l, r.2.val.testBit l = (decide (l < 8) && values.val[block.val + 512 * l]!.val.testBit 40)) ∧
    ∀ a, ¬ InHalf block.val h.val a → r.1.val[a]! = b.val[a]!) _ _ (by simp) (by simp) (by simp) ?_ ?_) ?_
  · intro l it it' ⟨s, top⟩ hl8 e ⟨h1, h2, h3, h4⟩
    simp only [Slice.length] at h1 h2 h3 h4
    simp only [keys.put_half_loop.body, e, bind_tc_ok, lift, blocks_eq]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨x, hx⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨a, ea⟩
    have ha : a.val = 82 * block.val + 40 * h.val + 5 * l.val := by rw [ea, e5, e3, e4, e6, m82]
    have ev : values.val[block.val + 512 * l.val]! = x := by
      rw [hx, getElem!_pos _ _ (by omega)]; congr 1; rw [e2, e1]
    have hs : a.val + 4 < s.val.length := by omega
    step as ⟨s0, f0⟩
    have l0 : s0.val.length = s.val.length := by rw [f0, Slice.set_val_eq, List.length_set]
    step as ⟨x1, g1⟩
    step as ⟨a1, c1⟩
    step as ⟨s1, f1⟩
    have l1 : s1.val.length = s0.val.length := by rw [f1, Slice.set_val_eq, List.length_set]
    step as ⟨x2, g2⟩
    step as ⟨a2, c2⟩
    step as ⟨s2, f2⟩
    have l2 : s2.val.length = s1.val.length := by rw [f2, Slice.set_val_eq, List.length_set]
    step as ⟨x3, g3⟩
    step as ⟨a3, c3⟩
    step as ⟨s3, f3⟩
    have l3 : s3.val.length = s2.val.length := by rw [f3, Slice.set_val_eq, List.length_set]
    step as ⟨x4, g4⟩
    step as ⟨a4, c4⟩
    step as ⟨s4, f4⟩
    step as ⟨x5, g5⟩
    step as ⟨y, gy⟩
    step as ⟨z, gz⟩
    have g : ∀ j, s4.val[j]! = if j = a.val + 4 then UScalar.cast .U8 x4 else if j = a.val + 3 then UScalar.cast .U8 x3
        else if j = a.val + 2 then UScalar.cast .U8 x2 else if j = a.val + 1 then UScalar.cast .U8 x1
        else if j = a.val then UScalar.cast .U8 x else s.val[j]! := fun j => by
      rw [f4, f3, f2, f1, f0]
      simp only [Slice.set_val_eq, c1, c2, c3, c4]
      rw [set_get _ _ _ (by simp; omega), set_get _ _ _ (by simp; omega), set_get _ _ _ (by simp; omega),
        set_get _ _ _ (by simp; omega), set_get _ _ _ (by omega)]
    have keep : ∀ j, (∀ u < 5, j ≠ a.val + u) → s4.val[j]! = s.val[j]! := fun j c => by
      rw [g, if_neg (c 4 (by omega)), if_neg (c 3 (by omega)), if_neg (c 2 (by omega)), if_neg (c 1 (by omega)),
        if_neg (c := _ = a.val) (c 0 (by omega))]
    refine ⟨_, rfl, by simp [f4, f3, f2, f1, f0, h1], fun j hj => ?_, fun j => ?_, fun j hj => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [← h2 j c]
        exact five_congr fun d hd => keep _ fun u hu => by omega
      · rw [five, ← ha, g, g, g, g, g, ev]
        simp only [Nat.add_left_cancel_iff, Nat.left_eq_add, Nat.reduceEqDiff, if_false, if_true, cast8, g1, g2, g3, g4,
          Nat.shiftRight_eq_div_pow, OfNat.ofNat_ne_zero, one_ne_zero]
        omega
    · have hy : (UScalar.cast .U8 y).val = (x.val.testBit 40).toNat := by
        rw [cast8, gy, g5, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]; omega
      have size : U8.size = 2 ^ 8 := by simp [U8.size, U8.numBits]
      rw [UScalar.val_or, Nat.testBit_or, h3, gz, hy, size, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      rcases Nat.lt_trichotomy j l.val with c | rfl | c
      · simp [c, Nat.lt_succ_of_lt c, Nat.not_le.2 c]
      · rw [ev]; cases x.val.testBit 40 <;> simp [hl8]
      · have : Nat.testBit 1 (j - l.val) = false :=
          Bool.eq_false_iff.2 fun e => by rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at e; omega
        cases x.val.testBit 40 <;> simp [Nat.not_lt.2 c.le, Nat.not_lt.2 (Nat.succ_le_of_lt c), this]
    · rw [keep j fun u hu c => hj (by unfold InHalf; omega), h4 j hj]
  · intro it ⟨s, top⟩ e hI
    simp only [keys.put_half_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · rintro ⟨s, top⟩ ⟨h1, h2, h3, h4⟩
    simp only [Slice.length] at h1
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨a, ea⟩
    have ha : a.val = 82 * block.val + 80 + h.val := by rw [ea, e1, e0, m82]
    step as ⟨r, hr⟩
    have g : ∀ j, r.val[j]! = if j = a.val then top else s.val[j]! := fun j => by
      rw [hr, Slice.set_val_eq, set_get _ _ _ (by omega)]
    refine ⟨by simp [hr, h1], fun l hl => ?_, fun j hj => ?_⟩
    · have := hv (block.val + 512 * l) (by omega)
      rw [lane, ← ha, g, if_pos rfl, h3, five_congr (w := s.val) fun d hd => by rw [g, if_neg (by omega)], h2 l hl]
      simp only [hl, decide_true, Bool.true_and, Nat.toNat_testBit]
      omega
    · rw [g, if_neg fun c => hj (by unfold InHalf; omega), h4 j hj]

theorem pack_pair_spec (s : matrix.Matrix) (la : s.a.length = 4096) (lb : s.b.length = 4096)
    (ha : ∀ t < 4096, s.a.val[t]!.val < 2 ^ 41) (hb : ∀ t < 4096, s.b.val[t]!.val < 2 ^ 41) :
    keys.pack_matrix (some s) ⦃ r => r.val.length = 42048 ∧ ∀ block < 512, ∀ l < 8,
      lane r.val block 0 l = s.a.val[block + 512 * l]!.val ∧ lane r.val block 1 l = s.b.val[block + 512 * l]!.val ⦄ := by
  unfold keys.pack_matrix keys.pack_matrix_loop keys.SPARE keys.MATRIX_BLOCK
  simp only [blocks_eq, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e2 : i2.val = 42048 := by simp [*]
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 i2 rfl as ⟨z, hz⟩
  refine Rust.range_loop _ 512 (fun n (r : alloc.vec.Vec U8) => r.val.length = 42048 ∧ ∀ block < n, ∀ l < 8,
    lane r.val block 0 l = s.a.val[block + 512 * l]!.val ∧ lane r.val block 1 l = s.b.val[block + 512 * l]!.val) _ _ _
    (by simp) (by simp) ⟨by rw [hz, List.length_replicate, e2], by simp⟩ ?_ ?_
  · intro k it it' v hk e ⟨g1, g2⟩
    simp only [keys.pack_matrix_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step with put_half_spec v.slice k 0#usize s.a.deref hk (by simp) (g1 ▸ by decide : 82 * 512 ≤ v.val.length) (by simpa using la) (by simpa using ha)
      as ⟨p, p1, p2, p3⟩
    have lp : p.val.length = 42048 := p1.trans g1
    step with put_half_spec p k 1#usize s.b.deref hk (by simp) (by simp [Slice.length, lp]) (by simpa using lb) (by simpa using hb)
      as ⟨q, q1, q2, q3⟩
    simp only [Rust.deref_val] at p2 q2
    refine ⟨_, rfl, q1.trans lp, fun j hj l hl => ?_⟩
    show lane q.val j 0 l = _ ∧ lane q.val j 1 l = _
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · have same : ∀ h < 2, ∀ a, InHalf j h a → q.val[a]! = v.val[a]! := fun h hh a ha =>
        (q3 a fun c' => by unfold InHalf at ha c'; simp at c'; omega).trans
          (p3 a fun c' => by unfold InHalf at ha c'; simp at c'; omega)
      rw [lane_congr hl (same 0 (by omega)), lane_congr hl (same 1 (by omega))]
      exact g2 j c l hl
    · exact ⟨(lane_congr hl fun a ha => q3 a fun c' => by unfold InHalf at ha c'; simp at c'; omega).trans (p2 l hl),
        q2 l hl⟩
  · intro it v e hI
    simp only [keys.pack_matrix_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem matrix_value_spec (key : keys.Key) (h t : Usize) (hh : h.val < 2) (ht : t.val < 4096)
    (hl : 82 * 512 ≤ key.matrix.val.length) :
    key.matrix_value h t ⦃ x => x.val = lane key.matrix.val (t.val % 512) h.val (t.val / 512) ⦄ := by
  have m82 : keys.MATRIX_BLOCK.val = 82 := by simp [keys.MATRIX_BLOCK]
  unfold keys.Key.matrix_value
  simp only [blocks_eq, bind_tc_ok]
  step as ⟨block, eb⟩
  step as ⟨l, el⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨a, ea⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  have ha : a.val = 82 * (t.val % 512) + 40 * h.val + 5 * (t.val / 512) := by simp [*]
  have h8 : i8.val = 82 * (t.val % 512) + 80 + h.val := by simp [*]
  step with vec_get key.matrix i8 (by omega) as ⟨u, hu⟩
  step as ⟨u1, hu1⟩
  step as ⟨top, htop⟩
  step with vec_get key.matrix a (by omega) as ⟨x0, g0⟩
  step as ⟨a1, c1⟩
  step with vec_get key.matrix a1 (by omega) as ⟨x1, g1⟩
  step as ⟨a2, c2⟩
  step with vec_get key.matrix a2 (by omega) as ⟨x2, g2⟩
  step as ⟨a3, c3⟩
  step with vec_get key.matrix a3 (by omega) as ⟨x3, g3⟩
  step as ⟨a4, c4⟩
  step with vec_get key.matrix a4 (by omega) as ⟨x4, g4⟩
  have e : top.val = (u.val.testBit (t.val / 512)).toNat := by
    rw [htop, hu1, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow, el]
  rw [Rust.u64_from_le, lane, five, ← ha, ← h8, ← c1, ← c2, ← c3, ← c4, ← hu, ← g0, ← g1, ← g2, ← g3, ← g4, ← e]
  simp [Rust.number, Rust.bytes, Nat.ofDigits]
  ring

end Refine.FlatRegistered.Code
