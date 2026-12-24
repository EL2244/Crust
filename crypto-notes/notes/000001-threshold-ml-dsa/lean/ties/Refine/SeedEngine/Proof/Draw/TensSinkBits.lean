import Refine.SeedEngine.Proof.Draw.TensBase
/-! # Groups of four bytes, their marks, and one addition -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw.Tens
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- Group i of four bytes, and its string number k. -/
def groupOf (b : List U8) (i : ℕ) : ℕ := number (((bytes b).drop (4 * i)).take 4)
def tenOf (b : List U8) (i k : ℕ) : ℕ := groupOf b i / 2 ^ (10 * k) % 2 ^ 10

theorem tenOf_lt (b i k) : tenOf b i k < 1024 := Nat.mod_lt _ (by norm_num)
theorem tenOf_take (b : List U8) {m i : ℕ} (h : 4 * i + 4 ≤ m) (k : ℕ) : tenOf (b.take m) i k = tenOf b i k := by
  rw [tenOf, tenOf, groupOf, groupOf, bytes_take, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
theorem tenOf_drop (b : List U8) (r i k : ℕ) : tenOf (b.drop (4 * r)) i k = tenOf b (r + i) k := by
  rw [tenOf, tenOf, groupOf, groupOf, bytes_drop, List.drop_drop, Nat.mul_add]
theorem tenOf_left (b c : List U8) {i : ℕ} (h : 4 * i + 4 ≤ b.length) (k : ℕ) : tenOf (b ++ c) i k = tenOf b i k := by
  rw [← tenOf_take (b ++ c) h, List.take_left]
theorem number_zeros (l : Bytes) (h : ∀ x ∈ l, x.val = 0) : number l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [number_cons, h a (by simp), ih fun x hx => h x (by simp [hx])]
theorem tenOf_zeros (b : List U8) {i m : ℕ} (h : b.length ≤ 4 * i) (k : ℕ) : tenOf (b ++ List.replicate m 0#u8) i k = 0 := by
  rw [tenOf, groupOf, number_zeros, Nat.zero_div, Nat.zero_mod]
  intro x hx
  have hx := List.mem_of_mem_take hx
  rw [bytes_append, List.drop_append, List.drop_of_length_le (by simpa using h), List.nil_append] at hx
  have hx := List.mem_of_mem_drop hx
  simp only [bytes, List.map_replicate, List.mem_replicate] at hx
  rw [hx.2]; rfl
theorem tenOf_read {b : List U8} {t : Tape} {p n i k : ℕ} (h : bytes b = read t (4 * p) (4 * n)) (hi : i < n) (hk : k < 3) :
    tenOf b i k = ten t (3 * (p + i) + k) := by
  rw [tenOf, groupOf, h, read_slice _ _ _ _ _ (by omega), ten, show (3 * (p + i) + k) / 3 = p + i by omega,
    show (3 * (p + i) + k) % 3 = k by omega, Nat.mul_add]

theorem group_spec (b : Slice U8) (i : Usize) (h : 4 * i.val + 4 ≤ b.val.length) :
    draw.tens.group b i ⦃ r => r.val = groupOf b.val i.val ⦄ := by
  unfold draw.tens.group
  have := b.property
  step as ⟨s, back, hs, hb⟩
  step as ⟨a, ha⟩
  step as ⟨a', ha'⟩
  step as ⟨z, hz⟩
  step as ⟨s1, h1, h1'⟩
  step as ⟨s2, h2⟩
  rw [u32_from_le, hb, h2, Array.from_slice_val _ _ (by simp only [Slice.length] at h1'; simp; omega), h1, List.slice, bytes_take, bytes_drop,
    ha, show z.val - 4 * i.val = 4 by omega, groupOf]
theorem and_1023 (x : U32) : (x &&& 1023#u32).val = x.val % 2 ^ 10 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod x.val 10
theorem size32 : UScalar.size .U32 = 2 ^ 32 := by rw [UScalar.size]; rfl
theorem cast_add32 (x y : U32) : ((core.num.U32.wrapping_add x y).val : ZMod (2 ^ 32)) = x.val + y.val := by
  rw [core.num.U32.wrapping_add_val_eq, size32, ZMod.natCast_mod, Nat.cast_add]
theorem cast_neg32 {x r : ℕ} (hx : x < 2 ^ 32) (h : r = (2 ^ 32 - x) % 2 ^ 32) : (r : ZMod (2 ^ 32)) = - x := by
  rw [h, ZMod.natCast_mod, Nat.cast_sub hx.le, ZMod.natCast_self, zero_sub]
theorem run_val : draw.tens.RUN.val = 32 := by unfold draw.tens.RUN; rfl

theorem refused_spec (b : Slice U8) (k : Usize) (h : 128 ≤ b.val.length) (hk : k.val < 3) :
    draw.tens.refused b k ⦃ m => ∀ i, m.val.testBit i = decide (i < 32 ∧ 1021 ≤ tenOf b.val i k.val) ⦄ := by
  unfold draw.tens.refused draw.tens.refused_loop
  have run := run_val
  refine index_loop _ (fun j (m : U32) => ∀ i, m.val.testBit i = decide (i < j ∧ 1021 ≤ tenOf b.val i k.val)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro j it it' m hj e I
    simp only [draw.tens.refused_loop.body, e, bind_tc_ok]
    step with group_spec b j (by omega) as ⟨x, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨o, e6⟩
    step as ⟨j6, f1⟩
    step as ⟨j7, f2⟩
    step as ⟨i6, e7⟩
    step as ⟨i7, e8⟩
    step as ⟨i8, e9⟩
    step as ⟨m1, e10⟩
    have lt := tenOf_lt b.val j.val k.val
    have t4 : i4.val = tenOf b.val j.val k.val := by rw [e4, and_1023, e3, e1, e2, Nat.shiftRight_eq_div_pow]; rfl
    have t5 : i5.val = tenOf b.val j.val k.val + 3 := by
      rw [e5, core.num.U32.wrapping_add_val_eq, size32, t4]; exact Nat.mod_eq_of_lt (by show _ + 3 < _; omega)
    have t7 : i7.val = 2 ^ j.val := by
      rw [e8, U32.size, U32.numBits, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (show j.val < 32 by omega))
    have t6 : o.val = (tenOf b.val j.val k.val + 3) * 2 ^ 21 := by
      rw [e6, t5, U32.size, U32.numBits, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
    have sign : j7.val = if 1021 ≤ tenOf b.val j.val k.val then -1 else 0 := by
      rw [f2, Scalar.shr_sign j6 (by rfl), f1, UScalar.hcast_val_eq, t6]
      refine if_congr ?_ rfl rfl
      simp only [Int.bmod_def, IScalarTy.I32_numBits_eq]
      split_ifs <;> omega
    have e7 : i6.val = if 1021 ≤ tenOf b.val j.val k.val then 2 ^ 32 - 1 else 0 := e7 ▸ (Scalar.mask_of_sign sign .U32).val
    refine ⟨_, rfl, fun i => ?_⟩
    rw [e10, UScalar.val_or, Nat.testBit_or, I i, e9, UScalar.val_and, Nat.testBit_and, t7, Nat.testBit_two_pow]
    by_cases c : 1021 ≤ tenOf b.val j.val k.val
    · rw [e7, if_pos c, Nat.testBit_two_pow_sub_one]
      by_cases d : j.val = i
      · subst d; simp [c]; omega
      · simp [d, show i < j.val + 1 ↔ i < j.val by omega]
    · rw [e7, if_neg c]
      by_cases d : j.val = i
      · subst d; simp [c]
      · simp [show i < j.val + 1 ↔ i < j.val by omega]
  · intro it it' m e I
    simp only [draw.tens.refused_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, run ▸ I⟩

/-- The lowest set bit of a number, and the number without it. -/
theorem low_bit {x n : ℕ} (h0 : x ≠ 0) (hx : x < 2 ^ n) : let z := (List.range n).findIdx x.testBit
    z < n ∧ x.testBit z = true ∧ ∀ i, (x &&& (x - 1)).testBit i = (x.testBit i && decide (i ≠ z)) := by
  intro z
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h0
  have jn : j < n := by
    by_contra c
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hj
    exact absurd hj (by simp)
  have hz : z < (List.range n).length := List.findIdx_lt_length_of_exists ⟨j, List.mem_range.2 jn, hj⟩
  have t : x.testBit z = true := by simpa using List.findIdx_getElem (w := hz)
  have low : ∀ i < z, x.testBit i = false := fun i hi => by simpa using List.not_of_lt_findIdx hi
  have m : x % 2 ^ (z + 1) = 2 ^ z := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy i z with c | c | c
    · simp [low i c, c.ne']
    · simp [c, t]
    · simp [show ¬ i < z + 1 by omega, c.ne]
  have e : x = 2 ^ (z + 1) * (x / 2 ^ (z + 1)) + 2 ^ z := by rw [← m, Nat.div_add_mod]
  have p : 2 ^ z < 2 ^ (z + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have e' : x - 1 = 2 ^ (z + 1) * (x / 2 ^ (z + 1)) + (2 ^ z - 1) := by have := Nat.two_pow_pos z; omega
  refine ⟨by simpa using hz, t, fun i => ?_⟩
  rw [Nat.testBit_and, e', Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one]
  rcases lt_trichotomy i z with c | c | c
  · simp [low i c]
  · simp [c]
  · have : x.testBit i = (x / 2 ^ (z + 1)).testBit (i - (z + 1)) := by
      rw [Nat.testBit_div_two_pow]; congr 1; omega
    rw [if_neg (by omega), ← this]; simp [c.ne']
theorem low_bit32 (x : U32) (h : x.val ≠ 0) : core.num.U32.trailing_zeros x ⦃ u => u.val < 32 ∧ x.val.testBit u.val = true ∧
    ∀ v, (x.val &&& (x.val - 1)).testBit v = (x.val.testBit v && decide (v ≠ u.val)) ⦄ := by
  obtain ⟨z1, z2, z3⟩ := low_bit h (show x.val < 2 ^ 32 from x.hBounds)
  rw [core.num.U32.trailing_zeros, spec_ok, u32_mk_val _ (by omega)]
  exact ⟨z1, z2, z3⟩

theorem vec_get {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec v i h) fun _ e => by rw [e, getElem!_pos]
theorem add_spec (s : draw.tens.Sums) {len : ℕ} (h : Room s len) (j : Usize) (hj : j.val < 3 * len) (x : U32) :
    draw.tens.Sums.add s j x ⦃ s' => (Adds s s' len fun n => if n = j.val then x.val else 0) ∧ s'.refused = s.refused ⦄ := by
  obtain ⟨l1, l2⟩ := h
  unfold draw.tens.Sums.add
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨third, e3⟩
  have m : Scalar.Mask third (j.val % 3 = 2) := Scalar.Mask.of_val (by
    rw [e3, e2, UScalar.cast_val_eq, e1, e0, show UScalarTy.U32.numBits = 32 from rfl]; split <;> omega)
  step as ⟨i3, f3⟩
  step with vec_get s.both i3 (by omega) as ⟨i4, f4⟩
  step as ⟨i5, f5⟩
  step as ⟨i6, f6⟩
  step as ⟨i7, f7⟩
  step as ⟨i8, f8⟩
  step as ⟨i9, f9⟩
  step as ⟨i10, f10⟩
  step as ⟨i11, f11⟩
  step as ⟨i12, f12⟩
  step as ⟨y, back, g1, g2⟩
  step as ⟨i13, f13⟩
  step with vec_get s.third i13 (by omega) as ⟨i14, f14⟩
  step as ⟨i15, f15⟩
  step as ⟨i16, f16⟩
  step as ⟨i17, f17⟩
  step as ⟨z, back1, g3, g4⟩
  have t8 : (i8.val : ZMod (2 ^ 32)) = x.val * 2 ^ i7.val := by
    rw [f8, U32.size, U32.numBits, show UScalarTy.U32.numBits = 32 from rfl, ZMod.natCast_mod, Nat.shiftLeft_eq]; push_cast; rfl
  have t10 : i10.val = if ¬ j.val % 3 = 2 then i8.val else 0 := by rw [f10, f9]; exact m.not.and_right i8
  have t15 : i15.val = if j.val % 3 = 2 then x.val else 0 := by rw [f15]; exact m.and_right x
  refine ⟨⟨by simp [g2, l1], by simp [g4, l2]⟩, fun g hg => ?_⟩
  dsimp only
  by_cases d : g = j.val / 3
  · rw [show (back i11).val[g]! = i11 by rw [g2, d, ← f12]; simp_lists, show (back1 i16).val[g]! = i16 by rw [g4, d, ← f17]; simp_lists,
      f11, f16, cast_add32, cast_add32, f4, f14, f3, f13, ← d, t10, t15]
    obtain c | c | c : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), t8, show i7.val = 0 by omega]
      exact ⟨by ring, by simp⟩
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), t8, show i7.val = 16 by omega]
      exact ⟨by ring, by simp⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos c, if_pos (by omega)]
      exact ⟨by simp, rfl⟩
  · rw [show (back i11).val[g]! = s.both.val[g]! by rw [g2]; simp_lists, show (back1 i16).val[g]! = s.third.val[g]! by rw [g4]; simp_lists,
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ⟨by ring, by ring⟩

variable {len N : ℕ} {σ : ℕ → ℕ} {s0 : draw.tens.Sums} {B B' : ℕ → Prop}
/-- The strings σ below N are added, and the refused ones among B are taken out again and listed. -/
def At (σ : ℕ → ℕ) (s0 s : draw.tens.Sums) (len N : ℕ) (B : ℕ → Prop) : Prop :=
  Adds s0 s len (fun j => if j < N ∧ ¬ (B j ∧ 1021 ≤ σ j) then σ j else 0) ∧ Marks (nats s.refused.val) (fun j => B j ∧ 1021 ≤ σ j) ∧
    ∀ j, B j → j < N
theorem At.congr {s : draw.tens.Sums} (h : At σ s0 s len N B) (e : ∀ j, 1021 ≤ σ j → (B' j ↔ B j)) (hb : ∀ j, B' j → j < N) :
    At σ s0 s len N B' := by
  have e' : ∀ j, (B' j ∧ 1021 ≤ σ j) ↔ (B j ∧ 1021 ≤ σ j) := fun j => and_congr_left (e j)
  exact ⟨h.1.congr fun j _ => if_congr (by rw [e']) rfl rfl, fun j => (h.2.1 j).trans (by simp only [e']; congr), hb⟩
/-- A refused string leaves the sums and joins the list. -/
theorem At.check {s s1 : draw.tens.Sums} (h : At σ s0 s len N B) {i : ℕ} {x : ZMod (2 ^ 32)} (hi : i < N) (hB : ¬ B i) (hq : 1021 ≤ σ i)
    (a : Adds s s1 len fun j => if j = i then x else 0) (hx : x = - σ i) {r : alloc.vec.Vec Usize} (hr : nats r.val = nats s.refused.val ++ [i])
    (e : ∀ j, B' j ↔ B j ∨ j = i) : At σ s0 { s1 with refused := r } len N B' := by
  refine ⟨h.1.trans (s'' := { s1 with refused := r }) (d' := fun j => if j = i then x else 0) ⟨a.1, a.2⟩ fun j _ => ?_, fun j => ?_, fun j c => ((e j).1 c).elim (h.2.2 j) fun d => d ▸ hi⟩
  · by_cases d : j = i
    · subst d; simp [e, hB, hq, hi, hx]
    · simp [e, d]
  · show (nats r.val).count j = _
    rw [hr, List.count_append, h.2.1 j, List.count_singleton]
    by_cases d : j = i
    · subst d; simp [e, hB, hq]
    · simp [e, d, Ne.symm d]

end Refine.SeedEngine.Batch.Proof.Draw.Tens
