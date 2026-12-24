import NistP.Small.Aeneas.Api
import NistP.Small.Aeneas.Numbers
/-! # Constants, slots and elements of the crate's memory -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}

theorem CONSTANTS_spec : machine.CONSTANTS ⦃ r => r.val = 17 ⦄ := by
  unfold machine.CONSTANTS machine.OFFSET; simp only [bind_assoc]; step*
attribute [local step] CONSTANTS_spec
@[step] theorem T0_val : machine.T0 ⦃ r => r.val = 17 ⦄ := by unfold machine.T0; step*
@[step] theorem T1_val : machine.T1 ⦃ r => r.val = 18 ⦄ := by unfold machine.T1; step*
@[step] theorem T2_val : machine.T2 ⦃ r => r.val = 19 ⦄ := by unfold machine.T2; step*
@[step] theorem T3_val : machine.T3 ⦃ r => r.val = 20 ⦄ := by unfold machine.T3; step*
@[step] theorem PACE_val : machine.PACE ⦃ r => r.val = 119 ⦄ := by unfold machine.PACE machine.ZERO machine.SLOT; simp only [bind_assoc]; step*
@[step] theorem CPU_val : machine.CPU ⦃ r => r.val = 109 ⦄ := by unfold machine.CPU machine.ONE machine.SLOT; simp only [bind_assoc]; step*
@[step] theorem FIELD_AT_val : machine.FIELD_AT ⦃ r => r.val = 504 ⦄ := by unfold machine.FIELD_AT machine.DIGITS_AT machine.SLOT machine.SLOTS; step*
@[step] theorem SECRET_val : comb.SECRET ⦃ r => r.val = 1 ⦄ := by unfold comb.SECRET; step*
@[step] theorem ONCE_val : comb.ONCE ⦃ r => r.val = 2 ⦄ := by unfold comb.ONCE; step*
@[step] theorem ALONE_val : comb.ALONE ⦃ r => r.val = 3 ⦄ := by unfold comb.ALONE; step*
theorem and_not7 (i : Usize) : (i &&& ~~~7#usize).val = i.val / 8 * 8 := by
  have n : (~~~7#usize).val = 2 ^ System.Platform.numBits - 1 - 7 := by
    show (~~~(7#usize).bv).toNat = _
    rw [BitVec.toNat_not, UScalar.bv_toNat]; rfl
  have lt : i.val < 2 ^ System.Platform.numBits := i.bv.isLt
  rw [UScalar.val_and, n]
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [show 8 = 2 ^ 3 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and, Nat.sub_sub, Nat.add_comm 1,
    Nat.testBit_two_pow_sub_succ (by cases System.Platform.numBits_eq <;> simp [*]), show 7 = 2 ^ 3 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : 3 ≤ k
  · rw [Nat.sub_add_cancel h]
    by_cases q : k < System.Platform.numBits
    · simp [h, q]
    · simp [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt q)))]
  · simp [h, show k < 3 by omega]
theorem POINTS_val : comb.POINTS.val = 16 := by unfold comb.POINTS; rfl
@[step] theorem ECDH_val : curve.ECDH ⦃ r => r.val = 1 ⦄ := by unfold curve.ECDH; step*
@[step] theorem ECDH_PREPARED_val : curve.ECDH_PREPARED ⦃ r => r.val = 2 ⦄ := by unfold curve.ECDH_PREPARED; step*
@[step] theorem SIGN_val : curve.SIGN ⦃ r => r.val = 3 ⦄ := by unfold curve.SIGN; step*
@[step] theorem SCALARS_val : curve.SCALARS ⦃ r => r.val = 4 ⦄ := by unfold curve.SCALARS; step*
@[step] theorem PREPARED_val : curve.PREPARED ⦃ r => r.val = 5 ⦄ := by unfold curve.PREPARED; step*
@[step] theorem PREPARED_SUM_val : curve.PREPARED_SUM ⦃ r => r.val = 6 ⦄ := by unfold curve.PREPARED_SUM; step*
@[step] theorem ONCE_BOTH_val : curve.ONCE_BOTH ⦃ r => r.val = 7 ⦄ := by unfold curve.ONCE_BOTH; step*
@[step] theorem ONCE_BOTH_SUM_val : curve.ONCE_BOTH_SUM ⦃ r => r.val = 8 ⦄ := by unfold curve.ONCE_BOTH_SUM; step*
@[step] theorem ONCE_KEY_val : curve.ONCE_KEY ⦃ r => r.val = 9 ⦄ := by unfold curve.ONCE_KEY; step*
@[step] theorem ONCE_G_val : curve.ONCE_G ⦃ r => r.val = 10 ⦄ := by unfold curve.ONCE_G; step*
@[step] theorem ONCE_G_SUM_val : curve.ONCE_G_SUM ⦃ r => r.val = 11 ⦄ := by unfold curve.ONCE_G_SUM; step*
@[step] theorem COMPARE_val : curve.COMPARE ⦃ r => r.val = 12 ⦄ := by unfold curve.COMPARE; step*
@[step] theorem ON_CURVE_val : curve.ON_CURVE ⦃ r => r.val = 13 ⦄ := by unfold curve.ON_CURVE; step*
@[step] theorem ONCE_COMB_val : curve.ONCE_COMB ⦃ r => r.val = 14 ⦄ := by unfold curve.ONCE_COMB; step*
@[step] theorem ROUTINE_SUM_val : curve.ROUTINE_SUM ⦃ r => r.val = 15 ⦄ := by unfold curve.ROUTINE_SUM; step*
@[step] theorem POINT_CHECK_val : curve.POINT_CHECK ⦃ r => r.val = 16 ⦄ := by unfold curve.POINT_CHECK; step*
@[step] theorem TIMES_KEY_val : curve.TIMES_KEY ⦃ r => r.val = 17 ⦄ := by unfold curve.TIMES_KEY; step*
@[step] theorem KEY_BY_val : curve.KEY_BY ⦃ r => r.val = 18 ⦄ := by unfold curve.KEY_BY; step*
@[step] theorem ECDH_BY_val : curve.ECDH_BY ⦃ r => r.val = 19 ⦄ := by unfold curve.ECDH_BY; step*
@[step] theorem SIGN_BY_val : curve.SIGN_BY ⦃ r => r.val = 20 ⦄ := by unfold curve.SIGN_BY; step*
@[step] theorem BASE_val : machine.BASE ⦃ r => r.val = 31 ⦄ := by unfold machine.BASE machine.CHORDBY; simp only [bind_assoc]; step*
@[step] theorem TIMES_val : machine.TIMES ⦃ r => r.val = 32 ⦄ := by unfold machine.TIMES machine.CHORDBY; simp only [bind_assoc]; step*
@[step] theorem POINT_val : curve.POINT ⦃ r => r.val = 25 ⦄ := by unfold curve.POINT machine.DIGITS_AT machine.SLOT machine.SLOTS; step*
@[step] theorem PROGRAMS_val : curve.PROGRAMS ⦃ r => r.val = 21 ⦄ := by unfold curve.PROGRAMS; step*
@[step] theorem CURVE_WORDS_val : curve.CURVE_WORDS ⦃ r => r.val = 40887 ⦄ := by unfold curve.CURVE_WORDS; step*
@[step] theorem KEY_WORDS_val : curve.KEY_WORDS ⦃ r => r.val = 28199 ⦄ := by unfold curve.KEY_WORDS; step*
@[step] theorem PEER_WORDS_val : curve.PEER_WORDS ⦃ r => r.val = 10379 ⦄ := by unfold curve.PEER_WORDS curve.SEED_AT; step*

/-- Element e holds v in class c. -/
def El (K : Kit C) (m : machine.Memory) (c e : ℕ) (v : C.F) : Prop := K.X.rep c (words (wl m.val) (K.D.form.element e)) v
def dig (m : machine.Memory) (j : ℕ) : ℕ := (m.val[250 + j / 4]!).val / 2 ^ (16 * (j % 4)) % 2 ^ 15
/-- The cells l are as they were. -/
def Same (l : List ℕ) (m m' : machine.Memory) : Prop := ∀ c ∈ l, m'.val[c]? = m.val[c]?
/-- Only cells from a to b changed. -/
def Only (a b : ℕ) (m m' : machine.Memory) : Prop := ∀ c, c < a ∨ b ≤ c → m'.val[c]? = m.val[c]?
def st (b : Bool) : List ℕ := [if b then 0 else 1]

/-- Made, but for the combs of G. -/
structure Ready (K : Kit C) (c : curve.Curve L) : Prop where
  size : L.val = C.bytes
  params : Params K c.c
  programs : Programs K.D c.start c.programs.val
  made : c.made.val = K.D.made
theorem Made.ready {c : curve.Curve L} (m : Made K c) : Ready K c := ⟨m.size, m.params, m.programs, m.made⟩

theorem words_same {l} {m m' : machine.Memory} (h : Same l m m') : words (wl m'.val) l = words (wl m.val) l :=
  List.map_congr_left fun c hc => by simp [wl, List.getD_eq_getElem?_getD, h c hc]
theorem Same.slot {l i} {m m' : machine.Memory} (h : Same l m m') (s : number9 (slot i) ⊆ l) : slotOf m' i = slotOf m i :=
  congrArg number (words_same fun c hc => h c (s hc))
theorem Same.el {l c e v} {m m' : machine.Memory} (h : Same l m m') (s : K.D.form.element e ⊆ l) (x : El K m c e v) : El K m' c e v := by
  rwa [El, words_same fun c hc => h c (s hc)]
theorem Only.slot {a b i} {m m' : machine.Memory} (h : Only a b m m') (s : 10 * i + 9 ≤ a ∨ b ≤ 10 * i) : slotOf m' i = slotOf m i :=
  congrArg number (words_same fun c hc => h c (by simp only [number9, Small.slot, List.mem_range'_1] at hc; omega))
theorem element_ge (F : Form) (e) : ∀ c ∈ F.element e, fieldAt ≤ c := by
  simp only [Form.element, Form.cells, List.mem_map]; rintro _ ⟨j, -, rfl⟩; split <;> omega
theorem Only.el {a b c e v} {m m' : machine.Memory} (h : Only a b m m') (s : b ≤ 504) (x : El K m c e v) : El K m' c e v := by
  rwa [El, words_same fun c hc => h c (.inr (s.trans (element_ge _ _ c hc)))]
theorem Constant.of {D : Dump} {free u} {m m' : machine.Memory} (x : Constant D m free u) (l : D.constants.length = 170) (h : ∀ c < 170, m'.val[c]? = m.val[c]?) : Constant D m' free u :=
  ⟨fun c hc n => by rw [← x.1 c hc n]; simp [nl, h c (l ▸ hc)], by simpa only [List.getElem!_eq_getElem?_getD, h 119 (by decide)] using x.2⟩
theorem zero_high {D : Dump} {i} (h : i ∉ [0, 1, 2, 15]) : 0 ∈ D.highs i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; simp [Dump.highs, h]
theorem few (D : Dump) {i} (h : i < 15) : i < D.count := by unfold Dump.count; split_ifs <;> omega
/-- Another word for PACE. -/
theorem Constant.pace {D : Dump} {free u w} {m m' : machine.Memory} (x : Constant D m free u) (p : 119 ∈ free) {v : U64} (e : m'.val = m.val.set 119 v) (h : v.val / 16 = w) : Constant D m' free w :=
  ⟨fun c hc n => by rw [← x.1 c hc n]; simp [nl, e, List.getElem?_set_ne (show 119 ≠ c from fun z => n (z ▸ p))], by simpa [e, show 119 < m.val.length by simp] using h⟩

/-- The memory with COLD cleared. -/
def cool (m : machine.Memory) : machine.Memory := m.set 119#usize (m.val[119]! &&& ~~~4#u64)
theorem cool_val (m) : (cool m).val = m.val.set 119 (m.val[119]! &&& ~~~4#u64) := by simp [cool]
theorem cool_at (m) {c} (h : c ≠ 119) : (cool m).val[c]? = m.val[c]? := by rw [cool_val, List.getElem?_set_ne h.symm]
theorem high_and (a : U64) {b} (h : b / 2 ^ 4 = 2 ^ 60 - 1) : (a.val &&& b) / 16 = a.val / 16 := by
  have := a.hBounds
  rw [show 16 = 2 ^ 4 from rfl, Nat.and_div_two_pow, h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by simp at this; omega)]
theorem Constant.cool {D : Dump} {free m u} (x : Constant D m free u) (p : 119 ∈ free) : Constant D (cool m) free u :=
  x.pace p (cool_val m) (by rw [UScalar.val_and, high_and _ (by decide)]; exact x.2)
theorem warmed_cool (m) : Warmed m (cool m) := .inr (by rw [cool_val, nl, List.map_set, UScalar.val_and]; rfl)

theorem slot_eq (m : machine.Memory) {i} (h : i < 28) : slotOf m i = num ((m.val.drop (10 * i)).take 9) := by
  have := m.property
  refine congrArg number (List.ext_getElem (by simp [words, number9, wl]; scalar_tac) fun j h1 h2 => ?_)
  simp only [words, number9, List.length_map, List.length_range'] at h1
  simp [words, number9, wl, slot, List.getElem?_eq_getElem (show 10 * i + j < m.val.length by scalar_tac)]

@[step] theorem slot_spec (m : machine.Memory) (i : Usize) (h : i.val < 24) : machine.Memory.slot m i ⦃ r => num r.val = slotOf m i.val ⦄ := by
  unfold machine.Memory.slot machine.Memory.number machine.SLOT
  step*
  simp_all [slot_eq m (show i.val < 28 by omega)]

theorem splice {α} {l x : List α} {a} (h : a + x.length ≤ l.length) : ((l.take a ++ x ++ l.drop (a + x.length)).drop a).take x.length = x ∧
    ∀ c, c < a ∨ a + x.length ≤ c → (l.take a ++ x ++ l.drop (a + x.length))[c]? = l[c]? := by
  have e : (l.take a).length = a := by simp; omega
  refine ⟨by rw [List.append_assoc, List.drop_left' e, List.take_left], fun c hc => ?_⟩
  rcases hc with hc | hc
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hc]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop, List.length_append, e]; congr 1; omega

@[step] theorem set_slot_spec (m : machine.Memory) (i : Usize) (x : Nine) (h : i.val < 28) :
    machine.Memory.set_slot m i x ⦃ r => slotOf r i.val = num x.val ∧ Only (10 * i.val) (10 * i.val + 9) m r ∧ (r.val.drop (10 * i.val)).take 9 = x.val ⦄ := by
  unfold machine.Memory.set_slot machine.Memory.set_number machine.SLOT
  step*
  have lx : x.val.length = 9 := by simp
  have e : (to_slice_mut_back s2).val = m.val.take (10 * i.val) ++ x.val ++ m.val.drop (10 * i.val + x.val.length) := by
    rw [to_slice_mut_back_post, Array.from_slice_val] <;> simp_all; omega
  have := splice (l := m.val) (x := x.val) (a := 10 * i.val) (by simp; omega)
  rw [← e, lx] at this
  exact ⟨by rw [slot_eq _ h, this.1], this.2, this.1⟩

@[step] theorem check_spec (b : Bool) : curve.check b ⦃ r => r = if b then .Ok () else .Err () ⦄ := by
  unfold curve.check; cases b <;> simp

/-- Facts on the dump that are checked by evaluation. -/
def fineBase (D : Dump) : Bool := ((List.range 15).all (fun j => D.programs.getD j [] != []) && (List.range 19).all fun i => (D.run i).prog != []) &&
  [0, 1, 2, 3].all fun i => (D.comb i).at'.length == (D.comb i).shape.count + (if i = 2 ∨ (D.comb i).shape.join ≠ 0 then 1 else 2) && (List.range ((D.comb i).at'.length - 1)).all fun m => let z := Seam.size D i m
    0 < z && z == ((D.comb i).at'.getD (m + 1) 0 - (D.comb i).at'.getD m 0) / 2 / D.form.limbs &&
    (m == (D.comb i).shape.count || z == 2 ^ ((D.comb i).shape.first (m + 1) - (D.comb i).shape.first m - 1)) &&
    (i == 0 || [0, 1].all fun h => (D.form.half ((D.comb i).at'.getD m 0) z h).all (· < Seam.words D i))

structure Fine (K : Kit C) : Prop where
  constants : K.D.constants.length = 170
  bits : K.f.bits.val = K.D.form.bits
  entry : K.f.entry.val = K.D.form.entry
  base : fineBase K.D
  free : K.free ⊆ [109, 119, 129] ∧ 119 ∈ K.free
  pace : K.D.constants.getD 119 0 < 16
  programs : K.D.programs.length ≤ 22
  rows : K.f.set.val < 15 ∧ K.f.bits.val < 1042
  ahead : K.D.ahead ≤ 128 * (routines.AHEAD.val[K.f.set.val]!.val[K.f.bits.val / 521]!).val
  rise : K.X.le 0 1
  opens : field.Field.opens K.f = ok (K.D.has 6) ∧ (K.D.has 6 → K.D.divides = false)
  divides : field.Field.divides K.f = ok K.D.divides ∧ (K.f.kind = .Ifma521 ↔ K.D.divides ∧ K.D.form.bits = 521)

theorem Fine.tables (f : Fine K) {i} (hi : i < 4) : (K.D.comb i).at'.length - 1 = (K.D.comb i).shape.count + if i = 2 ∨ (K.D.comb i).shape.join ≠ 0 then 0 else 1 := by
  have := f.base
  simp only [fineBase, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
  rw [(this.2 i (by simp; omega)).1]; split <;> rfl

theorem Constant.slot (f : Fine K) {m : machine.Memory} {u} (x : Constant K.D m K.free u) {i} (h : i < 17) : slotOf m i = K.D.constant i := by
  have n : ∀ l : List U64, num l = (nl l).foldr (· + 2 ^ 64 * ·) 0 := fun l => by induction l <;> simp_all [num, wl, nl, number]
  rw [slot_eq m (by omega), n, Dump.constant, Small.slot]
  refine congrArg _ (List.ext_getElem? fun j => ?_)
  simp only [nl, List.map_take, List.map_drop, List.getElem?_take, List.getElem?_drop]
  split
  · exact x.1 _ (by rw [f.constants]; omega) fun c => by have := f.free.1 c; simp at this; omega
  · rfl
theorem Only.constant (f : Fine K) {a b} {m m' : machine.Memory} (h : Only a b m m') (s : 170 ≤ a) {u} (x : Constant K.D m K.free u) : Constant K.D m' K.free u :=
  x.of f.constants fun c hc => h c (.inl (by omega))

theorem memory_spec {c : comb.Parameters} (f : Fine K) (h : Params K c) (p : comb.Program) :
    curve.Parameters.memory c p ⦃ y => Constant K.D y.1 K.free ∧ y.2 = fun m => { p with m } ⦄ := by
  unfold curve.Parameters.memory
  step*
  have l := p.m.property
  have lc := c.constants.property
  have all (j) (hj : j < 170) : (nl (to_slice_mut_back s2).val)[j]? = K.D.constants[j]? := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simp_all), s2_post, ← h.constants]
    simp_all [nl, List.getElem?_append_left]
  refine ⟨fun j hj _ => all j (f.constants ▸ hj), ?_⟩
  have := Nat.div_eq_of_lt f.pace
  rw [List.getD_eq_getElem?_getD, ← all 119 (by decide), nl, List.getElem?_map] at this
  rw [List.getElem!_eq_getElem?_getD]
  revert this; cases (to_slice_mut_back s2).val[119]? <;> exact id

@[step] theorem AVX2_AT_val : curve.AVX2_AT ⦃ r => r.val = 5 ⦄ := by unfold curve.AVX2_AT system.Cpu.AVX2; exact (spec_ok _).2 (by decide)
@[step] theorem SHORT_AT_val : curve.SHORT_AT ⦃ r => r.val = 10 ⦄ := by unfold curve.SHORT_AT system.Cpu.SHORT; exact (spec_ok _).2 (by decide)
@[step] theorem MIXED_AT_val : curve.MIXED_AT ⦃ r => r.val = 13 ⦄ := by unfold curve.MIXED_AT system.Cpu.MIXED; exact (spec_ok _).2 (by decide)
@[step] theorem TO_PACED_val : curve.TO_PACED ⦃ r => r.val = 0 ⦄ := by unfold curve.TO_PACED machine.PACED; exact (spec_ok _).2 (by decide)
@[step] theorem TO_WIDE_val : curve.TO_WIDE ⦃ r => r.val = 1 ⦄ := by unfold curve.TO_WIDE machine.WIDE; exact (spec_ok _).2 (by decide)
@[step] theorem TO_PAIRED_val : curve.TO_PAIRED ⦃ r => r.val = 4 ⦄ := by unfold curve.TO_PAIRED machine.PAIRED; exact (spec_ok _).2 (by decide)
@[step] theorem IFMA_AT_val : curve.IFMA_AT ⦃ r => r.val = 0 ⦄ := by unfold curve.IFMA_AT system.Cpu.IFMA; exact (spec_ok _).2 (by decide)
@[step] theorem TO_WIDE_PAIR_val : curve.TO_WIDE_PAIR ⦃ r => r.val = 7 ⦄ := by unfold curve.TO_WIDE_PAIR machine.WIDE_PAIR; exact (spec_ok _).2 (by decide)
@[step] theorem TO_RUNS_val : curve.TO_RUNS ⦃ r => r.val = 8 ⦄ := by unfold curve.TO_RUNS machine.RUNS; exact (spec_ok _).2 (by decide)
@[step] theorem given_spec (c : U64) (a b : U32) (ha : a.val < 64) (hb : b.val < 64) : curve.given c a b ⦃ r => r.val = 0 ∨ r.val = 2 ^ b.val ⦄ := by
  unfold curve.given
  step as ⟨x, _⟩; step as ⟨y, hy⟩; step as ⟨z, hz⟩
  have := Nat.pow_lt_pow_right one_lt_two hb
  have : y.val = x.val % 2 := by rw [hy, UScalar.val_and]; exact Nat.and_one_is_mod _
  rw [hz, Nat.shiftLeft_eq, U64.size, U64.numBits]
  rcases Nat.mod_two_eq_zero_or_one x.val with e | e <;> rw [this, e] <;> simp <;> omega

/-- Bits are added to PACE. -/
theorem Constant.add (f : Fine K) {m m' : machine.Memory} {u} (x : Constant K.D m K.free u) {j : Usize} (hj : j.val = 119) {a b v : U64} (ha : a = m.val[j.val]'(by rw [hj]; simp)) (hv : v.val = (a ||| b).val)
    (e : m' = m.set j v) : Constant K.D m' K.free (u ||| b.val / 16) ∧ Only 119 120 m m' := by
  refine ⟨x.pace f.free.2 (v := v) (by simp [e, hj]) ?_, fun c hc => by rw [e]; simp [hj, List.getElem?_set_ne (show 119 ≠ c by omega)]⟩
  have := x.2
  rw [getElem!_pos m.val 119 (by simp)] at this
  rw [hv, UScalar.val_or, ha, show 16 = 2 ^ 4 from rfl, Nat.or_div_two_pow, ← this]; simp [hj]
theorem also_spec (a c : U64) (x y : U32) {n} (ha : a.val < 2 ^ n) (hx : x.val < 64) (hy : y.val < n) (hn : n ≤ 5) : curve.also a c x y ⦃ r => r.val < 2 ^ n ⦄ := by
  unfold curve.also
  step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨i2, h2⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨i5, _⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩
  have : i6.val ≤ 1 := by rw [h6, UScalar.val_and]; exact Nat.and_le_right
  have := Nat.pow_lt_pow_right one_lt_two hy
  rw [UScalar.val_or]
  refine Nat.or_lt_two_pow (by rw [h2, UScalar.val_and]; exact Nat.and_le_left.trans_lt ha) ((h7 ▸ Nat.mod_le ..).trans_lt ?_)
  rw [Nat.shiftLeft_eq]; nlinarith
theorem Constant.low {D : Dump} {free} {m : machine.Memory} (x : Constant D m free) {j : Usize} (hj : j.val = 119) {a : U64} (ha : a = m.val[j.val]'(by rw [hj]; simp)) : a.val < 2 ^ 4 := by
  have := x.2
  rw [getElem!_pos m.val 119 (by simp)] at this
  simp only [ha, hj]; omega

theorem tables_memory {c : comb.Parameters} (f : Fine K) (h : Params K c) (p : comb.Program) :
    curve.Parameters.memory_for_tables c p ⦃ y => Constant K.D y.1 K.free ∧ y.2 = fun m => { p with m } ⦄ := by
  unfold curve.Parameters.memory_for_tables
  refine spec_bind (memory_spec f h p) fun ⟨m, _⟩ ⟨hm, e⟩ => ?_
  have l := m.property
  simp only [Std.uncurry]
  refine spec_bind (Pₘ := fun a => Constant K.D a K.free) ?_ fun m1 h1 => ?_
  · split; swap; · exact (spec_ok _).2 hm
    step as ⟨j, hj⟩; step as ⟨u, hu⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
    refine spec_bind (also_spec _ _ _ _ (hm.low hj hu) (by omega) (by omega) (by omega)) fun v hv => ?_
    step as ⟨w, hw⟩
    exact hm.pace f.free.2 (v := v) (by simp [hw, hj]) (by omega)
  have l := m1.property
  step as ⟨j, hj⟩; step as ⟨u, hu⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
  refine spec_bind (Pₘ := fun z : U32 => z.val < 4) (by split <;> step* <;> omega) fun z hz => ?_
  step as ⟨_, _⟩
  refine spec_bind (also_spec _ _ _ _ (h1.low hj hu) (by omega) hz (by omega)) fun v hv => ?_
  step as ⟨_, back, _, hk⟩
  have h2 : Constant K.D (back v) K.free := h1.pace f.free.2 (v := v) (by simp [hk, hj]) (by omega)
  generalize back v = w at h2 ⊢
  have l := w.property
  split; swap; · exact (spec_ok _).2 ⟨h2, e⟩
  step as ⟨n, hn⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨w', hw'⟩
  refine ⟨h2.pace f.free.2 (v := v) (by simp [hw', hj]) ?_, e⟩
  rw [hv, UScalar.val_and]
  exact Nat.div_eq_of_lt (Nat.and_le_left.trans_lt (h2.low hj hu))

/-- The point in the slots from POINT on stays. -/
def Pt (m m' : machine.Memory) : Prop := ∀ j < 3, slotOf m' (25 + j) = slotOf m (25 + j)
theorem Pt.trans {a b c} (h : Pt a b) (k : Pt b c) : Pt a c := fun j hj => (k j hj).trans (h j hj)
theorem Only.pt {a b m m'} (h : Only a b m m') (s : b ≤ 250) : Pt m m' := fun _ _ => h.slot (.inr (by omega))

theorem has_spec (g : K.Good) (c : U64) (h : 31 ≤ c.val ∧ c.val ≤ 33) : field.Field.has K.f c ⦃ b => b = K.D.has (c.val - 29) ⦄ := by
  unfold field.Field.has
  refine spec_bind (g.named c h.1 h.2) fun r e => (spec_ok _).2 ?_
  cases q : K.D.has (c.val - 29) <;> simp_all
theorem either_spec (g : K.Good) (c : U64) (h : 31 ≤ c.val ∧ c.val ≤ 33) (x y : Usize) : field.Field.either K.f c x y ⦃ r => r = if K.D.has (c.val - 29) then x else y ⦄ := by
  unfold field.Field.either
  refine spec_bind (has_spec g c h) fun b e => ?_
  subst e; split <;> simp [*]

theorem text_spec (f : Fine K) : field.Field.text K.f ⦃ s => K.D.ahead ≤ s.length ⦄ := by
  have := f.rows
  have few : ∀ a ∈ routines.AHEAD.val, ∀ x ∈ a.val, x.val < 256 := by unfold routines.AHEAD; simp
  unfold field.Field.text arch.assembly.text
  step as ⟨i, hi⟩; step as ⟨a, ha⟩; step as ⟨x, hx⟩
  have := few a (ha ▸ List.getElem_mem _) x (hx ▸ List.getElem_mem _)
  step as ⟨n, hn⟩
  have := f.ahead
  rw [getElem!_pos routines.AHEAD.val _ (by scalar_tac), ← ha, ← hi, getElem!_pos a.val _ (by scalar_tac), ← hx, ← hn] at this
  simpa using this

/-- The high part of PACE after lean, if on, with more / 16 = n -/
def Lean (D : Dump) (on : Bool) (n u : ℕ) : Prop := if on ∧ D.divides then u = 2 + n ∨ u = 18 + n else u = 0
theorem Lean.off {D : Dump} {on n} (h : on = false) : Lean D on n 0 := by simp [Lean, h]
theorem Lean.base {D : Dump} {u i} (h : Lean D (D.has 2) 4 u) (hi : i ∈ [0, 2, 100]) : u ∈ D.highs i := by
  revert h; unfold Lean Dump.highs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | hi <;> (try rcases hi with rfl | rfl | rfl) <;> (try subst hi) <;>
    cases D.sums <;> cases D.has 2 <;> cases D.has 3 <;> cases D.divides <;> simp +contextual [or_imp]
theorem Lean.times {D : Dump} {u i} (h : Lean D (D.has 3) 4 u) (hi : i ∈ [1, 16, 99]) : u ∈ D.highs i := by
  revert h; unfold Lean Dump.highs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | hi <;> (try rcases hi with rfl | rfl | rfl) <;> (try subst hi) <;>
    cases D.sums <;> cases D.has 2 <;> cases D.has 3 <;> cases D.divides <;> simp +contextual [or_imp]
/-- The same after lean_for_sum -/
def Summing (D : Dump) (u : ℕ) : Prop := if D.sums ∧ D.divides then u = 2 ∨ u = 18 else u = 0 ∨ u = 16
theorem Summing.public {D : Dump} {u i} (h : Summing D u) (t : D.has 3 ∨ D.has 6 ∧ D.divides = false) (hi : i ∈ [3, 8, 15, 16, 18, 100] ∨ D.sums = false ∧ i ∈ [7, 11]) : u ∈ D.highs i := by
  revert h t hi; unfold Summing Dump.highs
  cases D.sums <;> cases D.has 2 <;> cases D.has 3 <;> cases D.has 6 <;> cases D.divides <;> simp +contextual [or_imp, forall_and]

theorem sums_spec (g : K.Good) (f : Fine K) : field.Field.sums K.f ⦃ b => b = K.D.sums ⦄ := by
  have d := f.divides.2
  have e (k) (h : K.f.kind = k) : { K.f with kind := k } = K.f := by subst h; rfl
  unfold field.Field.sums Dump.sums
  cases hk : K.f.kind <;> simp only [bind_tc_ok, Std.uncurry, Bool.false_eq_true, if_true, if_false, e _ hk] <;> simp only [hk, reduceCtorEq, false_iff, true_iff] at d <;>
    first | exact (spec_ok _).2 (by simp [d]) | exact spec_bind BASE_val fun i hi => spec_mono (has_spec g i (by omega)) fun _ q => by rw [q, hi]; revert d; cases K.D.divides <;> simp +contextual

theorem also_high (a c : U64) (x y : U32) (ha : a.val < 512 ∧ a.val / 2 ^ y.val % 2 = 0) (hx : x.val < 64) (hy : y.val ∈ [4, 7, 8]) : curve.also a c x y ⦃ r => r.val / 16 = a.val / 16 ∨ r.val / 16 = a.val / 16 + 2 ^ (y.val - 4) ⦄ := by
  have few : ∀ a < 512, ∀ y ∈ [4, 7, 8], a / 2 ^ y % 2 = 0 → ∀ b < 2, (a &&& (2 ^ 64 - 1 - 1 <<< y % 2 ^ 64) ||| b <<< y % 2 ^ 64) / 16 = a / 16 + b * 2 ^ (y - 4) := by decide +kernel
  have : y.val < 64 := by simp at hy; omega
  unfold curve.also
  step as ⟨i, h0⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨i5, _⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩
  have : i6.val ≤ 1 := by rw [h6, UScalar.val_and]; exact Nat.and_le_right
  have e := few _ ha.1 _ hy ha.2 i6.val (by omega)
  have e1 : i1.val = 2 ^ 64 - 1 - 1 <<< y.val % 2 ^ 64 := by
    have : i1.val = (~~~ i).val := by simp [h1]
    rw [this, show (~~~ i).val = 2 ^ 64 - 1 - i.val from BitVec.toNat_not, h0]; simp [U64.size, U64.numBits]
  rw [UScalar.val_or, h2, UScalar.val_and, e1, h7, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], e]
  interval_cases i6.val <;> simp

theorem also_low (a c : U64) (x y : U32) (ha : a.val < 512) (hx : x.val < 64) (hy : y.val ∈ [0]) : curve.also a c x y ⦃ r => r.val / 16 = a.val / 16 ⦄ := by
  have few : ∀ a < 512, ∀ y ∈ [0], ∀ b < 2, (a &&& (2 ^ 64 - 1 - 1 <<< y % 2 ^ 64) ||| b <<< y % 2 ^ 64) / 16 = a / 16 := by decide +kernel
  have : y.val < 64 := by simp at hy; omega
  unfold curve.also
  step as ⟨i, h0⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨i5, _⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩
  have : i6.val ≤ 1 := by rw [h6, UScalar.val_and]; exact Nat.and_le_right
  have e := few _ ha _ hy i6.val (by omega)
  have e1 : i1.val = 2 ^ 64 - 1 - 1 <<< y.val % 2 ^ 64 := by
    have : i1.val = (~~~ i).val := by simp [h1]
    rw [this, show (~~~ i).val = 2 ^ 64 - 1 - i.val from BitVec.toNat_not, h0]; simp [U64.size, U64.numBits]
  rw [UScalar.val_or, h2, UScalar.val_and, e1, h7, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], e]

theorem lean_from (f : Fine K) {c : comb.Parameters} (h : Params K c) {m u₀} (z : u₀ = 0 ∨ u₀ = 16) (hm : Constant K.D m K.free u₀) (more : U64) {n} (k : more.val = 16 * n ∧ (n = 0 ∨ n = 4)) :
    curve.Parameters.lean c m more ⦃ y => ∃ u, (if K.D.divides then u = 2 + n ∨ u = 18 + n else u = u₀) ∧ Constant K.D y K.free u ∧ Only 119 120 m y ⦄ := by
  unfold curve.Parameters.lean
  have l := m.property
  rw [h.field, f.divides.1, bind_tc_ok]
  split <;> rename_i d; swap; · exact (spec_ok _).2 ⟨_, by simp_all, hm, fun _ _ => rfl⟩
  step as ⟨a, ha⟩; step as ⟨i1, _⟩; step as ⟨x, _⟩; step as ⟨_, _⟩; step as ⟨t, ht⟩; step as ⟨b, hb⟩; step as ⟨s, hs⟩; step as ⟨j, hj⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩
  refine ⟨_, ?_, hm.add f hj hu hv hw⟩
  rw [hs, UScalar.val_or, ha, UScalar.val_or, k.1, show machine.NO_LOOPS.val = 32 by unfold machine.NO_LOOPS; rfl]
  rw [ht] at hb
  rcases hb with q | q <;> rw [q] <;> rcases k.2 with rfl | rfl <;> rcases z with rfl | rfl <;> decide
theorem lean_spec (f : Fine K) {c : comb.Parameters} (h : Params K c) {m} (hm : Constant K.D m K.free) (more : U64) {n} (k : more.val = 16 * n ∧ (n = 0 ∨ n = 4)) :
    curve.Parameters.lean c m more ⦃ y => ∃ u, Lean K.D true n u ∧ Constant K.D y K.free u ∧ Only 119 120 m y ⦄ :=
  spec_mono (lean_from f h (.inl rfl) hm more k) fun _ ⟨u, a, b⟩ => ⟨u, by simpa [Lean] using a, b⟩

theorem base_memory (g : K.Good) {c : comb.Parameters} (f : Fine K) (h : Params K c) (p : comb.Program) :
    curve.Parameters.memory_for_base c p ⦃ y => ∃ u, Lean K.D (K.D.has 2) 4 u ∧ Constant K.D y.1 K.free u ∧ y.2 = fun m => { p with m } ⦄ := by
  unfold curve.Parameters.memory_for_base
  step as ⟨i, hi⟩
  rw [h.field]
  refine spec_bind (has_spec g i (by omega)) fun b e => ?_
  rw [hi] at e
  split <;> rename_i z; swap; · exact spec_mono (tables_memory f h p) fun _ k => ⟨0, .off (by simp_all), k⟩
  refine spec_bind (memory_spec f h p) fun ⟨m, _⟩ ⟨hm, e'⟩ => ?_
  refine spec_bind (lean_spec f h hm _ (n := 4) (by unfold machine.NO_INVERT; decide)) fun m ⟨u, a, k, _⟩ => ?_
  have l := m.property
  have us : u ≤ 22 := by unfold Lean at a; split at a <;> omega
  step as ⟨j, hj⟩; step as ⟨x, hx⟩; step as ⟨j2, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨t, ht⟩
  have ux : x.val / 16 = u := by have := k.2; rw [getElem!_pos m.val 119 (by simp)] at this; simpa only [hx, hj] using this
  refine spec_bind (also_low _ _ _ _ (by omega) (by omega) (by simp [ht])) fun v hv => ?_
  step as ⟨w, hw⟩
  exact ⟨u, by rw [← e, z]; exact a, k.pace f.free.2 (v := v) (by simp [hw, hj]) (hv.trans ux), e'⟩

theorem sum_lean (g : K.Good) (f : Fine K) {c : comb.Parameters} (h : Params K c) {m} (hm : Constant K.D m K.free) :
    curve.Parameters.lean_for_sum c m ⦃ y => ∃ u, Summing K.D u ∧ Constant K.D y K.free u ∧ Only 119 120 m y ⦄ := by
  unfold curve.Parameters.lean_for_sum
  have l := m.property
  step as ⟨j, hj⟩; step as ⟨a, ha⟩; step as ⟨j2, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨t, ht⟩
  have lo := hm.low hj ha
  refine spec_bind (also_high _ _ _ _ (by rw [ht]; omega) (by omega) (by simp [ht])) fun v hv => ?_
  replace hv : v.val / 16 = 0 ∨ v.val / 16 = 16 := by rw [ht] at hv; omega
  step as ⟨_, back, _, hk⟩
  have h2 : Constant K.D (back v) K.free (v.val / 16) := hm.pace f.free.2 (v := v) (by simp [hk, hj]) rfl
  have o : Only 119 120 m (back v) := fun c hc => by simp [hk, hj, List.getElem?_set_ne (show 119 ≠ c by omega)]
  rw [h.field]
  refine spec_bind (sums_spec g f) fun b e => ?_
  split <;> rename_i z; swap; · exact (spec_ok _).2 ⟨_, (if_neg (by simp_all)).mpr hv, h2, o⟩
  refine spec_mono (lean_from f h hv h2 _ (n := 0) (by decide)) fun _ ⟨u, a, k, p⟩ => ⟨u, ?_, k, fun c hc => (p c hc).trans (o c hc)⟩
  revert a; unfold Summing; rw [← e, z]; cases K.D.divides <;> simp <;> omega

theorem pair_spec (g : K.Good) (f : Fine K) {c : comb.Parameters} (h : Params K c) {m u} (hu : Lean K.D (K.D.has 2) 4 u) (hm : Constant K.D m K.free u) :
    curve.Parameters.pair c m ⦃ y => ∃ u, u ∈ K.D.highs 2 ∧ u ∈ K.D.highs 100 ∧ Constant K.D y K.free u ⦄ := by
  unfold curve.Parameters.pair
  have l := m.property
  have us : u = 0 ∨ u = 6 ∨ u = 22 := by unfold Lean at hu; split at hu <;> omega
  step as ⟨j, hj⟩; step as ⟨a, ha⟩; step as ⟨j2, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨t, ht⟩
  have ua : a.val / 16 = u := by have := hm.2; rw [getElem!_pos m.val 119 (by simp)] at this; simpa only [ha, hj] using this
  refine spec_bind (also_high _ _ _ _ (by rw [ht]; omega) (by omega) (by simp [ht])) fun v hv => ?_
  rw [ht, ua] at hv
  step as ⟨_, back, _, hk⟩; step as ⟨i, hi⟩
  have h2 : Constant K.D (back v) K.free (v.val / 16) := hm.pace f.free.2 (v := v) (by simp [hk, hj]) rfl
  have at' : (back v).val[119]! = v := by simp [hk, hj]
  generalize back v = w at h2 at' ⊢
  have l := w.property
  rw [h.field]
  refine spec_bind (has_spec g i (by omega)) fun b e => ?_
  rw [hi] at e
  split <;> rename_i q
  · refine (spec_ok _).2 ⟨_, ?_, ?_, h2⟩ <;> revert hu <;> rcases hv with z | z <;> rw [z] <;> unfold Lean Dump.highs <;> rw [← e, q] <;> cases K.D.sums <;> cases K.D.has 3 <;> cases K.D.divides <;> simp +contextual [or_imp]
  have z : K.D.has 2 = false := by simp_all
  obtain rfl : u = 0 := by simpa [Lean, z] using hu
  step as ⟨a', ha'⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨t', ht'⟩
  obtain rfl : a' = v := by rw [ha', ← at', getElem!_pos w.val 119 (by simp)]; simp [hj]
  refine spec_bind (also_high _ _ _ _ (by rw [ht']; omega) (by omega) (by simp [ht'])) fun v' hv' => ?_
  step as ⟨w', hw⟩
  have : v'.val / 16 ∈ [0, 1, 8, 9] := by rw [ht'] at hv'; simp; omega
  refine ⟨_, ?_, ?_, h2.pace f.free.2 (v := v') (by simp [hw, hj]) rfl⟩ <;> revert this <;> simp +contextual [z, Dump.highs, or_imp]

theorem two_combs_spec (f : Fine K) (c : comb.Parameters) {m} (hm : Constant K.D m K.free) : curve.Parameters.pace_two_combs c m ⦃ y => Constant K.D y K.free ⦄ := by
  unfold curve.Parameters.pace_two_combs
  have l := m.property
  refine spec_bind (show _ ⦃ y => Constant K.D y K.free ⦄ from ?_) fun m hm => ?_
  · split; swap; · exact (spec_ok _).2 hm
    step as ⟨j, hj⟩; step as ⟨u, hu⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
    refine spec_bind (also_spec _ _ _ _ (hm.low hj hu) (by omega) (by omega) (by omega)) fun v hv => ?_
    step as ⟨w, hw⟩
    exact hm.pace f.free.2 (v := v) (by simp [hw, hj]) (by omega)
  have l := m.property
  step as ⟨j, hj⟩; step as ⟨u, hu⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
  refine spec_bind (also_spec _ _ _ _ (hm.low hj hu) (by omega) (by omega) (by omega)) fun v hv => ?_
  step as ⟨w, hw⟩
  exact hm.pace f.free.2 (v := v) (by simp [hw, hj]) (by omega)

theorem four_words_spec {F} (inst : core.ops.function.Fn F Usize U64) (w : Slice U64) (seed : F) (l : List U64) (hl : l.length = 4) (hw : 4 ≤ w.length)
    (h : ∀ i : Usize, i.val < 4 → inst.call seed i ⦃ r => l[i.val]? = some r ⦄) : curve.four_words inst w seed ⦃ r => r.val = l ++ w.val.drop 4 ⦄ := by
  unfold curve.four_words curve.four_words_loop
  apply loop.spec_decr_nat (fun s => 4 - s.1.start.val) (fun s => s.1.end = 4#usize ∧ s.1.start.val ≤ 4 ∧ s.2.val = l.take s.1.start.val ++ w.val.drop s.1.start.val)
  · rintro ⟨r, a⟩ ⟨he, hs, ha⟩
    simp only at he hs ha
    unfold curve.four_words_loop.body
    step as ⟨o, r', h1, h2⟩
    split at h1
    · obtain ⟨rfl, h1⟩ := h1
      have h4 : r.start.val < 4 := by scalar_tac
      simp only
      apply spec_bind (h _ h4); intro v hv
      have la : a.length = w.length := by simp [ha]; scalar_tac
      step as ⟨b, hb⟩
      refine ⟨h2.trans he, by omega, ?_, by omega⟩
      rw [hb, h1, Slice.set_val_eq, ha, List.take_add_one, hv, List.set_append_right _ _ (by simp)]
      rw [List.drop_eq_getElem_cons (show r.start.val < w.val.length by scalar_tac)]
      simp [min_eq_left (show r.start.val ≤ l.length by omega), -List.getElem_cons_drop]
    · obtain ⟨rfl, h1⟩ := h1
      have : r.start.val = 4 := by scalar_tac
      simp [ha, this, ← hl]
  · simp
private theorem num_cat (a b : List U64) : num (a ++ b) = num a + 2 ^ (64 * a.length) * num b := by
  induction a with
  | nil => simp [num, wl, number]
  | cons x a ih => simp only [num, wl, List.cons_append, List.map_cons, number, List.length_cons] at *; rw [ih]; ring
def Topped (m : machine.Memory) : Prop := (m.val.drop 194).take 5 = [1#u64, 0#u64, 0#u64, 0#u64, 0#u64]
theorem seeded {m r : machine.Memory} {l : List U64} (hl : l.length = 4) (t : Topped m) (e : r.val = m.val.take 190 ++ l ++ m.val.drop (190 + l.length)) : slotOf r 19 = 2 ^ 256 + num l ∧ Topped r ∧ Only 190 199 m r := by
  have sp := splice (l := m.val) (x := l) (a := 190) (by simp [hl])
  rw [← e, hl] at sp
  refine ⟨?_, Eq.trans (List.ext_getElem? fun j => ?_) t, fun c hc => sp.2 c (by omega)⟩
  · rw [slot_eq _ (by omega), e, List.append_assoc, List.drop_left' (by simp), List.take_append, List.take_of_length_le (by omega), hl, t, num_cat, hl]
    simp [num, wl, number, add_comm]
  · simp only [List.getElem?_take, List.getElem?_drop, sp.2 (194 + j) (by omega)]
theorem factor_spec {F} (inst : core.ops.function.Fn F Usize U64) (m : machine.Memory) (seed : F) (l : List U64) (hl : l.length = 4)
    (h : ∀ i : Usize, i.val < 4 → inst.call seed i ⦃ r => l[i.val]? = some r ⦄) : curve.factor inst m seed ⦃ r => slotOf r 19 = 2 ^ 256 + num l ∧ Only 190 199 m r ⦄ := by
  unfold curve.factor machine.SLOT
  step*
  apply spec_bind (four_words_spec inst s seed l hl (by scalar_tac) h); intro s1 e1
  simp only [i_post] at m1_post1 m1_post2
  have e : (index_mut_back s1).val = m1.val.take 190 ++ l ++ m1.val.drop (190 + l.length) := by
    rw [s_post2, e1, s_post, i1_post, i_post]; simp [List.setSlice!, hl]
  have := seeded hl (by simpa [Topped, List.drop_take] using congrArg (List.drop 4) m1_post2) e
  exact (spec_ok _).2 ⟨this.1, fun c hc => (this.2.2 c hc).trans (m1_post1 c hc)⟩
/-- The words of a seed. -/
theorem seed_words (seed : Std.Array U8 32#usize) : ∃ l : List U64, l.length = 4 ∧ num l = beNat (bl seed.val) ∧ ∀ i : Usize, i.val < 4 → curve.seed_word seed i ⦃ r => l[i.val]? = some r ⦄ := by
  let v i := beNat (bl (seed.val.slice (24 - 8 * i) (32 - 8 * i)))
  have lt i : v i < 2 ^ 64 := (beNat_lt _).trans_le (by
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by simp [bl, List.slice]; omega))
  refine ⟨(List.range 4).map fun i => ⟨.ofNat 64 (v i)⟩, by simp, ?_, fun i hi => ?_⟩
  · have e : bl seed.val = bl (seed.val.slice 0 8) ++ (bl (seed.val.slice 8 16) ++ (bl (seed.val.slice 16 24) ++ bl (seed.val.slice 24 32))) := by
      have q (l : List U8) (h : l.length = 32) : l = l.slice 0 8 ++ (l.slice 8 16 ++ (l.slice 16 24 ++ l.slice 24 32)) := by
        iterate 32 (obtain _ | ⟨_, l⟩ := l; · simp at h)
        obtain rfl : l = [] := by simpa using h
        rfl
      simp only [bl, ← List.map_append]; exact congrArg _ (q _ (by simp))
    have n a : a ≤ 24 → (bl (seed.val.slice a (a + 8))).length = 8 := fun _ => by simp [bl, List.slice]; omega
    rw [e]; simp only [beNat_append, List.length_append, n 8 (by omega), n 16 (by omega), n 24 (by omega), num, wl, number, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, U64.bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt _)]
    simp only [v]; ring
  · unfold curve.seed_word
    step*
    rw [List.getElem?_map, List.getElem?_range hi]
    refine congrArg some (UScalar.eq_of_val_eq ?_)
    show (BitVec.ofNat 64 (v i.val)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt _)]; simp_all [v]
theorem point_words (x : curve.Point L) (h : L.val ≤ 72) : curve.Point.words x ⦃ r => ∃ a b, r.val = [a, b] ∧ num a.val = beNat (half x 0) ∧ num b.val = beNat (half x 1) ⦄ := by
  unfold curve.Point.words
  have := x.property
  step*
  refine ⟨a1, a3, by simp, ?_, ?_⟩ <;> simp_all [half]
theorem half_length (x : Std.Array (Std.Array U8 L) 2#usize) {i} (h : i < 2) : (half x i).length = L.val := by
  have := x.property
  simp [half, bl, List.getElem?_eq_getElem (show i < x.val.length by scalar_tac)]
theorem aligned_spec (w : Slice U64) (n : Usize) : curve.aligned w n ⦃ r => if n.val ≤ w.length then ∃ s : Usize, r = .Ok s ∧ s.val < 8 else r = .Err () ⦄ := by
  unfold curve.aligned curve.check system.to_line
  have := (system.line w).isLt
  by_cases h : n.val ≤ w.length <;> simp [h, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem tables_spec {c : curve.Curve L} (r : Ready K c) {T} re (x : curve.Comb T) (n : Usize) (h8 : 8 ≤ n.val) : (∀ i t rest, Combed K re x n.val i t rest → curve.Curve.tables re c x n ⦃ y =>
      ∃ s, y = .Ok s ∧ n.val ≤ s.length + 7 ∧ Tabled C K.D K.X K.split i s.val t ∧ rest s.val ⦄) ∧ (Foreign K re x n.val → curve.Curve.tables re c x n ⦃ y => y = .Err () ⦄) := by
  classical
  have k (a b) : field.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by cases a <;> cases b <;> simp [field.Kind.Insts.CoreCmpPartialEqKind.eq, field.Kind.read_discriminant]
  unfold curve.Curve.tables curve.check
  simp only [k, r.params.field]
  obtain ⟨y, z, q⟩ := spec_imp_exists (show c.c.method >>> 8#i32 ⦃ y => y.val = K.layout ⦄ by
    have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    have := r.params.method; step*; simp [*, Nat.shiftRight_eq_div_pow]; omega)
  refine ⟨fun i t rest ⟨⟨h1, h0⟩, h2, s, h3, h4, h5, h6⟩ => ?_, fun ⟨s, h1, h2⟩ => ?_⟩
  · simp only [h3, h1, z, UScalar.eq_of_val_eq (j := y) (h0.trans q.symm), bind_tc_ok, ge_iff_le, UScalar.le_equiv, Slice.len_val, h4, decide_true, if_true, core.result.Result.Insts.CoreOpsTry.branch]
    step*
  · by_cases a : n.val ≤ s.val.length <;> by_cases b : x.field = K.f.kind <;> by_cases d : x.method = y <;>
      first | exact (h2.elim (not_lt.2 a) (·.elim (· b) (· (d ▸ q)))).elim | simp [h1, a, b, d, z, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem clear_spec (g : K.Good) {c : curve.Curve L} (r : Ready K c) {m u} (h : Constant K.D m K.free u) (hu : u ∈ K.D.highs 99 := by exact zero_high (by decide)) : curve.Curve.clear c m ⦃ _ => True ⦄ := by
  unfold curve.Curve.clear machine.END
  step*
  rw [r.params.field]
  apply spec_bind (g.obeys.wipe u hu s m s1 s2 s3 s4 ⟨?_, h, by simp [wipeRun], by simp [wipeRun], by simp [wipeRun], by simp_all [wipeRun]⟩)
  · rintro ⟨_, _, _⟩ _; simp
  · simp_all [wipeRun, nl, U64.size, U64.numBits]
set_option exponentiation.threshold 600 in
theorem digest_spec (g : K.Good) (f : Fine K) {c : comb.Parameters} (r : Params K c) {m v₀} (h : Constant K.D m K.free v₀) (d : Slice U8) (hv : v₀ ∈ K.D.highs 100) :
    curve.Parameters.digest_of c m d ⦃ m' => slotOf m' 19 = Exec.bits2int C.toParams (bl d.val) ∧ Constant K.D m' K.free v₀ ∧ Only 0 250 m m' ⦄ := by
  have k := g.ok.of false
  have hb : c.field.bits.val = C.bits := by rw [r.field, f.bits]; exact k.bits
  have hs : (C.bits + 7) / 8 = C.bytes := by rw [← k.size, ← k.bits]; rfl
  have small : C.bits ≤ 576 := by
    have := (Nat.pow_lt_pow_iff_right one_lt_two).1 (C.n_lower.trans (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ three_pos) k.small.1))
    omega
  unfold curve.Parameters.digest_of arch.drain machine.SLOT machine.LOAD machine.END
  have nb : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step*
  have hn : n.val = min d.length C.bytes := by
    rw [n_post, core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  have n72 : n.val ≤ 72 := by omega
  have e9 : i9.val = 2 + 2 ^ 8 * n.val + 2 ^ 16 * slot 19 := by
    have z : 2 ^ 32 ≤ Usize.size := by rw [Usize.size, Usize.numBits]; exact Nat.pow_le_pow_right two_pos nb
    have q : ∀ a ≤ 72, (2 ||| (a <<< 8 ||| 190 <<< 16) % 2 ^ 64) = 2 + 2 ^ 8 * a + 2 ^ 16 * slot 19 := by decide +kernel
    rw [i9_post, UScalar.val_or, i7_post, UScalar.cast_val_eq, i6_post, UScalar.val_or, i2_post, i5_post, i4_post, i3_post, i8_post, x_post,
      Nat.mod_eq_of_lt (b := Usize.size) (by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (b := Usize.size) (by omega)]
    exact q _ n72
  rw [r.field]
  apply spec_bind (g.obeys.digest n.val (by rw [Form.size, ← f.bits, ← r.field, hb]; omega) v₀ hv s m s1 d s2 s3
    ⟨by simp [digestRun, s_post, nl, e9], h, by simp [digestRun], by simp [digestRun, hn], by simp [digestRun], by simp_all [digestRun]⟩)
  rintro ⟨_, m1, _⟩ ⟨v, kept⟩
  have same : Only 190 199 m m1 := fun j hj => by
    by_cases l : j < 7704
    · exact kept j (by simp only [digestRun, List.mem_filter, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]; exact ⟨l, hj⟩)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have lt : ((bl d.val).take C.bytes).length = n.val := by simp [bl, hn, min_comm]
  have tk : (bl d.val).take n.val = (bl d.val).take C.bytes := by rw [← lt, List.length_take, ← List.take_eq_take_min]
  rw [← bits2int_take, Exec.bits2int, lt, Nat.shiftRight_eq_div_pow, ← tk, ← v, ← r.field]
  have c1 := (same.constant f (by decide) h).cool f.free.2
  have o1 : Only 0 250 m (cool m1) := fun j hj => (cool_at _ (by omega)).trans (same j (by omega))
  have s1 : slotOf (cool m1) 19 = slotOf m1 19 := Same.slot (l := number9 (slot 19)) (fun j hj => cool_at _ (by revert j; decide)) fun _ => id
  have l1 := m1.property
  simp only [bind_tc_ok]
  step as ⟨u, hu⟩; step as ⟨j, hj⟩; step as ⟨w, hw⟩; step as ⟨z, hz⟩; step as ⟨_, back, _, hk⟩
  have e : back z = cool m1 := by
    obtain rfl : j = 119#usize := UScalar.eq_of_val_eq hj
    rw [hk, cool, UScalar.eq_of_val_eq hz, hw, hu, getElem!_pos m1.val 119 (by simp)]; unfold machine.COLD; rfl
  simp only [e]
  step*
  · rw [i3_post] at *
    exact ⟨by rw [m'_post, a2_post, a1_post, i15_post, i14_post, hb, s1], m'_post1.constant f (by decide) c1, fun j hj => (m'_post1 j (by omega)).trans (o1 j hj)⟩
  · exact ⟨by rw [show 8 * n.val - C.bits = 0 by scalar_tac, s1]; simp, c1, o1⟩

end NistP.Small.Aeneas
