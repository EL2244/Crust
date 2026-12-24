import Refine.ChainBoard.Statement
import Refine.Seed.Proof.Pack
import Refine.Seed.Proof.OpenCode
import Refine.Seed.Proof.Tree
import Rust.Std.Spec

/-! # Sets of parties and bounds -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Refine.Seed Finset Rust

theorem ret {α : Type} {x : α} {p : α → Prop} (h : p x) : (ok x : Result α) ⦃ p ⦄ := (spec_ok x).2 h

/-! ## Sets of parties -/

theorem mem_parties {x : U128} {j : ℕ} : j ∈ parties x ↔ 1 ≤ j ∧ j ≤ 128 ∧ x.val.testBit (j - 1) := by
  simp [parties, and_assoc]

theorem parties_sub (x : U128) : parties x ⊆ Icc 1 128 := filter_subset _ _

@[simp] theorem parties_and (x y : U128) : parties (x &&& y) = parties x ∩ parties y := by
  ext j; simp only [mem_parties, mem_inter, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true]; tauto

@[simp] theorem parties_or (x y : U128) : parties (x ||| y) = parties x ∪ parties y := by
  ext j; simp only [mem_parties, mem_union, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]; tauto

@[simp] theorem parties_not (x : U128) : parties (~~~x) = Icc 1 128 \ parties x := by
  ext j
  have e : (~~~x).val = 2 ^ 128 - (x.val + 1) := by
    show (~~~x.bv).toNat = _
    rw [BitVec.toNat_not]; show 2 ^ 128 - 1 - x.val = _; omega
  have hx : x.val < 2 ^ 128 := x.hBounds
  simp only [mem_parties, mem_sdiff, mem_Icc, e, Nat.testBit_two_pow_sub_succ hx, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨a, b, -, d⟩; exact ⟨⟨a, b⟩, fun h => by simp [h.2.2] at d⟩
  · rintro ⟨⟨a, b⟩, d⟩; exact ⟨a, b, by omega, by simpa [a, b] using d⟩

theorem parties_inj {x y : U128} (h : parties x = parties y) : x = y := by
  apply UScalar.eq_of_val_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases c : i < 128
  · have := congrArg (i + 1 ∈ ·) h
    simp only [mem_parties, Nat.add_sub_cancel, eq_iff_iff] at this
    rw [Bool.eq_iff_iff]
    exact ⟨fun t => (this.1 ⟨by omega, by omega, t⟩).2.2, fun t => (this.2 ⟨by omega, by omega, t⟩).2.2⟩
  · have p : 2 ^ 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.hBounds p), Nat.testBit_lt_two_pow (lt_of_lt_of_le y.hBounds p)]

@[simp] theorem parties_zero : parties 0#u128 = ∅ := by ext j; simp [mem_parties]

theorem eq_zero_iff (x : U128) : x = 0#u128 ↔ parties x = ∅ :=
  ⟨fun h => h ▸ parties_zero, fun h => parties_inj (h.trans parties_zero.symm)⟩

theorem bne_zero_iff (x : U128) : (x != 0#u128) = true ↔ parties x ≠ ∅ := by
  rw [bne_iff_ne, Ne, eq_zero_iff]

theorem card_parties (x : U128) : ((List.range 128).filter x.val.testBit).length = #(parties x) := by
  have : parties x = ((range 128).filter fun i => x.val.testBit i).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext j
    simp only [mem_parties, mem_map, mem_filter, mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, b, c⟩ => ⟨j - 1, ⟨by omega, c⟩, by omega⟩, fun ⟨i, ⟨a, b⟩, c⟩ => by subst c; exact ⟨by omega, by omega, b⟩⟩
  rw [this, card_map]
  simp [Finset.card, Finset.filter, Finset.range, Multiset.range]

theorem card_le (x : U128) : #(parties x) ≤ 128 := (card_le_card (parties_sub x)).trans (by simp)

theorem count_spec (x : U128) : core.num.U128.count_ones x ⦃ r => (UScalar.cast .Usize r).val = #(parties x) ⦄ := by
  refine spec_mono (core.num.U128.count_ones_spec x) fun r h => ?_
  rw [← card_parties, ← h]; simp

theorem only_spec (j : U16) (h1 : 1 ≤ j.val) (h2 : j.val ≤ 128) : board.only j ⦃ x => x.val = 2 ^ (j.val - 1) ⦄ := by
  unfold board.only
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  rw [hx, hi, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
  simp only [U128.size, U128.numBits, UScalarTy.U128_numBits_eq]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem only_parties (j : U16) (h1 : 1 ≤ j.val) (h2 : j.val ≤ 128) : board.only j ⦃ x => parties x = {j.val} ⦄ := by
  refine spec_mono (only_spec j h1 h2) fun x h => ?_
  ext i
  simp only [mem_parties, h, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton]
  omega

/-- The bit of the party at place i of a list. -/
theorem only_at {β : Type} (i : Usize) (h : i.val < 128) (f : U128 → Result β) (P : β → Prop)
    (hf : ∀ x, parties x = {i.val + 1} → f x ⦃ P ⦄) :
    (do let a ← lift (UScalar.cast .U16 i); let b ← a + 1#u16; let x ← board.only b; f x) ⦃ P ⦄ := by
  have e : (UScalar.cast .U16 i).val = i.val := by simp; omega
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  refine spec_bind (only_parties b (by omega) (by omega)) fun x hx => hf x ?_
  rw [hx, hb, e]

/-! ## The numbers of steps -/

theorem add_isize (a b c : Isize) (h : a.val + b.val = c.val) : (a + b : Result Isize) = ok c := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (IScalar.add_spec (x := a) (y := b) (by rw [h]; scalar_tac)
    (by rw [h]; scalar_tac))
  rw [e]; congr 1; scalar_tac

theorem sums : (1#isize + 0#isize : Result Isize) = ok 1#isize ∧
    (1#isize + 1#isize : Result Isize) = ok 2#isize ∧
    (1#isize + 2#isize : Result Isize) = ok 3#isize ∧
    (1#isize + 3#isize : Result Isize) = ok 4#isize ∧
    (1#isize + 4#isize : Result Isize) = ok 5#isize ∧
    (1#isize + 6#isize : Result Isize) = ok 7#isize ∧
    (1#isize + 7#isize : Result Isize) = ok 8#isize ∧
    (1#isize + 8#isize : Result Isize) = ok 9#isize ∧
    (1#isize + 9#isize : Result Isize) = ok 10#isize ∧
    (17#isize + 0#isize : Result Isize) = ok 17#isize ∧
    (17#isize + 1#isize : Result Isize) = ok 18#isize ∧
    (17#isize + 3#isize : Result Isize) = ok 20#isize ∧
    (17#isize + 4#isize : Result Isize) = ok 21#isize ∧
    (17#isize + 7#isize : Result Isize) = ok 24#isize ∧
    (17#isize + 8#isize : Result Isize) = ok 25#isize ∧
    (17#isize + 9#isize : Result Isize) = ok 26#isize ∧
    (17#isize + 10#isize : Result Isize) = ok 27#isize := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact add_isize _ _ _ (by simp)

theorem casts : IScalar.hcast .U8 1#isize = 1#u8 ∧
    IScalar.hcast .U8 2#isize = 2#u8 ∧
    IScalar.hcast .U8 4#isize = 4#u8 ∧
    IScalar.hcast .U8 5#isize = 5#u8 ∧
    IScalar.hcast .U8 8#isize = 8#u8 ∧
    IScalar.hcast .U8 9#isize = 9#u8 ∧
    IScalar.hcast .U8 10#isize = 10#u8 ∧
    IScalar.hcast .U8 17#isize = 17#u8 ∧
    IScalar.hcast .U8 18#isize = 18#u8 ∧
    IScalar.hcast .U8 20#isize = 20#u8 ∧
    IScalar.hcast .U8 21#isize = 21#u8 ∧
    IScalar.hcast .U8 24#isize = 24#u8 ∧
    IScalar.hcast .U8 25#isize = 25#u8 ∧
    IScalar.hcast .U8 26#isize = 26#u8 ∧
    IScalar.hcast .U8 27#isize = 27#u8 ∧
    IScalar.hcast .U16 3#isize = 3#u16 ∧
    IScalar.hcast .U16 7#isize = 7#u16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UScalar.eq_of_val_eq; simp [IScalar.hcast_val_eq])

theorem u8_eq (x : U8) (k : ℕ) (h) : x = UScalar.ofNatCore k h ↔ x.val = k := by
  rw [UScalar.eq_equiv]; simp

/-! ## Bounds -/

theorem uadd (hw : Wide) {x y : Usize} (h : x.val + y.val < 2 ^ 64) : x + y ⦃ z => z.val = x.val + y.val ⦄ :=
  Usize.add_spec (by unfold Wide at hw; omega)
theorem umul (hw : Wide) {x y : Usize} (h : x.val * y.val < 2 ^ 64) : x * y ⦃ z => z.val = x.val * y.val ⦄ :=
  Usize.mul_spec (by unfold Wide at hw; omega)
theorem packed (hw : Wide) {x : Usize} (h : x.val < 2 ^ 62) :
    varve.field.packed_len x ⦃ z => z.val = packedLen x.val ∧ z.val ≤ 2 * x.val + 1 ⦄ :=
  spec_mono (Refine.Seed.Proof.packed_len_spec x (by unfold Wide at hw; unfold packedLen; omega)) fun _ e =>
    ⟨e, by rw [e]; unfold packedLen; omega⟩

theorem consts : varve.wire.DIGEST.val = 48 ∧ varve.wire.CAPSULE.val = 1568 ∧
    varve.wire.VERIFYING.val = 2592 ∧ varve.wire.SIGNATURE.val = 3309 ∧ varve.setup.WIDTH.val = 21 ∧
    varve.setup.TAIL.val = 205 ∧ varve_keys.secret.DIGITS.val = 44 ∧ varve_keys.ring.VECTOR.val = 1024 ∧
    board.LARGE.val = 4700 ∧ board.BLIND.val = 64 ∧ board.SKIPPED.val = 16 ∧ board.ENTRIES.val = 1024 := by
  unfold varve.wire.DIGEST varve.wire.CAPSULE varve.wire.VERIFYING varve.wire.SIGNATURE
    varve.setup.WIDTH varve.setup.TAIL varve_keys.secret.DIGITS varve_keys.ring.VECTOR board.LARGE board.BLIND
    board.SKIPPED board.ENTRIES
  simp

@[step] theorem coin_spec : varve.setup.COIN ⦃ x => x.val = 246 ⦄ := by
  have := consts
  unfold varve.setup.COIN
  step*

@[step] theorem squares_spec : varve_keys.secret.SQUARES ⦃ x => x.val = 8224 ⦄ := by
  have := consts
  unfold varve_keys.secret.SQUARES
  step*

theorem plan_sizes {pl : varve.setup.Plan} (h : PlanOk pl) :
    rowsOf pl ≤ 2 ^ 21 ∧ padAt pl (rowsOf pl + 1) ≤ 2 ^ 26 ∧ pairsLen pl ≤ 2 ^ 27 ∧ pl.count.val ≤ 2 ^ 14 := by
  obtain ⟨-, a, b, c, -⟩ := h
  have k : keyedBelow pl (rowsOf pl + 1) ≤ pl.count.val := by unfold keyedBelow; split <;> omega
  unfold pairsLen maskAt padAt at *
  unfold rowsOf at *
  omega

theorem slice_le {st : varve.setup.Setup} (v : ℕ) : Spec.slice st v ≤ 2 * v + 1 := by
  have : columnsOf st.f.val v ≤ v := by
    unfold columnsOf
    rcases v with _ | v
    · simp
    · exact Nat.div_le_of_le_mul (by nlinarith)
  unfold Spec.slice packedLen; omega

theorem spread_spec (hw : Wide) {st : varve.setup.Setup} (hf : st.f.val ≤ 128) (v : Usize) (hv : v.val ≤ 2 ^ 40) :
    board.spread st.f v ⦃ x => x.val = Spec.slice st v.val ⦄ := by
  unfold Wide at hw
  have := slice_le (st := st) v.val
  unfold board.spread
  step as ⟨c, hc⟩
  step with Refine.Seed.Proof.packed_len_spec as ⟨x, hx⟩
  · rw [hc]; unfold Spec.slice at this; omega
  · rw [hx, hc]; rfl

theorem max_part_le {st} (hs : SetupOk st) (step : ℕ) : maxPart st step ≤ 2 ^ 36 := by
  obtain ⟨h4, h128, hf, ht, hp⟩ := hs
  obtain ⟨a, b, c, d⟩ := plan_sizes hp
  have f43 : st.f.val ≤ 43 := by omega
  have m1 : 21 * st.n.val * rowsOf st.plan ≤ 21 * 128 * 2 ^ 21 := by gcongr
  have m2 : st.f.val * padAt st.plan (rowsOf st.plan + 1) ≤ 43 * 2 ^ 26 := by gcongr
  have m3 : (st.plan.count.val * 8268 + (st.t.val - st.f.val) - 1) / (st.t.val - st.f.val) ≤ 2 ^ 28 :=
    (Nat.div_le_self _ _).trans (by omega)
  unfold maxPart
  dsimp only
  split_ifs
  · unfold packedLen; omega
  · exact (slice_le _).trans (by omega)
  · unfold packedLen; omega
  · exact (slice_le _).trans (by omega)
  · exact (slice_le _).trans (by omega)
  · omega

theorem max_part_spec (hw : Wide) {st} (hs : SetupOk st) (step : U8) :
    board.max_part st step ⦃ x => x.val = maxPart st step.val ⦄ := by
  have hw' := hw
  unfold Wide at hw'
  obtain ⟨h4, h128, hf, ht, hp⟩ := hs
  obtain ⟨a, b, c, d⟩ := plan_sizes hp
  obtain ⟨-, -, pl⟩ := Refine.Seed.Proof.plans
  obtain ⟨rows, -, -, -, -, -, pad, -, pairs⟩ := pl _ hp
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, -⟩ := consts
  have m1 : 21 * st.n.val * rowsOf st.plan ≤ 21 * 128 * 2 ^ 21 := by gcongr
  have m2 : st.f.val * padAt st.plan (rowsOf st.plan + 1) ≤ 43 * 2 ^ 26 := by gcongr; omega
  unfold board.max_part maxPart
  simp only [sums, casts, lift, bind_tc_ok, u8_eq]
  split_ifs
  · refine spec_bind pairs fun i2 h2 => ?_
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step with Refine.Seed.Proof.packed_len_spec as ⟨i6, h6⟩
    · unfold packedLen; omega
    step as ⟨x, hx⟩
    · unfold packedLen at h6; scalar_tac
    rw [hx, h6, h5, h4, h3, h2, k2, k10]
  · step as ⟨i4, h4⟩
    refine spec_bind rows fun i5 h5 => ?_
    step as ⟨i6, h6⟩
    refine spec_bind rows fun i7 h7 => ?_
    step as ⟨i8, h8⟩
    refine spec_bind (pad i8 (by omega) (by omega)) fun i9 h9 => ?_
    rw [h8, h7] at h9
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    have e : i11.val = 21 * st.n.val * rowsOf st.plan + st.f.val * padAt st.plan (rowsOf st.plan + 1) := by
      rw [h11, h6, h4, h5, k5, h10, h9]
    exact e ▸ spread_spec hw (by omega) i11 (by omega)
  · step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    · omega
    refine spec_bind (core.num.Usize.div_ceil_spec i8 i9 (by omega)) fun dr hd => ?_
    have e : dr.val = (st.plan.count.val * 8268 + (st.t.val - st.f.val) - 1) / (st.t.val - st.f.val) := by
      rw [hd, h8, h7, h6, k7, h9]
    have l : dr.val ≤ 2 ^ 28 := e ▸ (Nat.div_le_self _ _).trans (by omega)
    step as ⟨i10, h10⟩
    step with Refine.Seed.Proof.packed_len_spec as ⟨i11, h11⟩
    · unfold packedLen; omega
    have l2 : i11.val ≤ 2 ^ 30 := by rw [h11]; unfold packedLen; omega
    step as ⟨i12, h12⟩
    step as ⟨x, hx⟩
    rw [hx, h12, h11, h10, e, k2, k10]
  · step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    have e : i9.val = st.plan.count.val * 8224 := by rw [h9, h8]
    exact e ▸ spread_spec hw (by omega) i9 (by omega)
  · step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    have e : i11.val = st.plan.count.val * 1229 := by rw [h11, h10, k8, k6]
    exact e ▸ spread_spec hw (by omega) i11 (by omega)
  · exact ret rfl

theorem max_entry_spec (hw : Wide) (n : Usize) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 32) :
    board.max_entry n ⦃ x => x.val = 16 + 48 + 593 + Consensus.Receipts.quorum n.val * 3310 ⦄ := by
  unfold Wide at hw
  obtain ⟨k1, k2, k3, k4, -⟩ := consts
  unfold board.max_entry board.COVER chain_core.committee.quorum chain_core.committee.faults Consensus.Receipts.quorum
    Consensus.Receipts.faults
  step*

theorem max_head_le {st} (hs : SetupOk st) (step : ℕ) : maxHead st step ≤ 2 ^ 43 := by
  have p := max_part_le hs
  obtain ⟨h4, h128, hf, ht, hp⟩ := hs
  obtain ⟨a, b, c, d⟩ := plan_sizes hp
  have f43 : st.f.val ≤ 43 := by omega
  have m1 : st.f.val * (48 + maxPart st 2) ≤ 43 * (48 + 2 ^ 36) := by gcongr; exact p 2
  have m2 : st.f.val * (1568 + packedLen (pairsLen st.plan)) ≤ 43 * 2 ^ 29 := by gcongr; unfold packedLen; omega
  have m3 : 21 * rowsOf st.plan * st.f.val ≤ 21 * 2 ^ 21 * 43 := by gcongr
  have := p 8; have := p 20; have := p 25
  unfold maxHead
  dsimp only
  split_ifs <;> (try unfold packedLen at *) <;> omega

theorem max_body_spec (hw : Wide) {st} (hs : SetupOk st) (step : U8) :
    board.max_body st step ⦃ x => 8 + 48 * st.n.val + x.val + 4700 = maxHead st step.val ⦄ := by
  have part := max_part_spec hw hs
  have p := max_part_le hs
  obtain ⟨h4, h128, hf, ht, hp⟩ := hs
  obtain ⟨a, b, c, d⟩ := plan_sizes hp
  obtain ⟨rows, -, -, -, -, -, -, -, pairs⟩ := Refine.Seed.Proof.plans.2.2 _ hp
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, -⟩ := consts
  have f43 : st.f.val ≤ 43 := by omega
  have two : (2#usize).val = 2 := rfl
  have three : (3#usize).val = 3 := rfl
  unfold board.max_body maxHead
  simp only [sums, casts, lift, bind_tc_ok, u8_eq]
  split_ifs
  · refine spec_bind (umul hw (by rw [k9, two]; omega)) fun i hi => spec_mono (uadd hw (by rw [hi, k9, two]; omega)) fun x hx => ?_
    rw [hx, hi, k9, k2, two]
  · refine spec_bind (part _) fun i6 (h6 : i6.val = maxPart st 2) => ?_
    have := p 2
    refine spec_bind (uadd hw (by omega)) fun i7 h7 => ?_
    have : st.f.val * i7.val ≤ 43 * 2 ^ 37 := by gcongr; omega
    exact spec_mono (umul hw (by omega)) fun x hx => by rw [hx, h7, h6, k1]
  · refine spec_bind pairs fun i6 h6 => spec_bind (packed hw (by omega)) fun i7 ⟨h7, l7⟩ => ?_
    refine spec_bind (uadd hw (by omega)) fun i8 h8 => ?_
    have : st.f.val * i8.val ≤ 43 * 2 ^ 37 := by gcongr; omega
    exact spec_mono (umul hw (by omega)) fun x hx => by rw [hx, h8, h7, h6, k2]
  · refine spec_bind rows fun i8 h8 => spec_bind (umul hw (by rw [k5]; omega)) fun i9 h9 => ?_
    rw [k5] at h9
    have : i9.val * st.f.val ≤ 2 ^ 26 * 43 := by gcongr; omega
    refine spec_bind (umul hw (by omega)) fun i10 h10 => spec_mono (packed hw (by omega)) fun x hx => ?_
    rw [hx.1, h10, h9, h8]
  · exact spec_mono (part _) fun x hx => by rw [hx]; rfl
  · refine spec_bind (part _) fun i6 (h6 : i6.val = maxPart st 20) => ?_
    have := p 20
    exact spec_mono (uadd hw (by omega)) fun x hx => by rw [hx, h6, k1]
  · refine spec_bind (umul hw (by rw [k7]; omega)) fun i hi => spec_mono (packed hw (by rw [hi, k7]; omega)) fun x hx => ?_
    rw [hx.1, hi, k7]
  · exact spec_mono (part _) fun x hx => by rw [hx]; rfl
  · refine spec_bind (umul hw (by rw [three]; omega)) fun i16 h16 => ?_
    rw [three] at h16
    refine spec_bind (umul hw (by rw [k10]; omega)) fun i17 h17 => ?_
    rw [k10] at h17
    refine spec_bind (packed hw (by omega)) fun i18 ⟨h18, l18⟩ => spec_mono (uadd hw (by omega)) fun x hx => ?_
    rw [hx, h18, h17, h16, k2]

theorem max_head_spec (hw : Wide) {st} (hs : SetupOk st) (step : U8) :
    board.max_head st step ⦃ x => x.val = maxHead st step.val ⦄ := by
  have le := max_head_le hs step.val
  have n128 := hs.2.1
  obtain ⟨k1, -, -, -, -, -, -, -, k9, -⟩ := consts
  have eight : (8#usize).val = 8 := rfl
  unfold board.max_head
  refine spec_bind (umul hw (by rw [k1]; omega)) fun i hi => ?_
  rw [k1] at hi
  refine spec_bind (uadd hw (by omega)) fun i1 h1 => spec_bind (max_body_spec hw hs step) fun i2 h2 => ?_
  exact spec_bind (uadd hw (by omega)) fun i3 h3 => spec_mono (uadd hw (by omega)) fun x hx => by omega

theorem max_stored_spec (hw : Wide) {st} (hs : SetupOk st) (size : U32) :
    board.max_stored st size ⦃ x => x.val = size.val + 4 + 6753 * st.n.val ⦄ := by
  unfold Wide at hw
  obtain ⟨h4, h128, -⟩ := hs
  obtain ⟨k1, k2, k3, -⟩ := consts
  unfold board.max_stored
  step*

theorem bound_spec (step : U8) : board.bound step ⦃ b => b = true ↔ BoundStep step.val ⦄ := by
  unfold board.bound BoundStep
  simp only [sums, casts, lift, bind_tc_ok, u8_eq]
  split_ifs <;> simp [*]

/-- The rules of a set-up in range have the sizes of the model. -/
theorem rules_fit {st} (hs : SetupOk st) (H) : (rulesOf st H).Fits := by
  obtain ⟨h4, h128, hf, ht, -⟩ := hs
  refine ⟨by show 0 < st.n.val; omega, hf, by show st.t.val = _; rw [ht, hf]; rfl, ?_, ?_, fun h => ?_⟩
  · show 0 < maxPart st 2
    simp [maxPart]
  · show 0 < maxPart st 18
    simp [maxPart]
  · show 0 < maxPart st 20
    have h : 0 < st.plan.count.val := h
    have : 0 < columnsOf st.f.val (st.plan.count.val * 8224) := Nat.div_pos (by omega) (by omega)
    simp only [maxPart, Spec.slice, packedLen]
    simp; omega

end Refine.ChainBoard.Proof
