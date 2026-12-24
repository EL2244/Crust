import Refine.Ogive.Proof.Stage.Tools
/-! # Masks, and reads of tables at secret places -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}

theorem stage_spread_spec (x : U64) : stage.spread x ⦃ m => Mask m (x.val.testBit 0 = true) ⦄ := by
  unfold stage.spread
  simp only [lift, bind_tc_ok, core.num.U64.wrapping_neg, core.hint.black_box, spec_ok]
  refine Mask.of_val ?_
  have e : (x &&& 1#u64).val = x.val % 2 := and_low (k := 1) rfl
  show (-(x &&& 1#u64).bv).toNat = _
  rw [BitVec.toNat_neg]
  show (2 ^ 64 - (x &&& 1#u64).val) % 2 ^ 64 = _
  rw [e, Nat.testBit_zero]
  simp only [UScalarTy.numBits]
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;> simp [h]
theorem under_eq (r : switch.Rule) : stage.under r = ok ⟨BitVec.allOnes 64⟩ := by
  unfold stage.under switch.kept
  simp only [lift, bind_tc_ok, core.num.U64.wrapping_neg]
  rfl
omit X in
theorem and_ones (x : U64) : x &&& (⟨BitVec.allOnes 64⟩ : U64) = x := ueq (by
  show x.bv &&& BitVec.allOnes 64 = x.bv
  exact BitVec.and_allOnes)
omit X in
/-- The test of equality on two small words. -/
theorem equal_bit (a b : U32) (ha : a.val < 2 ^ 31) (hb : b.val < 2 ^ 31) :
    (core.num.U32.wrapping_sub (a ^^^ b) 1#u32).val >>> 31 = if a.val = b.val then 1 else 0 := by
  have h1 : (a ^^^ b).val = a.val ^^^ b.val := by simp
  have h2 : a.val ^^^ b.val < 2 ^ 31 := Nat.xor_lt_two_pow ha hb
  rw [core.num.U32.wrapping_sub_val_eq, size_eq, h1, Nat.shiftRight_eq_div_pow]
  have h3 : a.val ^^^ b.val = 0 ↔ a.val = b.val := Nat.xor_eq_zero_iff
  show ((a.val ^^^ b.val) + (4294967296 - 1)) % 4294967296 / 2147483648 = _
  generalize a.val ^^^ b.val = z at h2 h3 ⊢
  by_cases c : a.val = b.val
  · rw [if_pos c, h3.2 c]
  · have : z ≠ 0 := fun n => c (h3.1 n)
    rw [if_neg c]; omega
theorem entry_spec (table : Slice U64) (a : U32) (hl : table.val.length ≤ 128) (ha : a.val < table.val.length) :
    stage.entry table a ⦃ r => r = table.val[a.val]! ⦄ := by
  unfold stage.entry stage.entry_loop
  refine index_loop _ (fun k (o : U64) => o.val = if a.val < k then (table.val[a.val]!).val else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < table.val.length := by simpa using hi
    simp only [stage.entry_loop.body, e, bind_tc_ok, lift]
    step as ⟨t, ht⟩
    have ci : (UScalar.cast .U32 i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step as ⟨u, hu⟩
    rw [equal_bit _ a (by omega) (by omega), ci] at hu
    refine spec_bind (stage_spread_spec _) fun m hm => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have c : (core.convert.num.FromU64U32.from u).val = u.val := by simp
    have e1 := hm.and_right t
    rw [c, hu] at e1
    have e2 : (o ||| (t &&& m)).val = o.val ||| (t &&& m).val := by simp
    rw [e2, e1, ho]
    by_cases h : i.val = a.val
    · have : t = table.val[a.val]! := by rw [ht, getElem!_pos table.val a.val ha]; simp [h]
      simp [h, this]
    · have : (a.val < i.val + 1) = (a.val < i.val) := propext (by omega)
      simp [h, this]
  · intro it it' o e ho
    simp only [stage.entry_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by
      have : a.val < (Slice.len table).val := by simpa using ha
      rw [if_pos this] at ho
      exact UScalar.eq_of_val_eq ho⟩
theorem bit_spec (w : U128) (v : U32) (size : Usize) (hs : size.val ≤ 128) (hv : v.val < size.val) :
    stage.bit w v size ⦃ r => r.val = (w.val.testBit v.val).toNat ⦄ := by
  unfold stage.bit stage.bit_loop
  refine index_loop _ (fun k (o : U64) => o.val = if v.val < k then (w.val.testBit v.val).toNat else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    simp only [stage.bit_loop.body, e, bind_tc_ok, lift]
    step as ⟨t, ht⟩
    have ci : (UScalar.cast .U32 i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step as ⟨u, hu⟩
    rw [equal_bit _ v (by omega) (by omega), ci] at hu
    refine ⟨_, rfl, ?_⟩
    have c : (core.convert.num.FromU64U32.from u).val = u.val := by simp
    have e0 : (UScalar.cast .U64 t &&& 1#u64).val = (w.val.testBit i.val).toNat := by
      rw [and_low (k := 1) rfl, UScalar.cast_val_eq, ht, Nat.mod_mod_of_dvd _ (by simp [UScalarTy.numBits]), Nat.testBit_eq_decide_div_mod_eq,
        Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (w.val / 2 ^ i.val) with h | h <;> simp [h]
    have e2 : (o ||| ((UScalar.cast .U64 t &&& 1#u64) &&& core.convert.num.FromU64U32.from u)).val =
      o.val ||| ((UScalar.cast .U64 t &&& 1#u64).val &&& (core.convert.num.FromU64U32.from u).val) := by simp
    rw [e2, e0, c, hu, ho]
    by_cases h : i.val = v.val
    · cases hb : w.val.testBit v.val <;> simp [h, hb]
    · have : (v.val < i.val + 1) = (v.val < i.val) := propext (by omega)
      simp [h, this]
  · intro it it' o e ho
    simp only [stage.bit_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [if_pos hv] at ho⟩

/-- One level of the turn. -/
theorem turn_level (table : Slice U64) (len : Usize) (step : I32) (v : alloc.vec.Vec U64) (m : U64) {c : Prop} [Decidable c] {e k : ℕ}
    (hm : Mask m c) (hl : len.val = 2 ^ e) (he : e ≤ 7) (hk : step.val = k) (hke : k < e) (hv : v.val = table.val)
    (ht : table.val.length = 2 ^ e) : stage.turn_loop0_loop0 ⟨0#usize, len⟩ table len step v m ⦃ r => r.val.length = 2 ^ e ∧
      ∀ x < 2 ^ e, r.val[x]! = table.val[(x + if c then 2 ^ k else 0) % 2 ^ e]! ⦄ := by
  have p7 : 2 ^ e ≤ 128 := Nat.pow_le_pow_right (by decide) he
  have pk : 2 ^ k ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega : k ≤ 7)
  have pos : 0 < 2 ^ e := by positivity
  unfold stage.turn_loop0_loop0
  refine index_loop _ (fun i (r : Slice U64) => r.val.length = 2 ^ e ∧ ∀ x < 2 ^ e, r.val[x]! =
    if x < i then table.val[(x + if c then 2 ^ k else 0) % 2 ^ e]! else table.val[x]!) _ _ _ _ (by simp) ⟨ht, by simp⟩ ?_ ?_
  · rintro i it it' r hi e' ⟨h1, h2⟩
    simp only [stage.turn_loop0_loop0.body, e', bind_tc_ok, lift]
    refine spec_bind (vec_at _ _ (by rw [hv]; omega)) fun a ha => spec_bind (one_shl _ hk (by omega)) fun b eb => ?_
    refine spec_bind (size_add _ _ (by omega)) fun d hd => spec_bind (size_mod _ _ (by omega)) fun f hf => ?_
    have lf : f.val < 2 ^ e := by rw [hf, hl]; exact Nat.mod_lt _ pos
    refine spec_bind (vec_at _ _ (by rw [hv]; omega)) fun g hg => spec_bind (slice_at _ _ (by omega)) fun t ht' => ?_
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by rw [hs]; simpa using h1, fun x hx => ?_⟩
    by_cases hx' : x = i.val
    · subst hx'
      have e1 : t = table.val[i.val]! := by
        have := h2 _ hx
        rw [if_neg (by omega)] at this
        rw [← this, ht']
      have e2 : a = table.val[i.val]! := by rw [ha, hv]
      have e3 : g = table.val[(i.val + 2 ^ k) % 2 ^ e]! := by rw [hg, hv, hf, hd, eb, hl]
      rw [hs, if_pos (by omega)]
      simp only [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega : i.val < r.val.length), Option.getD_some]
      have sw := hm.swap_left a g
      have cm : m &&& (a ^^^ g) = (a ^^^ g) &&& m := ueq (BitVec.and_comm _ _)
      rw [e1, ← e2, cm, sw]
      split
      · rw [e3]; simp [List.getElem!_eq_getElem?_getD]
      · rw [e2, Nat.add_zero, Nat.mod_eq_of_lt hx]; simp [List.getElem!_eq_getElem?_getD]
    · have := h2 x hx
      rw [hs]
      simp only [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hx')] at this ⊢
      rw [this]
      have : (x < i.val + 1) = (x < i.val) := propext (by omega)
      simp only [this]
  · rintro it it' r e' ⟨h1, h2⟩
    simp only [stage.turn_loop0_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun x hx => by rw [h2 x hx, if_pos (by omega)]⟩
theorem turn_spec (table : Slice U64) (by' : U32) {e : ℕ} (hl : table.val.length = 2 ^ e) (he : e ≤ 7) :
    stage.turn table by' ⦃ r => r.val.length = table.val.length ∧
      ∀ x < 2 ^ e, r.val[x]! = table.val[(x + by'.val) % 2 ^ e]! ⦄ := by
  have p7 : 2 ^ e ≤ 128 := Nat.pow_le_pow_right (by decide) he
  have pos : 0 < 2 ^ e := by positivity
  unfold stage.turn
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  unfold stage.turn_loop0
  refine loop.spec_decr_nat (fun (y : Slice U64 × I32 × alloc.vec.Vec U64) => e - y.2.1.val.toNat)
    (fun (y : Slice U64 × I32 × alloc.vec.Vec U64) => ∃ k ≤ e, y.2.1.val = k ∧ y.1.val.length = 2 ^ e ∧ y.2.2.val.length = 2 ^ e ∧
      ∀ x < 2 ^ e, y.1.val[x]! = table.val[(x + by'.val % 2 ^ k) % 2 ^ e]!) _ _ _ ?_
    ⟨0, by omega, rfl, hl, by have : z.val.length = (Slice.len table).val := lz; simpa [hl] using this,
      fun x hx => by simp [Nat.mod_one, Nat.mod_eq_of_lt hx]⟩
  rintro ⟨t, st, old⟩ ⟨k, hk, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  have pk : 2 ^ k ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega : k ≤ 7)
  simp only [stage.turn_loop0.body]
  refine spec_bind (one_shl _ h1 (by omega)) fun b eb => ?_
  have ll : (Slice.len table).val = 2 ^ e := by simpa using hl
  split
  · rename_i c
    have c : 2 ^ k < 2 ^ e := by rw [← eb, ← ll]; exact c
    have ke : k < e := (Nat.pow_lt_pow_iff_right (by decide)).1 c
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    step as ⟨s1, hs1⟩
    · simp only [Slice.length]; rw [h2]; exact h3
    step as ⟨u, hu, hu'⟩
    refine spec_bind (stage_spread_spec _) fun m hm => ?_
    refine spec_bind (turn_level t _ st _ m hm ll he h1 ke (by simp [hs1]) h2) fun r ⟨r1, r2⟩ => ?_
    step as ⟨st', hst⟩
    refine ⟨⟨k + 1, ke, by rw [hst, h1]; rfl, r1, by simp [hs1, h2], fun x hx => ?_⟩, by omega⟩
    rw [r2 x hx, h4 _ (Nat.mod_lt _ pos)]
    have c1 : (core.convert.num.FromU64U32.from u).val = by'.val / 2 ^ k := by
      simp [hu, h1, Nat.shiftRight_eq_div_pow]
    rw [c1, Nat.testBit_zero, Nat.mod_add_mod, Nat.mod_pow_succ]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one (by'.val / 2 ^ k) with h | h <;> simp [h] <;> omega
  · rename_i c
    have c : ¬ 2 ^ k < 2 ^ e := by rw [← eb, ← ll]; exact c
    obtain rfl : k = e := by
      by_contra n
      exact c (Nat.pow_lt_pow_right (by decide) (by omega))
    exact (spec_ok _).2 ⟨by rw [h2, hl], fun x hx => by rw [h4 x hx, Nat.add_mod_mod]⟩
end Refine.Ogive
