import Refine.Mqom.Proof.Rounds
import Refine.Mqom.Proof.Blocks
/-! Sets of parties, and the helpers of lib.rs -/
namespace Refine.Mqom
open Faest hiding Params PK
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom TfCore mqom_threshold
open tf_threshold.parties
variable {n : Nat} {x y : U32} {Q H : Vector Bool n}

/-- The members of a set of holders, for any protocol. -/
abbrev listed (Q : Vector Bool n) : List (Fin n) := (List.finRange n).filter (Q[·])

/-- The members of any set. -/
def ones (x : U32) : List Nat := (List.range 32).filter x.val.testBit

theorem testBit_high (x : U32) {j : Nat} (h : 32 ≤ j) : x.val.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) h))

theorem mem_ones {j : Nat} : j ∈ ones x ↔ x.val.testBit j := by
  have := testBit_high x (j := j)
  simp only [ones, List.mem_filter, List.mem_range]; grind

theorem SetOf.get (h : SetOf x Q) (j : Fin n) : x.val.testBit j = Q[j] := by simp [h j, Vector.getD]

theorem SetOf.ones (h : SetOf x Q) : ones x = (listed Q).map (·.val) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _)
    (List.pairwise_map.2 ((List.pairwise_lt_finRange n).filter _)) fun j => ?_
  rw [mem_ones, h j]
  by_cases hj : j < n
  · simp [Vector.getD, hj]; exact ⟨fun e => ⟨⟨j, hj⟩, e, rfl⟩, fun ⟨_, e, e'⟩ => by subst e'; exact e⟩
  · simp [Vector.getD, hj]; omega

theorem exists_setOf (x : U32) : ∃ Q : Vector Bool 32, SetOf x Q :=
  ⟨.ofFn (x.val.testBit ·), fun j => by
    by_cases hj : j < 32
    · simp [Vector.getD, hj]
    · simp [Vector.getD, hj, testBit_high x (Nat.le_of_not_lt hj)]⟩

theorem length_ones (x : U32) : (ones x).length ≤ 32 := (List.length_filter_le ..).trans (by simp)

@[step] theorem contains_spec (x : U32) (i : U8) : PartySet.contains x i ⦃ b => b = x.val.testBit i.val ⦄ := by
  have e : ∃ j : U32, j.val = i.val ∧ core.convert.IntoFrom.into core.convert.FromU32U8 i = ok j :=
    ⟨core.convert.num.FromU32U8.from i, by simp, rfl⟩
  obtain ⟨j, hj, e⟩ := e
  simp only [PartySet.contains, core.num.U32.checked_shr, e, bind_tc_ok, hj]
  split
  · simp only [core.option.Option.is_some_and, Std.lift, bind_tc_ok, spec_ok,
      PartySet.contains.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once, UScalar.eq_equiv, UScalar.val_and]
    show decide ((x.bv >>> i.val).toNat &&& 1 = 1) = _
    simp [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod, Bool.eq_iff_iff]
  · simp [core.option.Option.is_some_and, testBit_high x (Nat.le_of_not_lt ‹_›)]

@[step] theorem len_spec (x : U32) : PartySet.len x ⦃ k => k.val = (ones x).length ∧ k.val ≤ 32 ⦄ := by
  have := length_ones x
  have := usize_big
  simp only [PartySet.len, core.num.U32.count_ones, bind_tc_ok, spec_ok, List.countP_eq_length_filter]
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by cases System.Platform.numBits_eq <;> simp [*])]
  show (BitVec.ofNat 32 (ones x).length).toNat = _ ∧ (BitVec.ofNat 32 (ones x).length).toNat ≤ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

@[step] theorem members_spec (x : U32) : members x ⦃ l => l.val.map (·.val) = ones x ⦄ := by
  have := usize_big
  unfold members members_loop
  step
  refine span_loop steps8 _ (fun k l => l.val.map (·.val) = (List.range k).filter x.val.testBit) _ _ _ _
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' l _ hi e hl
    have : l.val.length ≤ i.val := by simpa [← hl] using List.length_filter_le x.val.testBit (List.range i.val)
    simp only [members_loop.body, e, bind_tc_ok, List.range_succ, List.filter_append]
    step*
    · simp_all
    · simp_all
  · intro it it' l e hl
    simp [members_loop.body, e, hl, ones]

theorem is_subset_spec (hx : SetOf x Q) (hy : SetOf y H) :
    PartySet.is_subset x y ⦃ b => b = (listed Q).all (· ∈ listed H) ⦄ := by
  simp only [PartySet.is_subset, Std.lift, bind_tc_ok, spec_ok]
  rw [Bool.eq_iff_iff]
  have e : x &&& ~~~y = 0#u32 ↔ ∀ j, x.val.testBit j → y.val.testBit j := by
    rw [UScalar.eq_equiv_bv_eq, BitVec.eq_of_getLsbD_eq_iff]
    refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
    · have hl : j < 32 := Nat.lt_of_not_le fun l => by simp [testBit_high x l] at hj
      have : y.bv[j] = true := by simpa [hl, show x.bv[j] = true from hj] using h j hl
      exact this
    · have : x.bv[j] = true → y.bv[j] = true := h j
      simpa [show j < 32 from hj] using this
  simp only [decide_eq_true_eq, e, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, ← hx.get, ← hy.get]
  refine ⟨fun h j => h j, fun h j hj => ?_⟩
  by_cases hn : j < n
  · exact h ⟨j, hn⟩ hj
  · simp [hx j, Vector.getD, hn] at hj

theorem set_eq_spec (hx : SetOf x Q) (hy : SetOf y H) :
    PartySet.Insts.CoreCmpPartialEqPartySet.eq x y ⦃ b => b = decide (Q = H) ⦄ := by
  simp only [PartySet.Insts.CoreCmpPartialEqPartySet.eq, spec_ok, decide_eq_decide]
  refine ⟨fun e => Thr.vext fun j => by rw [← hx.get, ← hy.get, e], fun e => ?_⟩
  exact UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun j => by rw [hx j, hy j, e])

@[step] theorem set_to_bytes_spec (x : U32) : PartySet.to_bytes x ⦃ a => bits a.val = toBits x.bv ⦄ :=
  (spec_ok _).2 (u32_to_le x)
@[step] theorem set_from_bytes_spec (a) : PartySet.from_bytes a ⦃ x => toBits x.bv = bits a.val ⦄ := by
  simp only [PartySet.from_bytes, Std.lift, bind_tc_ok, spec_ok, u32_from_le]
  exact Faest.toBits_ofBits (by simp)
theorem SetOf.bits (h : SetOf x Q) : toBits x.bv = tab 32 (Q.getD · false) := by
  simp only [toBits, tab, ← h _]; rfl

theorem take_array_spec (N : Usize) (b : Slice U8) (start : Usize) (h : start.val + N.val ≤ b.val.length) :
    mqom_threshold.array N b start ⦃ a => a.val = (b.val.drop start.val).take N.val ⦄ := array_spec N b start h

theorem encode_blocks_spec (l : Slice K) (h : 16 * l.val.length ≤ Usize.max) :
    mqom_threshold.encode l ⦃ b => bits b.val = l.val.flatMap (toBits ·.val) ⦄ := by
  unfold mqom_threshold.encode
  step as ⟨i1⟩
  exact spec_mono (append_spec (alloc.vec.Vec.with_capacity U8 i1) l (by simpa [alloc.vec.Vec.with_capacity])) fun r hr => by
    simpa [alloc.vec.Vec.with_capacity] using hr.1

theorem flatMap_blockAt (k : Nat) (x : Bits) (h : x.length = 128 * k) : (tab k (blockAt x)).flatMap (toBits ·.val) = x := by
  induction k generalizing x with
  | zero => simp_all [tab]
  | succ k ih =>
    conv => rhs; rw [← List.take_append_drop 128 x, ← ih (x.drop 128) (by simp; omega)]
    simp [tab, List.range_succ_eq_map, blockAt, TfCore.toBits_ofBits (show 128 ≤ x.length by omega), Nat.mul_succ,
      List.flatMap_map, Nat.add_comm 128]

theorem decode_blocks_spec (b : Slice U8) (h : b.val.length % 16 = 0) : mqom_threshold.decode b ⦃ r =>
    ∃ l, r = .Ok l ∧ bits b.val = l.val.flatMap (toBits ·.val) ⦄ := by
  obtain ⟨v, e, hv⟩ := spec_imp_exists (parse_blocks_spec b)
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (Usize.div_spec (x := b.len) (y := 16#usize) (by simp))
  simp only [mqom.blocks.parse, ek, bind_tc_ok] at e
  simp only [mqom_threshold.decode, ek, bind_tc_ok]
  step
  rw [ite_eq_right (by simp; scalar_tac), show decode_loop _ b _ = _ from e]
  simp only [bind_tc_ok, spec_ok]
  exact ⟨v, rfl, by rw [hv, flatMap_blockAt _ _ (by simp; omega)]⟩

end Refine.Mqom
