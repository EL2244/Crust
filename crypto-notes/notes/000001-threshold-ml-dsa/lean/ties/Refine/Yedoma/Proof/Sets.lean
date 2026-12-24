import Refine.Yedoma.Statement.Profile
import Refine.Yedoma.Proof.Basics
import Rust.Std.Spec
import Rust.Std.Extra.CountOnes
/-! # Members, turns and panels -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 orOrder)

theorem mem_listed {U : U32} {j : ℕ} : j ∈ listed U ↔ j < 32 ∧ U.val.testBit j := by simp [listed]
theorem card_le (U : U32) : card U ≤ 32 := by
  simpa [card, listed] using List.length_filter_le U.val.testBit (List.range 32)
theorem listed_nodup (U : U32) : (listed U).Nodup := List.nodup_range.filter _
@[step] theorem holds_spec (l : rule.Limits) (r : U64) : rule.Limits.holds l r ⦃ b => b = true ⦄ := by
  simp [rule.Limits.holds]
theorem low_bit {x : ℕ} {i b : U32} {j : ℕ} (ei : i.val = x >>> j) (eb : b.val = (i &&& 1#u32).val) : b = 1#u32 ↔ x.testBit j := by
  rw [UScalar.eq_equiv, eb, UScalar.val_and, ei, Nat.testBit, Nat.and_comm]
  simp [Nat.one_and_eq_mod_two]
@[step] theorem members_spec (U : U32) : seed_engine.program.members U ⦃ r => nats r.val = listed U ⦄ := by
  unfold seed_engine.program.members seed_engine.program.members_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = (List.range k).filter U.val.testBit) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro j it it' o hj e h
    have hj : j.val < 32 := hj
    simp only [seed_engine.program.members_loop.body, e, bind_tc_ok]
    step as ⟨i, ei, _⟩
    step as ⟨b, eb, _⟩
    have hb := low_bit ei eb
    have hl : o.val.length ≤ j.val := by
      have := congrArg List.length h
      simpa [nats, this] using (this ▸ List.length_filter_le _ _ : (nats o.val).length ≤ (List.range j.val).length)
    rw [List.range_succ, List.filter_append]
    split <;> rename_i c
    · step as ⟨o1, h1⟩
      exact ⟨_, rfl, by simp [h1, nats, ← h, hb.1 c]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [h, mt hb.2 c]⟩
  · intro it it' o e h
    simp only [seed_engine.program.members_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem count_ones_spec (U : U32) : core.num.U32.count_ones U ⦃ r => r.val = card U ⦄ := by
  have := card_le U
  simp only [core.num.U32.count_ones, spec_ok]
  exact word32_val (n := card U) (by omega)
theorem inTurn_length (U : U32) (turn size : ℕ) : (inTurn U turn size).length = size := by simp [inTurn]
theorem mem_inTurn {U : U32} {turn size j : ℕ} (h : 0 < card U) (hj : j ∈ inTurn U turn size) : j ∈ listed U := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
  have : (turn + i) % card U < (listed U).length := Nat.mod_lt _ h
  rw [getElem!_pos (listed U) _ this]
  exact List.getElem_mem _
theorem inTurn_nodup {U : U32} {turn size : ℕ} (h : size ≤ card U) : (inTurn U turn size).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  have p (i : ℕ) : (turn + i) % card U < (listed U).length := Nat.mod_lt _ (by omega)
  rw [getElem!_pos (listed U) _ (p a), getElem!_pos (listed U) _ (p b), (listed_nodup U).getElem_inj_iff] at e
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' turn e) (by omega) (by omega)
theorem testBit_fold (l : List ℕ) (j : ℕ) : (l.foldr (fun j U => 2 ^ j ||| U) 0).testBit j ↔ j ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff, List.mem_cons, eq_comm]
theorem testBit_setOf {l : List ℕ} {j : ℕ} : (setOf l).val.testBit j ↔ j < 32 ∧ j ∈ l := by
  have : (setOf l).val = l.foldr (fun j U => 2 ^ j ||| U) 0 % 2 ^ 32 := rfl
  rw [this, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff, testBit_fold]
theorem card_setOf {l : List ℕ} (h : l.Nodup) (hl : ∀ j ∈ l, j < 32) : card (setOf l) = l.length :=
  ((List.perm_ext_iff_of_nodup (listed_nodup _) h).2 fun j => by
    rw [mem_listed, testBit_setOf]; exact ⟨fun x => x.2.2, fun x => ⟨hl j x, hl j x, x⟩⟩).length_eq
theorem mem_panel {U : U32} {turn size j : ℕ} (h : 0 < card U) (hj : (panel U turn size).val.testBit j) : U.val.testBit j :=
  (mem_listed.1 (mem_inTurn h (testBit_setOf.1 hj).2)).2
theorem card_panel {U : U32} {turn size : ℕ} (h : size ≤ card U) : card (panel U turn size) = size := by
  rcases Nat.eq_zero_or_pos size with rfl | p
  · simp [panel, inTurn, card_setOf]
  · rw [panel, card_setOf (inTurn_nodup h) fun j hj => (mem_listed.1 (mem_inTurn (by omega) hj)).1, inTurn_length]
@[step] theorem in_turn_spec (h64 : Words64) (U : U32) (turn size : Usize) (h : size.val = 0 ∨ 0 < card U) (hs : turn.val + size.val < 2 ^ 64) :
    profile.in_turn U turn size ⦃ r => nats r.val = inTurn U turn.val size.val ⦄ := by
  have w : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, show System.Platform.numBits = 64 from h64]
  unfold profile.in_turn profile.in_turn_loop
  step as ⟨all, hall⟩
  have hl : all.val.length = card U := by rw [card, ← hall]; simp [nats]
  refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = inTurn U turn.val k) _ _ _ _ (by simp)
    (by simp [nats, inTurn, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro j it it' o hj e ho
    simp only [profile.in_turn_loop.body, e, bind_tc_ok]
    have lo : o.val.length = j.val := by rw [← inTurn_length U turn.val j.val, ← ho]; simp [nats]
    step as ⟨i1, e1⟩
    step as ⟨i3, e3⟩
    have : i3.val < all.val.length := by rw [e3]; exact Nat.mod_lt _ (by simp; omega)
    step as ⟨i4, e4⟩
    step as ⟨o1, h1⟩
    refine ⟨_, rfl, ?_⟩
    rw [h1, inTurn, List.range_succ, List.map_append, ← inTurn, ← ho, ← hall, ← hl]
    simp only [nats, List.map_append, List.map_cons, List.map_nil, e4, ← e1]
    simp at e3
    simp [← e3, this]
  · intro it it' o e h
    simp only [profile.in_turn_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem panel_spec (h64 : Words64) (U : U32) (turn size : Usize) (h : size.val = 0 ∨ 0 < card U) (hs : turn.val + size.val < 2 ^ 64) :
    profile.panel U turn size ⦃ r => r = panel U turn.val size.val ⦄ := by
  unfold profile.panel profile.panel_loop
  step as ⟨l, hl⟩
  have small : ∀ j ∈ nats l.val, j < 32 := fun j hj => by
    rw [hl] at hj
    rcases h with h | h
    · simp [inTurn, h] at hj
    · exact (mem_listed.1 (mem_inTurn h hj)).1
  refine index_loop _ (fun k (o : U32) => ∀ j, o.val.testBit j ↔ j ∈ (nats l.val).take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' o hj e ho
    simp only [profile.panel_loop.body, e, bind_tc_ok]
    have hj : j.val < l.val.length := by simpa using hj
    step as ⟨i1, e1⟩
    have s1 : i1.val < 32 := small _ (List.mem_map.2 ⟨_, e1 ▸ List.getElem_mem hj, rfl⟩)
    step as ⟨i2, e2, _⟩
    have e2' : i2.val = 2 ^ i1.val := by
      rw [e2, Nat.shiftLeft_eq, U32.size, U32.numBits]
      simpa using Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two s1)
    step as ⟨o1, h1, _⟩
    refine ⟨_, rfl, fun k => ?_⟩
    rw [h1, UScalar.val_or, e2', Nat.testBit_or, List.take_add_one, List.mem_append, ← ho, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_iff, eq_comm (b := k)]
    simp [nats, hj, e1]
  · intro it it' o e ho
    simp only [profile.panel_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 ?_)⟩
    rw [ho, panel, testBit_setOf, ← hl, List.take_of_length_le (by simp [nats])]
    exact ⟨fun x => ⟨small j x, x⟩, fun x => x.2⟩

theorem Proof.onSets : OnSets := fun h => ⟨holds_spec, by simp [rule.Limits.ALL], fun U => ⟨members_spec U, count_ones_spec U,
  fun turn size a b => ⟨in_turn_spec h U turn size a b, panel_spec h U turn size a b⟩⟩⟩

end Refine.Yedoma
