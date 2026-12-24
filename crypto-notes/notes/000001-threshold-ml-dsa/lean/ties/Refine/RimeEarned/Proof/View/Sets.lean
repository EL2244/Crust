import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Frame
/-! # Views and sets -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Views
open Basics
theorem fixed_eq (h : IsRow x ρ) : params.Kind.Insts.CoreCmpPartialEqKind.eq x.kind .Fixed = ok (decide (ρ.kind = .fixed)) := by
  rw [kind_eq, h.kind]; rfl
theorem view_spec (C : Laws φ) (h : IsGroup gx g) (fd) (set : U64) (list sums : Slice U8) (hl : list.length + sums.length ≤ 2 ^ 30) :
    view.first gx fd set list sums ⦃ r => bytes r.val = g.view φ (bytes fd.val) set.val (bytes list.val) (bytes sums.val) ⦄ := by
  have := @usize_big
  unfold view.first Group.view
  simp only [lift, bind_tc_ok, fixed_eq h.row, decide_eq_true_iff]
  refine spec_bind (h_spec _ "view" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (part_spec h1 _ (by simp [l1]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  have l2 : f2.input.length = 144 := by rw [l2, l1]; simp
  split_ifs
  · refine spec_bind (part_spec h2 _ (by omega)) fun f4 ⟨h4, l4⟩ => ?_
    refine spec_bind (part_spec h4 _ (by omega)) fun f5 ⟨h5, _⟩ => ?_
    refine spec_mono (public_spec C h5 _) fun a e => ?_
    rw [e, ← h.names.2.1]; simp [Head.hash]
  · refine spec_bind (part_spec h2 _ (by simp [l2]; omega)) fun f3 ⟨h3, l3⟩ => ?_
    have l3 : f3.input.length = 160 := by rw [l3, l2]; simp
    refine spec_bind (part_spec h3 _ (by omega)) fun f4 ⟨h4, l4⟩ => ?_
    refine spec_bind (part_spec h4 _ (by omega)) fun f5 ⟨h5, _⟩ => ?_
    refine spec_mono (public_spec C h5 _) fun a e => ?_
    rw [e, ← u64_to_le, ← h.names.2.1]; simp [Head.hash]
theorem view2_spec (C : Laws φ) (h : IsRow x g.ρ) (vw) (u v w : Slice U8) (hl : u.length + v.length + w.length ≤ 2 ^ 30) :
    view.second x vw u v w ⦃ r => bytes r.val = g.view₂ φ (bytes vw.val) (bytes u.val) (bytes v.val) (bytes w.val) ⦄ := by
  have := @usize_big
  unfold view.second Group.view₂
  simp only [lift, bind_tc_ok, fixed_eq h, decide_eq_true_iff]
  split_ifs
  · exact (spec_ok _).2 rfl
  refine spec_bind (h_spec _ "view2" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (part_spec h1 _ (by omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by omega)) fun f3 ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by omega)) fun f4 ⟨h4, _⟩ => ?_
  refine spec_mono (public_spec C h4 _) fun a e => ?_
  rw [e]; simp [Head.hash]
theorem view3_spec (C : Laws φ) (h : IsRow x g.ρ) (vw mu) (v w : Slice U8) (hl : v.length + w.length ≤ 2 ^ 30) :
    view.third x vw mu v w ⦃ r => bytes r.val = g.view₃ φ (bytes vw.val) (bytes mu.val) (bytes v.val) (bytes w.val) ⦄ := by
  have := @usize_big
  unfold view.third Group.view₃
  simp only [lift, bind_tc_ok, fixed_eq h, decide_eq_true_iff]
  split_ifs
  · exact (spec_ok _).2 rfl
  refine spec_bind (h_spec _ "view3" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (part_spec h1 _ (by simp [l1]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  have l2 : f2.input.length = 144 := by rw [l2, l1]; simp
  refine spec_bind (part_spec h2 _ (by omega)) fun f3 ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by omega)) fun f4 ⟨h4, _⟩ => ?_
  refine spec_mono (public_spec C h4 _) fun a e => ?_
  rw [e]; simp [Head.hash]
theorem base_le (ρ : Row) : ρ.base ≤ 1 := by unfold Row.base; split <;> omega
theorem members_spec (h : IsRow x ρ) (set : U64) : view.members x set ⦃ v => nats v.val = ρ.members set.val ⦄ := by
  have big := @usize_big
  have := base_le ρ
  unfold view.members view.members_loop Row.members
  refine span_loop steps16 _ (fun k (v : alloc.vec.Vec U16) => nats v.val = ((List.range k).filter set.val.testBit).map (· + ρ.base))
    _ _ _ _ rfl ?_ ?_
  · intro i it it' v _ h2 e hv
    have h2 : i.val < 64 := h2
    have l : v.val.length ≤ 64 := by
      rw [← nats_length, hv, List.length_map]; exact (List.length_filter_le _ _).trans (by simp; omega)
    unfold view.members_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨y, hy⟩
    have b : y &&& 1#u64 = 1#u64 ↔ set.val.testBit i.val := by
      rw [UScalar.eq_equiv, UScalar.val_and, hy, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
      exact (iff_of_eq (congrArg (· = 1) (Nat.and_one_is_mod _))).trans decide_eq_true_iff.symm
    simp only [lift, bind_tc_ok]
    rw [List.range_succ, List.filter_append, List.map_append, ← hv]
    split_ifs with c
    · refine spec_bind (first_party_spec h) fun p hp => ?_
      step as ⟨j, hj⟩
      step as ⟨w, hw⟩
      exact .inl ⟨_, rfl, by simp [hw, nats, b.1 c, hj, hp]⟩
    · exact (spec_ok _).2 (.inl ⟨_, rfl, by simp [mt b.2 c]⟩)
  · intro it it' v e hv
    unfold view.members_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem quorum_spec (h : IsRow x ρ) (set : U64) : view.quorum x set ⦃ b => b = true ↔ ρ.Quorum set.val ⦄ := by
  have := h.sizes.N; have en := h.n; have et := h.t
  unfold view.quorum Row.Quorum
  step as ⟨y, hy⟩
  have b : y = 0#u64 ↔ set.val < 2 ^ ρ.N := by
    rw [UScalar.eq_equiv, hy, en, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_zero_iff_lt (by positivity)
  split_ifs with c
  · refine spec_bind (members_spec h set) fun v hv => (spec_ok _).2 ?_
    rw [decide_eq_true_iff, UScalar.eq_equiv, ← hv, nats_length, et]
    simp [b.1 c]
  · exact (spec_ok _).2 ⟨nofun, fun d => absurd (b.2 d.1) c⟩
theorem mem_members {set i : ℕ} : i ∈ ρ.members set ↔ ρ.base ≤ i ∧ i - ρ.base < 64 ∧ set.testBit (i - ρ.base) := by
  simp only [Row.members, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨by rintro ⟨a, h, rfl⟩; simpa using h, fun h => ⟨_, h.2, by omega⟩⟩
theorem members_rise (set : ℕ) : (ρ.members set).Pairwise (· < ·) :=
  (List.pairwise_lt_range.filter _).map _ fun _ _ h => Nat.add_lt_add_right h _
theorem quorum_range {set i : ℕ} (h : ρ.Quorum set) (hi : i ∈ ρ.members set) : ρ.base ≤ i ∧ i < ρ.base + ρ.N := by
  obtain ⟨a, -, b⟩ := mem_members.1 hi
  refine ⟨a, ?_⟩
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at b
  cases b
end Views
end Refine.RimeEarned
