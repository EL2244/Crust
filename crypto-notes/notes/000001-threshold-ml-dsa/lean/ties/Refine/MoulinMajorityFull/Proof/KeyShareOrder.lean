import Refine.MoulinMajorityFull.Proof.KeyShareCommittee
open Rust MoulinMajority.Approvals
open MoulinMajority moulin_majority_full.key_share
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code Classical
open Common (Bytes Dig)

theorem fromLE_toNat (l : List Byte) : (BitVec.fromLEBytes l).toNat = l.foldr (fun b a => b.toNat + 256 * a) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    rw [BitVec.fromLEBytes]
    simp only [List.foldr_cons, ← ih]
    have hb : b.toNat < 2 ^ 8 := b.isLt
    have hl := (BitVec.fromLEBytes l).isLt
    have e : 2 ^ (8 * (b :: l).length) = 2 ^ (8 * l.length) * 2 ^ 8 := by rw [List.length_cons, Nat.mul_succ, pow_add]
    have one : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, e,
      Nat.mod_eq_of_lt (by nlinarith), Nat.mod_eq_of_lt (a := (BitVec.fromLEBytes l).toNat) (by nlinarith),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; nlinarith), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
    omega
theorem label_order_spec (a : Array U8 32#usize) : order a ⦃ r => r.val = orderNo (bytes a.val) ⦄ := by
  have la : a.val.length = 32 := a.property
  unfold order
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  step as ⟨x3, e3⟩
  step as ⟨x4, e4⟩
  step as ⟨x5, e5⟩
  step as ⟨x6, e6⟩
  step as ⟨x7, e7⟩
  have et : a.val.take 8 = [x0, x1, x2, x3, x4, x5, x6, x7] := by
    refine List.ext_getElem (by simp [la]) fun i h1 h2 => ?_
    have : i < 8 := by simpa using h2
    interval_cases i <;> simp [*]
  have word : ∀ y : Array U8 8#usize, (core.num.U64.from_le_bytes y).val =
      (y.val.map U8.bv).foldr (fun b a => b.toNat + 256 * a) 0 := fun y => by
    rw [← fromLE_toNat]; rfl
  rw [orderNo, ← bytes_take, et, word]
  simp only [Array.make, Array.from_val, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, bytes_cons, bytes_nil, Rust.byte_val]
  rfl
theorem precedes_spec {r s : Committee} (h : CommitteeFits (bytes r.val)) (h' : CommitteeFits (bytes s.val)) :
    Committee.precedes r s ⦃ b => b = true ↔ orderNo (labelOf (bytes r.val)) < orderNo (labelOf (bytes s.val)) ∧
      titleOf (bytes r.val) = titleOf (bytes s.val) ⦄ := by
  unfold Committee.precedes
  refine spec_bind (committee_label_spec h) fun a ha => spec_bind (label_order_spec a) fun i hi => ?_
  refine spec_bind (committee_label_spec h') fun b hb => spec_bind (label_order_spec b) fun j hj => ?_
  rw [← ha, ← hb, ← hi, ← hj]
  split
  · next yes =>
    refine spec_bind (committee_title_spec h) fun u hu => spec_bind (committee_title_spec h') fun v hv => ?_
    rw [Code.array_eq, spec_ok, decide_eq_true_iff, fixed_inj u.property v.property, ← hu, ← hv, bytes_inj]
    exact (and_iff_right (by scalar_tac)).symm
  · next no => exact (spec_ok _).2 (iff_of_false (by simp) fun e => no (by have := e.1; scalar_tac))
theorem apart_spec {r s : Committee} (h : CommitteeFits (bytes r.val)) (h' : CommitteeFits (bytes s.val)) :
    Committee.apart r s ⦃ b => b = true ↔
      ∀ j < committeeSize (bytes s.val), ∀ i < committeeSize (bytes r.val), hostAt (bytes r.val) i ≠ hostAt (bytes s.val) j ⦄ := by
  have lr := committee_length h
  have ls := committee_length h'
  have most := h'.most
  unfold Committee.apart Committee.apart_loop
  refine spec_bind (second h') fun n hn => Early.span_loop Early.steps8 _ (fun k x => x = r ∧
    ∀ j < k, ∀ i < committeeSize (bytes r.val), hostAt (bytes r.val) i ≠ hostAt (bytes s.val) j) _ _ _ _ ⟨rfl, fun _ h => by cases h⟩ ?_ ?_
  · rintro i it it' _ - hi e ⟨rfl, hx⟩
    simp only [Committee.apart_loop.body, e, bind_tc_ok]
    refine spec_bind (second h) fun m hm => ?_
    step as ⟨a, ha⟩
    refine spec_bind (key_at_spec _ a (by omega) (by rw [Code.deref_val]; omega)) fun k hk => ?_
    refine spec_bind (party_of_spec _ m k (by rw [Code.deref_val]; omega)) fun o ho => ?_
    rw [hk, ha, Nat.add_sub_cancel, Code.deref_val, Code.deref_val, hm] at ho
    rcases o with _ | c
    · refine (spec_ok _).2 (.inl ⟨_, rfl, rfl, fun j hj => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · exact hx j c
      · exact ho
    · obtain ⟨j, hj, -, e⟩ := ho
      exact (spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun g => g _ (hn ▸ hi) j hj e⟩)
  · rintro it it' _ e ⟨rfl, hx⟩
    simp only [Committee.apart_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, iff_of_true rfl fun j hj => hx j (lt_max_of_lt_right (hn ▸ hj))⟩
end Refine.MoulinMajorityFull
