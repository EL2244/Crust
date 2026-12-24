import Refine.OwnKeys.Proof.Sender
import Refine.OwnKeys.Proof.Lists
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]

@[step] theorem take_spec (n : Usize) (x : Slice U8) (a : Usize) (h : a.val + n.val ≤ x.val.length) :
    take n x a ⦃ r => r.val = (x.val.drop a.val).take n.val ⦄ := by
  unfold take
  have := x.property
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨s, hs, hl⟩
  have : (Array.repeat n 0#u8).to_slice.length = s.length := by rw [hl]; simp; omega
  step as ⟨s2, h2⟩
  have : s2.val.length = n.val := by rw [h2]; simp only [Slice.length] at hl; omega
  rw [Array.from_slice_val _ _ this, h2, hs, List.slice, hi]; simp

/-- The slot s holds the part z. -/
def Is (s : Slot) (z : Part) : Prop := s.c = z.1 ∧ Holds s.e z.2.1 ∧ s.h = z.2.2
@[step] theorem slot_at_spec (x : Slice U8) (a : Usize) (h : a.val + 1632 ≤ x.val.length) : slot_at x a ⦃ o => match o with
    | some s => ∃ z, Is s z ∧ ((bytes x.val).drop a.val).take 1632 = slotBytes (some z)
    | none => ∀ z, ((bytes x.val).drop a.val).take 1632 ≠ slotBytes (some z) ⦄ := by
  unfold slot_at
  have := x.property
  have h1 : table.KEM_BYTES.val = 1568 := by simp [table.KEM_BYTES]
  have h2 : field.VALUE_BYTES.val = 32 := by simp [field.VALUE_BYTES]
  have cut : ((bytes x.val).drop a.val).take 1632 = bytes ((x.val.drop a.val).take 1568) ++
      bytes ((x.val.drop (a.val + 1568)).take 32) ++ bytes ((x.val.drop (a.val + 1568 + 32)).take 32) := by
    simp only [bytes_take, bytes_drop, ← List.drop_drop]
    rw [show 1632 = 1568 + 32 + 32 by rfl, List.take_add, List.take_add, List.drop_drop (i := 32), ← List.drop_drop]
  step as ⟨i, hi⟩
  step as ⟨e, he⟩
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq, WP.spec_ok]
    intro z hz
    rw [cut, slotBytes] at hz
    have l1 : z.1.val.length = 1568 := z.1.property
    obtain ⟨h3, _⟩ := List.append_inj hz (by simp [pack_length, l1]; omega)
    obtain ⟨_, h4⟩ := List.append_inj h3 (by simp [l1]; omega)
    exact ho z.2.1 (by rw [he, hi, h1]; exact h4)
  | some v =>
    obtain ⟨y, hy, hp⟩ := ho
    simp only [branch_some, bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨g, hg⟩
    refine ⟨(c, y, g), ⟨rfl, hy, rfl⟩, ?_⟩
    rw [cut, slotBytes, ← hp, he, hc, hg, hi2, hi1, hi, h1, h2]

theorem parse_spec (tb : table.Table) (x : Slice U8) (hg : Good N tb) : parse tb x ⦃ o => match o with
    | some p => ∃ b : Message N, Shows tb x.val b ∧ b.2 = (p.2.w, p.2.v) ∧
        List.Forall₂ Is p.1.val ((List.ofFn b.1).filterMap id)
    | none => ¬ ∃ b : Message N, Shows tb x.val b ⦄ := by
  unfold parse
  have big := usize_big
  have hN := hg.small
  have hs := slots_le hg
  have len : ∀ b : Message N, Shows tb x.val b → x.val.length = 1632 * tb.slots.val + 96 := fun b hb => by
    have := congrArg List.length hb.1
    rw [encode_eq, List.length_append, flat_length, parts_length hg hb.2] at this
    simpa using this
  step as ⟨i, hi⟩
  step as ⟨en, hen⟩
  rw [hi] at hen
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  split
  · rename_i h
    simp only [WP.spec_ok]
    rintro ⟨b, hb⟩
    have := len b hb
    simp only [nums] at h
    omega
  rename_i h
  have hx : x.val.length = 1632 * tb.slots.val + 96 := by simp only [nums] at h; omega
  have loop : parse_loop { start := 0#usize, «end» := tb.slots } x (alloc.vec.Vec.with_capacity Slot tb.slots) ⦃ sl =>
      (∃ zs, zs.length = tb.slots.val ∧ List.Forall₂ Is sl.val zs ∧ (bytes x.val).take (1632 * tb.slots.val) = flat zs) ∨
      (sl.val.length < tb.slots.val ∧ ∃ i < tb.slots.val, ∀ z, ((bytes x.val).drop (1632 * i)).take 1632 ≠ slotBytes (some z)) ⦄ := by
    unfold parse_loop
    refine index_loop _ (fun n (sl : alloc.vec.Vec Slot) =>
      (∃ zs, zs.length = n ∧ List.Forall₂ Is sl.val zs ∧ (bytes x.val).take (1632 * n) = flat zs) ∨
      (sl.val.length < n ∧ ∃ i < n, ∀ z, ((bytes x.val).drop (1632 * i)).take 1632 ≠ slotBytes (some z))) _ _ _ _
      (by simp) (.inl ⟨[], by simp [flat]⟩) ?_ ?_
    · intro j it it' sl hj e hI
      have hl : sl.val.length ≤ j.val := by
        rcases hI with ⟨zs, h1, h2, _⟩ | ⟨h1, _⟩
        exacts [by rw [h2.length_eq, h1], h1.le]
      simp only [parse_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨at', hat⟩
      have hat' : at'.val = 1632 * j.val := by rw [hat, ha]; omega
      step as ⟨o, ho⟩
      cases o with
      | none => exact WP.spec_ok _ |>.2 ⟨_, rfl, .inr ⟨by omega, j.val, by omega, hat' ▸ ho⟩⟩
      | some s =>
        obtain ⟨z, hz, hc⟩ := ho
        simp only []
        step as ⟨sl', hsl⟩
        refine ⟨_, rfl, ?_⟩
        rcases hI with ⟨zs, h1, h2, h3⟩ | ⟨h1, i, hi, h2⟩
        · refine .inl ⟨zs ++ [z], by simp [h1], hsl ▸ List.rel_append h2 (.cons hz .nil), ?_⟩
          rw [flat_snoc, ← h3, ← hc, hat', Nat.mul_succ, List.take_add]
        · exact .inr ⟨by simp [hsl]; omega, i, by omega, h2⟩
    · intro it it' sl e hI
      simp only [parse_loop.body, e, bind_tc_ok]
      exact WP.spec_ok _ |>.2 ⟨_, rfl, hI⟩
  step with loop as ⟨sl, hsl⟩
  rcases hsl with ⟨zs, h1, h2, h3⟩ | ⟨h1, j, hj, h2⟩
  · rw [if_neg (by simp only [nums]; rw [h2.length_eq, h1]; simp)]
    step as ⟨w, hw⟩
    step as ⟨i5, hi5⟩
    step as ⟨v, hv⟩
    obtain ⟨b, hb, e1, e2⟩ := exists_shows hg (x := x.val) zs w v h1 (by
      rw [← h3, hw, hv, hi5, show en.val = 1632 * tb.slots.val by omega, ← bytes_take, ← bytes_append, ← bytes_append, bytes_inj,
        ← List.drop_drop, ← List.take_add, List.take_of_length_le (l := x.val.drop _) (by simp; omega), List.take_append_drop])
    exact ⟨b, hb, e1, e2 ▸ h2⟩
  · rw [if_pos (by simp only [nums]; omega)]
    simp only [WP.spec_ok]
    rintro ⟨b, hb⟩
    refine h2 (((List.ofFn b.1).filterMap id)[j]'(by rw [parts_length hg hb.2]; exact hj)) ?_
    exact (congrArg (fun l => (l.drop (1632 * j)).take 1632) (hb.1.trans (encode_eq b))).trans (flat_chunk _ _ _ _)
end Refine.OwnKeys
