import Refine.StatelessKeygen.Proof.Coord.Shape
import Refine.StatelessKeygen.Proof.Copies
import Refine.StatelessKeygen.Proof.RoundTrip
import Refine.StatelessKeygen.Proof.Write
/-! # The source of stamps -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

theorem stamped_spec (w : Words64) (s : Std.Array U8 32#usize) (x : Slice U8) (h : x.val.length < 2 ^ 50) :
    keygen.wire.stamped s x ⦃ r => bytes r.val = stamped (bytes s.val) (bytes x.val) ⦄ := by
  have := big64 w
  have k : keygen.wire.STAMPED = 17#u8 := by unfold keygen.wire.STAMPED; rfl
  unfold keygen.wire.stamped
  simp only [lift, bind_tc_ok, k]
  have e0 : (alloc.slice.Slice.into_vec (Array.make 1#usize [17#u8] : Std.Array U8 1#usize).to_slice).val = [17#u8] := by
    simp [alloc.slice.Slice.into_vec, Std.Array.make]
  step as ⟨v, ev⟩
  have : v.val.length = 33 := by rw [ev, e0]; simp
  step as ⟨r, er⟩
  rw [er, ev, e0, bytes_append, bytes_append, to_slice_val]; rfl
theorem stamp_length (C : Calls) (f π n) : (C.stamp f π n).length = 32 := by simp [Calls.stamp, Calls.key, Mldsa.read]
theorem stamped_length (s x : Bytes) : (stamped s x).length = 1 + s.length + x.length := by simp [stamped, Nat.add_assoc]

variable [Outside] {C : Calls}
theorem put_spec (law : Laws C) (w : Words64) (s : Stamps) (π) (x : Slice U8) (hx : x.val.length < 2 ^ 50) (hc : s.count.val < 2 ^ 32) :
    Stamps.put s π x ⦃ r s' => bytes r.val = stamped (C.stamp (bytes s.fresh.val) (bytes π.val) s.count.val) (bytes x.val) ∧
      s'.fresh = s.fresh ∧ s'.awaited = s.awaited ∧ s'.count.val = s.count.val + 1 ⦄ := by
  have := big64 w
  unfold Stamps.put
  simp only [lift, bind_tc_ok, ct.open_slice]
  step as ⟨c, ec⟩
  step with code_fixed_spec c π.to_slice (by simp [ec]; omega) as ⟨c1, e1, l1⟩
  step with code_fixed_spec c1 (core.num.U64.to_le_bytes s.count).to_slice (by simp [ec] at l1 ⊢; omega) as ⟨c2, e2, l2⟩
  refine spec_bind (law.derive _ _ _ (by simp [Stateless.Brief]) (by simp [ec, Stateless.Brief] at l1 l2 ⊢; omega)) fun a ea => ?_
  refine spec_bind (stamped_spec w a x hx) fun r er => (spec_ok _).2 ⟨?_, rfl, rfl, ?_⟩
  · rw [er, ea, deref_val, e2, e1, ec, to_slice_val, to_slice_val, to_slice_val, u64_to_le]; rfl
  · simp only [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalar.size, U64.size, U64.numBits]; omega)
omit [Outside] in
theorem close_spec (s : Stamps) (j : Usize) (hj : j.val < 4) (v) : Stamps.close s j v ⦃ b s' =>
    (b = true ↔ s.awaited.val[j.val]! = some v) ∧ s' = if b then { s with awaited := s.awaited.set j none } else s ⦄ := by
  unfold Stamps.close
  step as ⟨o, eo⟩
  have ea : s.awaited.val[j.val]! = o := by rw [eo, getElem!_pos]
  simp only [options_eq, bind_tc_ok, ea]
  split
  · rename_i c
    step as ⟨a, e⟩
    simpa [e] using c
  · rename_i c
    simpa using c

omit [Outside] in
theorem awaits_spec (c : Coordinator) (j : Usize) : Coordinator.awaits c j ⦃ b => b = true ↔ j.val < 4 ∧
    (c.asked.val[j.val]!.isSome ∧ c.replies.val[j.val]!.isNone ∨
      c.ending.due.val[j.val]! = true ∧ c.stamps.awaited.val[j.val]!.isSome) ⦄ := by
  unfold Coordinator.awaits
  have := parties
  split
  · have : ¬ j.val < 4 := by scalar_tac
    simp [this]
  have hj : j.val < 4 := by scalar_tac
  have at_ {α : Type} [Inhabited α] (a : Std.Array α 4#usize) : Array.index_usize a j = ok a.val[j.val]! := by
    obtain ⟨x, e, h⟩ := spec_imp_exists (Array.index_usize_spec a j (by simpa using hj))
    rw [e, h, getElem!_pos]
  simp only [at_, bind_tc_ok, core.option.Option.is_some, core.option.Option.is_none, hj, true_and]
  cases c.asked.val[j.val]!.isSome <;> cases c.replies.val[j.val]!.isNone <;> cases c.ending.due.val[j.val]! <;>
    cases c.stamps.awaited.val[j.val]!.isSome <;> simp

/-- Stamped, on the sources alone. -/
def Row (C : Calls) (P : Bytes → Prop) (s : Stamps) (π : Bytes) (l : List (Usize × alloc.vec.Vec U8)) (s' : Stamps) : Prop :=
  s'.fresh = s.fresh ∧ s'.count.val = s.count.val + l.length ∧ ∀ x ∈ l.zipIdx, ∃ y, P y ∧
    bytes x.1.2.val = stamped (C.stamp (bytes s.fresh.val) π (s.count.val + x.2)) y
omit [Outside] in
theorem Row.nil {P s π} : Row C P s π [] s := ⟨rfl, rfl, nofun⟩
omit [Outside] in
theorem Row.push {P s π l t t' y} (h : Row C P s π l t) (hy : P y) (j) {r : alloc.vec.Vec U8}
    (e : bytes r.val = stamped (C.stamp (bytes t.fresh.val) π t.count.val) y) (f : t'.fresh = t.fresh)
    (n : t'.count.val = t.count.val + 1) : Row C P s π (l ++ [(j, r)]) t' := by
  refine ⟨f.trans h.1, by rw [n, h.2.1]; simp [Nat.add_assoc], fun x hx => ?_⟩
  rw [List.zipIdx_append, List.mem_append] at hx
  refine hx.elim (h.2.2 x) fun hx => ?_
  obtain rfl : x = ((j, r), l.length) := by simpa using hx
  exact ⟨y, hy, by rw [e, h.1, h.2.1]⟩
omit [Outside] in
theorem Row.same {P s π t} (h : Row C P s π [] t) (a : t.awaited = s.awaited) : t = s := by
  obtain ⟨f, n, -⟩ := h
  cases s; cases t
  simp only [List.length_nil, Nat.add_zero] at f n a
  rw [f, a, UScalar.eq_of_val_eq n]

end Refine.StatelessKeygen.Coord
