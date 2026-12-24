import Refine.MoulinMajorityFull.Proof.CheckTests
open moulin_majority_full.quorum moulin_majority_full.shamir
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable {F K ι : Type} {R : F → K → Prop}

theorem Tab.forall₂ {l : List F} {n : ℕ} {f : ℕ → K} : Tab R l n f ↔ List.Forall₂ R l ((List.range n).map f) := by
  rw [List.forall₂_iff_get]
  simp only [List.length_map, List.length_range, List.get_eq_getElem, List.getElem_map, List.getElem_range]
  exact ⟨fun h => ⟨h.1, fun i hi _ => h.2 i hi⟩, fun h => ⟨h.1, fun i hi => h.2 i hi (h.1 ▸ hi)⟩⟩
variable [_root_.Field K] [DecidableEq K]
theorem opened_spec (I : field.Scalar F) {L : link.received.Received} {side : Side} {k : Usize} {c : Quorum}
    (hc : link.received.Received.impl.quorum L = ok c) {a n f : ℕ} {ls : List ι} {x : ι → ℕ} {col : ι → ℕ → K}
    (hf : f + 1 ≤ ls.length) (hn : (numL (ls.map x) : List K).Nodup)
    (places : c.places side ⦃ r => r.start.val = a ∧ r.end.val = a + ls.length ⦄)
    (row : ∀ (p : Usize) (h : p.val - a < ls.length), a ≤ p.val → check.vector L p k ⦃ s => ∀ rows : alloc.vec.Vec F,
      rows.val.length ≤ n * ls.length → wire.read_into I s rows ⦃ r => ∃ y, r.val = rows.val ++ y ∧ Tab R y n (col ls[p.val - a]) ⦄ ⦄)
    (fit : c.points side ⦃ v => Fit.at_zero I v.deref c.f ⦃ T => ∀ rows : Slice F,
      List.Forall₂ R rows.val (rowsOf ls n col) → Fit.read I T rows ⦃ r =>
        List.Forall₂ R r.1.val ((FitL.atZero (ls.map x) f : FitL K).read (rowsOf ls n col)).1 ∧
        (r.2 = none ↔ ((FitL.atZero (ls.map x) f : FitL K).read (rowsOf ls n col)).2 = none) ⦄ ⦄ ⦄) :
    Opens I R L side k n (fun g => zeroOf x ls f (col · g)) (Cols x ls f n col) := by
  unfold Opens check.opened check.opened_loop
  simp only [hc, bind_tc_ok]
  refine spec_bind places fun ⟨s, e⟩ ⟨hs, he⟩ => ?_
  dsimp only at hs he
  refine spec_bind (span_loop _ (fun p rows => List.Forall₂ R rows.val (rowsOf (ls.take (p - a)) n col))
    (fun rows => List.Forall₂ R rows.val (rowsOf ls n col)) _ _ _ (by omega) (by simp [hs, rowsOf]) ?_ ?_) fun rows hr => ?_
  · intro p it it' rows h1 h2 ei hr
    simp only [check.opened_loop.body, ei, bind_tc_ok, uncurry_apply_pair]
    have hp : p.val - a < ls.length := by omega
    refine spec_bind (row p hp (by omega)) fun v hv => spec_bind (hv rows ?_) fun r ⟨y, er, hy⟩ => ?_
    · rw [hr.length_eq, rowsOf_length]; exact Nat.mul_le_mul_left _ (List.length_take_le' _ _)
    · refine ⟨_, rfl, ?_⟩
      rw [er, show p.val + 1 - a = p.val - a + 1 by omega, List.take_succ_eq_append_getElem hp, rowsOf, List.flatMap_append]
      exact List.rel_append hr (by simpa using Tab.forall₂.1 hy)
  · intro it it' rows ei hr
    simp only [check.opened_loop.body, ei, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by simpa [he] using hr⟩
  · refine spec_bind fit fun v hv => spec_bind hv fun T hT => spec_bind (hT rows.deref (by rwa [deref_val])) fun ⟨w, o⟩ ⟨h1, h2⟩ => ?_
    rw [read_values x ls f n col hf] at h1
    rw [read_fits x ls f n col hf hn] at h2
    simp only [uncurry_apply_pair, spec_ok]
    exact ⟨Tab.forall₂.2 h1, by rw [← h2]; cases o <;> simp [core.option.Option.is_none]⟩
end Refine.MoulinMajorityFull.Check
