import Refine.MoulinMajority.Proof.Select.WitMore
import Refine.MoulinMajority.Proof.Select.WitPacked
/-! # The claims on the decoder and the selector, and inputs that meet their premises -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Polynomial

theorem decodes_of {F K : Type} {I : field.Scalar F} [_root_.Field K] (A : Arith I K) : Decodes I A.good A.val := by
  intro xs ys degree errors hx hy hd hn
  obtain ⟨r, e, h⟩ := spec_imp_exists (decode_spec A xs ys degree errors hx hy hd hn)
  have h' := of_ok (decode_one A xs ys degree errors hx hy hd hn) e
  dsimp only
  rw [e, spec_ok]
  rcases r with _ | a
  exacts [h, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h' a rfl⟩]
theorem with_eq (n t f attempts : Usize) (h : f.val = (t.val - 1) / 2) : select.Selector.with n t f attempts = select.Selector.new n t attempts := by
  unfold select.Selector.new
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (saturating_spec t 1#usize)
  obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.div_spec i (y := 2#usize) (by simp))
  rw [ei, bind_tc_ok, ej, bind_tc_ok, show f = j from UScalar.eq_of_val_eq (by rw [h, hj, hi]; rfl)]
/-- cover gives a least cover with disjoint pairs that hold it. -/
theorem covering : Covering := by
  intro l budget h hb
  unfold select.cover
  step with cover_work_spec as ⟨w, hw⟩
  refine spec_bind (least_cover_spec l budget w h hb (by omega)) ?_
  rintro ⟨c, w'⟩ ⟨hc, -⟩
  rw [uncurry_apply_pair]
  cases c with
  | Found U =>
    obtain ⟨-, h2, -, h4⟩ := hc
    dsimp only
    step as ⟨v, hv⟩
    refine spec_bind (matching_spec U l h (h4 rfl)) fun m ⟨m1, m2, m3⟩ => (spec_ok _).2 ?_
    have e : (nums v.val).toFinset = bits U := by rw [hv, sort_toFinset]
    have len : v.val.length = #(bits U) := by have := congrArg List.length hv; rwa [List.length_map, length_sort] at this
    exact ⟨e ▸ h4 rfl, len ▸ h2, hv ▸ (sortedLT_sort _).pairwise, m1, m2, fun s hs =>
      let ⟨p, hp, x⟩ := mem_endsOf.1 (m3 (e ▸ List.mem_toFinset.2 hs)); ⟨_, List.mem_map_of_mem hp, x⟩⟩
  | Over => exact (spec_ok _).2 (.inl hc)
  | Unknown =>
    refine (spec_ok _).2 (.inr ?_)
    have : 2 ^ 22 < 2 ^ (depth l.val budget.val + 1) := hw ▸ hc
    have := (Nat.pow_lt_pow_iff_right (by decide)).1 this
    unfold depth at this
    omega
/-- The decoder and the selector take the game's steps. -/
theorem selector_claim : SelectorClaim :=
  have ⟨h1, h2, h3, h4⟩ := judge_plan_all
  ⟨⟨h1, h2⟩, ⟨decodes_of fields.P, decodes_of fields.Q⟩, ⟨h3, widens, ⟨fun _ _ _ _ => new_ok, with_eq⟩, plan_reads, covering⟩, h4,
    fun _ _ _ => exists_committee⟩
/-- Runs of the code that meet the premises of these claims. -/
theorem selector_met : JudgeMet ∧ PlanMet ∧ SilentMet ∧ UnlinkedMet ∧ WideMet ∧ PackedMet :=
  ⟨judge_met, plan_met, silent_met, unlinked_met, wide_met, packed_met⟩
end Refine.Moulin.Plan
