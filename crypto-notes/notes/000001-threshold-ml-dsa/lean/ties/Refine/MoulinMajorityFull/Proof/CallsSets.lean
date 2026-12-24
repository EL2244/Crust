import Refine.MoulinMajorityFull.Proof.CallsSpec
import Refine.MoulinMajorityFull.Proof.IdentifyBase
open Rust
open MoulinMajority moulin_majority_full.signer.session
/-! # The coordinator's calls refuse sets that are short, out of order or not of the committee -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_majority_full

theorem rises_iff (l : List ℕ) : l.Pairwise (· < ·) ↔ ∀ k, (h : k + 1 < l.length) → l[k] < l[k + 1] := by
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]

theorem enough_iff (r : signer.values.Committee) (s : Slice U8) (fits : CommitteeFits (bytes r.val)) :
    enough r s ⦃ b => b = true ↔ Enough (bytes r.val) s.val ⦄ := by
  have := fits.three
  unfold enough quorum.least_set
  refine spec_bind (committee_t_spec fits) fun x ex => ?_
  by_cases many : committeeThreshold (bytes r.val) ≤ s.val.length
  swap
  · rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 (iff_of_false (by simp) fun c => many c.1)
  rw [if_neg (by scalar_tac)]
  refine spec_bind (committee_holds_spec fits s) fun b eb => ?_
  by_cases on : ∀ x ∈ s.val, 1 ≤ x.val ∧ x.val ≤ committeeSize (bytes r.val)
  swap
  · rw [if_neg (mt eb.1 on)]
    exact (spec_ok _).2 (iff_of_false (by simp) fun c => on c.2.1)
  rw [if_pos (eb.2 on)]
  unfold enough_loop
  refine Plan.scan_loop _ (fun n => ∀ k, k + 1 < n → (h : k + 1 < s.val.length) → s.val[k].val < s.val[k + 1].val) _ _ _
    (by scalar_tac) (fun k c => by simp at c) ?_ ?_
  · intro k it it' k1 hk nx inv
    have hk : k.val < s.val.length := by simpa using hk
    have k1 : 1 ≤ k.val := k1
    simp only [enough_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have ek : k.val = a.val + 1 := by omega
    have ez : z = s.val[a.val + 1]'(by omega) := by rw [hz]; simp only [ek]
    have ey : y = s.val[a.val]'(by omega) := hy
    split
    · next ge =>
      refine (spec_ok _).2 (iff_of_false (by simp) fun c => ?_)
      have := (rises_iff _).1 c.2.2 a.val (by simp; omega)
      rw [List.getElem_map, List.getElem_map, ← ez, ← ey] at this
      exact absurd this (Nat.not_lt.2 ge)
    · next lt =>
      refine (spec_ok _).2 ⟨rfl, fun j hj h => ?_⟩
      by_cases e : j = a.val
      · subst e
        rw [← ez, ← ey]
        exact Nat.lt_of_not_le lt
      · exact inv j (by omega) h
  · intro it nx inv
    simp only [enough_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine iff_of_true trivial ⟨many, on, (rises_iff _).2 fun k h => ?_⟩
    have h' : k + 1 < s.val.length := by simpa using h
    simpa using inv k (by simpa using h') h'

theorem enough_false {r : signer.values.Committee} {s : Slice U8} (fits : CommitteeFits (bytes r.val))
    (no : ¬ Enough (bytes r.val) s.val) : enough r s = ok false := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (enough_iff r s fits)
  cases b
  · exact e
  · exact (no (hb.1 rfl)).elim

theorem sets {X : Rust.Ext} : Sets X where
  enough := enough_iff
  batch k s a f fits no := by rw [SessionReadyBatch.batch_on, enough_false fits no, bind_tc_ok]; rfl
  packed k s a p f fits no := by rw [SessionReadyBatch.packed_on, enough_false fits no, bind_tc_ok]; rfl
  resharing k s new fits fits' no := by
    obtain ⟨b, e, hb⟩ := spec_imp_exists (enough_iff k.committee s fits)
    obtain ⟨r, er, rfl⟩ := spec_imp_exists (may_reshare_to_spec fits fits')
    rw [SessionArrayU864.resharing, e, bind_tc_ok]
    cases b
    · rfl
    · rw [if_pos rfl, er, bind_tc_ok, passes, if_neg fun c => no ⟨hb.1 rfl, c⟩]
      simp [core.result.Result.is_ok]
end Refine.MoulinMajorityFull.Calls
