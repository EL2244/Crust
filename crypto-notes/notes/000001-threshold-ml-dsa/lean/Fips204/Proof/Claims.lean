import Fips204.Proof.Correct
import Fips204.Proof.RoundTrips
/-! # The claims on bounds, lengths, ranges and correctness -/
namespace Fips204
open Finset

theorem lengths_hold : Lengths := Fips204.lengths

theorem monotone : Monotone := fun _ _ k M s ctx oid =>
  ⟨keyGenInternal_keeps k, (external_keeps k M s ctx oid).1, (external_keeps k M s ctx oid).2.1,
    (external_keeps k M s ctx oid).2.2.1, (external_keeps k M s ctx oid).2.2.2, signMu_keeps k M s, verifyMu_keeps k M s⟩

theorem ranges : Ranges := by
  intro p hp X b rho
  have tau : p.tau ≤ 64 := by rcases hp with rfl | rfl | rfl <;> decide
  refine ⟨fun ch h => sampleInBall_weight tau h, fun s h => ?_, fun kappa i j => expandMask_range hp rho kappa i j⟩
  obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s2, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl := (Option.some.inj h)
  exact ⟨every_small e1, every_small e2⟩

theorem correct : Correct := by
  intro p hp X b pk sk
  refine ⟨fun xi e => ⟨?_, ?_, paired hp e⟩, fun hl h M rnd ctx oid s => ?_⟩
  · obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨s, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    refine (pk_trip _ _ (part_h _ (by omega)) fun i j => ?_).1
    simp only [Fin.getElem_fin, Vector.getElem_map]
    generalize (add _ _)[i.val][j.val] = r
    have := power2Round_spec r
    generalize power2Round r = y at this ⊢
    obtain ⟨r1, r0⟩ := y
    simp only at this ⊢
    omega
  · obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨s, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact skEncode_length _ (part_h _ (by omega)) (part_h _ (by omega)) (h_length _ _)
  have mu : ∀ M rnd s, signMu p X b sk M rnd = some s → verifyMu p X b pk M s = some true :=
    fun M rnd s => accepts hp hl h
  have tr : (skDecode p sk).tr = X.h pk 64 := by obtain ⟨A, -, -, -, -, -, e⟩ := h; exact e
  have int : ∀ M rnd s, signInternal p X b sk M rnd = some s → verifyInternal p X b pk M s = some true := by
    intro M rnd s e; unfold signInternal at e; unfold verifyInternal; rw [← tr]; exact mu _ _ _ e
  refine ⟨mu M rnd s, int M rnd s, fun e => ?_, fun e => ?_⟩
  · unfold sign at e; unfold verify
    split at e
    · cases e
    · rw [if_neg ‹_›]; obtain ⟨y, hy, hs⟩ := Option.map_eq_some_iff.1 e; cases hs; rw [int _ _ _ hy]; rfl
  · unfold hashSign at e; unfold hashVerify
    split at e
    · cases e
    · rw [if_neg ‹_›]; obtain ⟨y, hy, hs⟩ := Option.map_eq_some_iff.1 e; cases hs; rw [int _ _ _ hy]; rfl
end Fips204
