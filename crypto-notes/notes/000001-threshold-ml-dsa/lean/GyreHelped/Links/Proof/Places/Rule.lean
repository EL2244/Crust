import GyreHelped.Links.Proof.Places.Holds
/-! # The rule at the end does not change when the parties' streams are cut -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common GyreHelped.Engine

theorem ruleCut : RuleCut := by
  intro p L sl H E count n y s hp hs
  have proc (r) (P : Fin p.M → List (Input 1) → Prop) : (∃ a x, (cutParties s).keyProc (.inl a) r = some x ∧ P a x.core.view) ↔
      ∃ a x, s.keyProc (.inl a) r = some x ∧ P a x.core.view := by
    refine exists_congr fun a => ?_
    rw [keyProc_cut]
    cases s.keyProc (.inl a) r with
    | none => simp
    | some x => simp only [Option.map_some, Option.some.injEq, exists_eq_left']; rfl
  have holds (r pk) : (cutParties s).Holds E sl r pk ↔ s.Holds E sl r pk := by
    unfold State.Holds
    refine or_congr ?_ (or_congr (exists_congr fun a => ?_) (by simp only [holderKey_cut E sl hp hs]))
    · have := proc r fun _ W => ∃ V f pr pt, V ++ [.listed f, .sealed pr, .sealed pt] <+: W ∧
        pk = (Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt)
      simpa only [exists_and_left] using this
    · have := helperKey_read E sl hp hs s a r (fun k => (k.2.rho, k.2.t)) fun _ => rfl
      have e (u : Option (Digest × KeyOut p L sl)) : (∃ k ∈ u, pk = (k.2.rho, k.2.t)) ↔ u.map (fun k => (k.2.rho, k.2.t)) = some pk := by
        cases u <;> simp [eq_comm]
      rw [e, e, this]
  have opened (r rho) : (cutParties s).Opened r rho ↔ s.Opened r rho := by
    unfold State.Opened
    have := proc r fun _ W => ∃ V f pr, V ++ [.listed f, .sealed pr] <+: W ∧ rho = Key.rhoOf (Key.atZero 32 pr)
    simpa only [exists_and_left] using this
  unfold HeldWins State.Strays State.Counts
  simp only [holds, opened, keyOf_cut]
  rfl
end GyreHelped.Links.Places
