import KeyMoves.Witness.LossPlays
import KeyMoves.Proof.Home

/-! # The premise on settings, and the test that the model leaves out

By rule (F3) of proofs/key-moves-by-rows.md a place refuses an invitation whose other committee names another setting. The steps of the model do not make this test.

* `loss_on_two_chains`: `NotLost` fails for the steps of the model without the premise on the settings of voters.
* `kept_with_test`: it holds without this premise if each place makes the test, where a key is born once over all settings.
* `test_met`, `test_refuses`: with the test a course ends with three erasures on a chain that names voters of two settings, and the move between settings
  in the course of `loss_on_two_chains` is refused. -/
namespace KeyMoves.Witness
open Finset Function Common Loss

/-- **The steps of the model need the premise on settings.** The key moves to a committee of another setting, two chains under one genesis order two
committees in both ways, and no place keeps a value. No step is changed. -/
theorem loss_on_two_chains : ¬ ClaimIn model fun _ D st => ∀ σ G, Faults D st σ G → Kept D st σ G ∨ ∃ p, Keeps st p := fun H => by
  obtain ⟨r, e, a, b, c⟩ := loses_all (f := model) (named := [4, 14, 114]) (P := fun _ => Faults) (c := twoChains) K.setting [] (by
    simp only [twoChains, twoSettings, Loss.move, reshare, toEcho, keyRun, inviteAll_count]
    exact all_tables (by decide +kernel))
  exact (H.at_end e _ _ a).elim b fun ⟨p, h⟩ => c p nofun h

/-- The steps of the model, with the test that both committees of an invitation name one setting. -/
def tested : Steps := fun _ D C k x st => match x with
  | .invite p v new => do guard ((v.side false).setting = (v.side true).setting); invite D st p v new
  | x => step D C k x st
section
variable {T : Sorts} {D : Design T} {C : Picks T}
theorem tested_can {k x st r} (c : Can (tested T D C k x st) r) : Can (step D C k x st) r ∧ ∀ p v new, x = .invite p v new → v.OneSetting := by
  cases x
  case invite p v new => obtain ⟨a, b⟩ := Can.guard c; exact ⟨b, by rintro _ _ _ ⟨⟩; exact a⟩
  all_goals exact ⟨c, nofun⟩
theorem always_tested {P : State T → Prop} (h : ∀ {k} st tr, Trace D C k (st :: tr) → RunsAtHome (st :: tr) → P st) :
    AlwaysIn (tested T D C) fun _ => P := by
  intro A
  suffices ∀ st k tr, (∀ k', Agree st.births k k' → Trace D C k' (st :: tr)) → RunsAtHome (st :: tr) →
      Leaves (fun r => P r.2.1) (A.serve (world (tested T D C)) (st, k)) from this _ _ _ (fun _ _ => .start) .start
  induction A with
  | ret a => exact fun st k tr ht one => h st tr (ht k fun _ _ => rfl) one
  | draw p f ih => exact fun st k tr ht one b => ih b st k tr ht one
  | ask x f ih =>
    intro st k tr ht one
    rw [leaves_iff]; intro r hr
    simp only [Prog.serve, tabCan_bind] at hr
    obtain ⟨a, ha, hr⟩ := hr
    obtain ⟨b, hb, rfl⟩ := (tabCan_bind ..).1 ha
    obtain ⟨_ | ⟨o, st'⟩, h1, rfl⟩ := (tabCan_bind ..).1 hb
    · exact (leaves_iff _ _).1 (ih _ st k tr ht one) r hr
    · obtain ⟨h1, same⟩ := tested_can (k := x.handed k) h1
      refine (leaves_iff _ _).1 (ih _ st' (x.handed k) (st :: tr) (fun k' e => ?_) (one.step h1.did same)) r hr
      have w := (step_enrol k).1 _ h1
      have keep {g} (hg : (st.births g).isSome) : st'.births g = st.births g ∧ x.handed k g = k g := by
        have := enrol_keeps (D := D) (st.births, k) x hg
        rwa [← w] at this
      refine .step (x := x) (o := o) (ht k' fun g hg => (keep hg).2.symm.trans (e g ((keep hg).1 ▸ hg))) ?_
      rw [← step_keys (k := x.handed k) (.inr fun g hg => e g ((keep hg).1 ▸ hg))]; exact h1
end
/-- **With the test, the premise on settings is not needed.** Blocks may name voters of any setting. The proof reads that a key of the model is born once
over all settings, so no other setting deals under the same `ρ` and `t`. -/
theorem kept_with_test : ClaimIn tested fun _ D st => ∀ σ G, Faults D st σ G → Kept D st σ G := fun _ _ _ hH => always_tested fun _ _ h one _ _ a =>
  h.notLost_of hH a.1 a.2.1 a.2.2.1 (fun _ _ t => (h.trigger_home hH one a.1 a.2.2.1 a.2.2.2 t).trans a.2.1) a.2.2.2
/-- With the test the premises of `kept_with_test` hold after three erasures, on a chain that does not meet the premise on settings. -/
theorem test_met : ∃ r ∈ strayVoters.ends (tested.beside [4, 14, 114]) table, Faults D r.2.1 K.setting r.1 ∧ ¬ OneChain r.2.1 K.setting r.1 ∧
    ∀ p ∈ [1, 2, 3], (r.2.1.place p).gone = true := by
  simp only [strayVoters, dealt, Loss.move, reshare, toEcho, keyRun, inviteAll_count]
  decide +kernel
/-- With the test each honest place of `K` and of `B` refuses the invitation to move the key from `K` to `B`. -/
theorem test_refuses : ((do
    let G ← twoSettings; let v : Invite T₀ := .rows K {1, 2, 4} G.kid B {1, 2, 3} 0
    [1, 2].forM fun p => refuse (.invite p v false)
    [111, 112, 113].forM fun p => refuse (.invite p v true)).ends (tested.beside [4, 14, 114]) table).isSome := by decide +kernel

end KeyMoves.Witness
