import Rep3.Spec.Counters
import Rep3.EndToEnd.OracleChecks
import Potluck.Counters
/-! The theorems of `Rep3/Spec/Counters.lean`. -/
namespace Faest
open Prog hiding pure bind

theorem Prog.AllH.withHash {m α} {H : Fn m} {P : α → Prop} {p : Prog (RO m) α} (h : AllH H P p) : P (Rep3.withHash H p) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact ih 0 (h 0)
  | query q k ih => exact ih _ h

theorem challenge_none {C : Ctx} {H : Fn C.P.M} {ch2 : C.Ch2} {a : Vector C.K 7} {mu : C.Mu}
    (h : ¬ ∃ ctr, C.Admits H (C.z3' ch2 a.toList mu ctr)) : Rep3.withHash H (C.challenge ch2 a mu) = none := by
  have e {α} (p : Prog C.O α) : Rep3.withHash H p = val H p := by induction p <;> simp [Rep3.withHash, val, *]
  rw [e, Ctx.challenge, grind'_eq, Ctx.full_eq]
  exact (val_full H _).2 h

namespace Rep3.E2E
open BlackBox Scenario Oracle

theorem call_found {D : Scenario} (h : D.C.HasCounters' D.H) (owner q s) :
    All (fun r => failed owner.isSome q r.1 = false) (D.parties owner q s) := by
  cases q with
  | sign msg rho =>
    cases owner with
    | none => rfl
    | some o => exact (sign'_found h ..).withHash
  | round2 ses i msg a mac =>
    simp only [parties]
    split
    · rfl
    · refine all_bind.2 (all_of_forall (fun coins => ?_) _)
      split
      · rfl
      · next pk ch2 _ _ =>
        have := (challenge_found h ch2 a (withHash D.H (D.C.digest pk msg))).withHash
        revert this
        show _ → Group.Reply.isNoCounter _ = false
        cases withHash D.H (D.C.challenge ..) <;> first | exact fun _ => rfl | nofun
  | _ => exact all_of_forall (fun _ => rfl) _

theorem noCallFails : NoCallFails := fun _ h owner q s => (call_found h owner q s).always

theorem callsFailWithoutCounter : CallsFailWithoutCounter := fun D s msg =>
  ⟨fun owner ses i pk ch2 a m e h => All.always <| by
    simp only [Scenario.parties, e]
    refine all_bind.2 (all_of_forall (fun coins => ?_) _)
    split
    · exact .inl rfl
    · rw [challenge_none h]; exact .inr rfl, fun _ _ => rfl⟩

variable {S S' : Sig} {α σ : Type}

theorem noticing_never {failed : (q : S.Q) → S.R q → Bool} {h : Handler S S' σ}
    (hh : ∀ q s, All (fun r => failed q r.1 = false) (h q s)) (p : Prog S α) (s) :
    All (·.1 = false) ((p.noticing failed).simulate h s) := by
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih => exact fun i => ih i s
  | query q k ih =>
    refine all_bind.2 ((hh q s).mono fun r e => ?_)
    rw [simulate_bind, all_bind]
    exact (ih r.1 r.2).mono fun x hx => by simp only [simulate_pure, all_pure, e, hx, Bool.or_false]

theorem fixing_noticing {C : Ctx} (H : Hash C.P.M) (b) (p : Prog (AndHash (Api C) C.P.M) α) :
    fixing H (p.noticing (oracleFailed b)) = (fixing H p).noticing (failed b) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih =>
    cases q with
    | inl q => exact congrArg (Prog.query (S := Api C) q) (funext fun r => (fixing_bind ..).trans (congrArg (Prog.bind · _) (ih r)))
    | inr q => exact (fixing_bind ..).trans ((bind_pure' _).trans (ih _))

/-- The event under a fixed hash. -/
def failsProg (D : Scenario) (A : Adversary D.C) : Prog Sig.empty Bool :=
  ((((D.drawOwner.bind fun owner => (((A (D.told owner)).noticing (failed D.dealt)).simulate (D.parties owner) {}).bind
    (.pure ·.1)).simulate (keys D.C) []).bind (.pure ·.1)).simulate (realBoxes D) fun _ => {}).bind (.pure ·.1)

theorem averages_fails (D : Scenario) (A : OracleAdversary D.C) :
    Averages D.H (fun H => (failsProg (under D H) fun start => fixing H (A start)).prob) (D.oracleFails A) := by
  have e (H) : realBoxes (under D H) = realBoxes D := by
    funext ⟨_, a, _⟩ _; cases a <;> rfl
  have o (H) : fixing (S := Needs D.C) H D.drawOwner = (under D H).drawOwner := by unfold drawOwner; split <;> rfl
  have := ((Samples.run (H₀ := D.H) ⟨D.drawOwner.bind fun owner => (((A (D.told owner)).noticing
    (oracleFailed D.dealt)).simulate (D.oracleParties owner) {}).bind (.pure ·.1),
    fun _ => rfl, rfl⟩ (keys D.C) []).run (realBoxes D) fun _ => {}).averages
      (G := fun H => failsProg (under D H) fun start => fixing H (A start)) fun H => by
        simp only [failsProg, e, fixing_bind, o, run_eq (agree_merge D.H H), fixing_noticing]; rfl
  simpa only [oracleFails, bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind'] using this

theorem oracleFailsAverages : OracleFailsAverages := fun D A => by
  simpa only [failsProg, fails, bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind'] using averages_fails D A

theorem fails_never {D : Scenario} (h : D.C.HasCounters' D.H) (A) : (failsProg D A).prob = 0 := by
  have own : All (fun o => o.isSome = D.dealt) (D.drawOwner (S := Needs D.C)) := by
    unfold drawOwner
    split
    · next e => exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => e.symm) _)) _)
    · next e => exact (Bool.eq_false_iff.2 e).symm
  have : All (· = false) (failsProg D A) :=
    all_bind.2 (All.simulate (P := (· = false)) (all_bind.2 (All.simulate (P := (· = false)) (all_bind.2 (own.mono fun o e =>
      all_bind.2 (noticing_never (S := Api D.C) (failed := failed D.dealt) (e ▸ call_found h o) _ _))) _ _)) _ _)
  rw [prob_eq, expect_congr_on this (g := fun _ => 0) fun _ e => by simp [e, ind_false], expect_const]

theorem oracleCallFails : OracleCallFails := fun D s T sk e A => by
  obtain ⟨⟨p, hp⟩, mean⟩ := averages_fails D A
  rw [← mean p hp]
  exact Rat.le_trans (mixed_rare rfl D.H _ fun H a h => (hp H a).trans (fails_never (D := under D H) (hasCounters'_of_live h) _))
    (e ▸ (preSomeSignFails s T sk).1)

theorem oneOracleCallFails : OneOracleCallFails := fun D msg rho out e => by
  obtain ⟨-, mean⟩ := averages_fails D fun _ => .query (.inl (.sign msg rho)) fun _ => pure out
  rw [← mean (D.C.keyGen.bind fun key => (D.C.sign' key.1 key.2 msg rho).bind fun σ => .pure σ.isNone) fun H _ => ?_, probMixed_keyGen,
    Ctx.epsNone_eq, ← expect_const (D.C.keyGen (S := Sig.empty)) (_ ^ _)]
  · congr 1; funext key
    rw [← mixed_fails D.H key.1 key.2 msg rho]
    simp only [ex, mixed, lift_bind, lift_pure, wp_bind, wp_pure, Option.isNone_iff_eq_none]
  · have own {S} : (under D H).drawOwner (S := S) = D.C.keyGen.bind fun key => ((trio D.C).deal ⟨key.1⟩).bind fun sh =>
        .pure (some ⟨key.1, key.2, sh⟩) := ite_eq_left e
    simp only [failsProg, simulate_bind, Sanity.simulate_owner, bind_assoc', pure_bind', simulate_pure]
    simp only [own, bind_assoc', pure_bind', probWith, lift_bind, prob_eq, expect_bind]
    simp only [fixing, lift_query, ask, query_bind, pure_bind', Prog.noticing, simulate_query, parties, lift_pure, pure_eq,
      simulate_pure, expect_pure, failed, expect_const, e, Bool.true_and, Bool.or_false, withHash_eq]
    exact congrArg (D.C.keyGen (S := Sig.empty)).expect (funext fun key => Thr.ex_val H (Fixed.noCoin_sign _ _ _ msg rho) _)

end Rep3.E2E
end Faest
