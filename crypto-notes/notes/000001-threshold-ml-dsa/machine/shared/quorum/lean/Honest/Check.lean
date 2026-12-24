import Honest.BSigns
import Honest.LHold
import Honest.LStay
import Honest.LServe
import Honest.CMain
import Honest.LHear
import Honest.BlankControl
/-! The end theorems, with their statements and axioms as they are printed. -/
set_option pp.deepTerms true
set_option pp.maxSteps 100000

/-- info: Threshold.Moulin.Hon.followsC : Threshold.Moulin.Hon.FollowsC -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.followsC
/-- info: 'Threshold.Moulin.Hon.followsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.followsC

/-- info: Threshold.Moulin.Hon.honest_keygen : Threshold.Moulin.Hon.KeygenC -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.honest_keygen
/-- info: 'Threshold.Moulin.Hon.honest_keygen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.honest_keygen

/-- info: Threshold.Moulin.Hon.honest_reshare : Threshold.Moulin.Hon.ReshareC -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.honest_reshare
/-- info: 'Threshold.Moulin.Hon.honest_reshare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.honest_reshare

/-- info: Threshold.Moulin.Hon.honest_batch : Threshold.Moulin.Hon.BatchC -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.honest_batch
/-- info: 'Threshold.Moulin.Hon.honest_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.honest_batch

/-- info: Threshold.Moulin.Hon.honest_phase : Threshold.Moulin.Hon.PhaseC -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.honest_phase
/-- info: 'Threshold.Moulin.Hon.honest_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.honest_phase

/-- info: Threshold.Moulin.Hon.honest_signs : Threshold.Moulin.Hon.SignsC -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.honest_signs
/-- info: 'Threshold.Moulin.Hon.honest_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.honest_signs

/-- info: Threshold.Moulin.Hon.keygen_spec : Threshold.Moulin.Hon.Keygen -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.keygen_spec
/-- info: 'Threshold.Moulin.Hon.keygen_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.keygen_spec

/-- info: Threshold.Moulin.Hon.reshare_spec : Threshold.Moulin.Hon.Reshare -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.reshare_spec
/-- info: 'Threshold.Moulin.Hon.reshare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.reshare_spec

/-- info: Threshold.Moulin.Hon.batch_spec : Threshold.Moulin.Hon.Batch -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.batch_spec
/-- info: 'Threshold.Moulin.Hon.batch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.batch_spec

/-- info: Threshold.Moulin.Hon.phase_ok : Threshold.Moulin.Hon.Phase -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.phase_ok
/-- info: 'Threshold.Moulin.Hon.phase_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.phase_ok

/-- info: Threshold.Moulin.Hon.key_holds : Threshold.Moulin.Hon.KeyHolds -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.key_holds
/-- info: 'Threshold.Moulin.Hon.key_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.key_holds

/-- info: Threshold.Moulin.Hon.res_holds : Threshold.Moulin.Hon.ResHolds -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.res_holds
/-- info: 'Threshold.Moulin.Hon.res_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.res_holds

/-- info: Threshold.Moulin.Hon.batch_job : Threshold.Moulin.Hon.BatchJob -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.batch_job
/-- info: 'Threshold.Moulin.Hon.batch_job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.batch_job

/-- info: Threshold.Moulin.Hon.reshare_job : Threshold.Moulin.Hon.ReshareJob -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.reshare_job
/-- info: 'Threshold.Moulin.Hon.reshare_job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.reshare_job

/-- info: Threshold.Moulin.Hon.stays : Threshold.Moulin.Hon.Stays -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.stays
/-- info: 'Threshold.Moulin.Hon.stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.stays

/-- info: Threshold.Moulin.Hon.serve : Threshold.Moulin.Hon.Serve -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.serve
/-- info: 'Threshold.Moulin.Hon.serve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.serve

/-- info: Threshold.Moulin.Hon.chances : Threshold.Moulin.Hon.Chances -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.chances
/-- info: 'Threshold.Moulin.Hon.chances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.chances

/-- info: E2E.Hon.trueK : E2E.Hon.TrueK -/
#guard_msgs (whitespace := lax) in #check E2E.Hon.trueK
/-- info: 'E2E.Hon.trueK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2E.Hon.trueK

/-- info: E2E.Hon.trueP : E2E.Hon.TrueP -/
#guard_msgs (whitespace := lax) in #check E2E.Hon.trueP
/-- info: 'E2E.Hon.trueP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2E.Hon.trueP

/-- info: E2E.Hon.engR : E2E.Hon.EngR -/
#guard_msgs (whitespace := lax) in #check E2E.Hon.engR
/-- info: 'E2E.Hon.engR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E2E.Hon.engR

/-- info: Threshold.Moulin.Hon.pair_heard : Threshold.Moulin.Hon.Heard -/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.pair_heard
/-- info: 'Threshold.Moulin.Hon.pair_heard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.pair_heard

/--
info: Threshold.Moulin.Hon.keygen_serves (o : Threshold.Moulin.Spec.Ops) (U : E2E.Setup) (C : Threshold.Moulin.Hon.Crew)
  (hS : Threshold.Moulin.Hon.Crew.Sound U C) (hk : C.hd.kind = E2E.Kind.keygen) (h1 : C.hd.kh = none) (h2 : C.name = none) :
  have R := U.par C.hd;
  have s := Threshold.Moulin.Hon.session o U C 28;
  have x := E2E.Hon.keyK R (Threshold.Moulin.Hon.Crew.lanes o U C);
  ¬Threshold.Moulin.Hon.KemErr o U C →
    ¬E2E.Hon.FewK R (Threshold.Moulin.Hon.Crew.lanes o U C) →
      E2E.rowL.KeyTest x →
        ¬Threshold.Moulin.Hon.Wraps o R.S x (Threshold.Moulin.Hon.session o U C 23).P s.P →
          ∃ y k, Threshold.Moulin.Hon.Kept o R.S R.f s.file y k x ∧ Threshold.Moulin.Hon.Serves o U R.S R.f s.file y k x
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.keygen_serves
/-- info: 'Threshold.Moulin.Hon.keygen_serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.keygen_serves

/--
info: Threshold.Moulin.Hon.reshare_serves (o : Threshold.Moulin.Spec.Ops) (U : E2E.Setup) (C : Threshold.Moulin.Hon.Crew) (y : E2E.Y)
  (k : E2E.Key) (x : Nat → Int) (hS : Threshold.Moulin.Hon.Crew.Sound U C) (hk : C.hd.kind = E2E.Kind.reshare)
  (hd : C.hd.desc ≠ C.hd.newDesc) (h1 : C.hd.kh = some k) (h2 : C.name = some y) :
  have R := U.par C.hd;
  have s := Threshold.Moulin.Hon.session o U C 7;
  Threshold.Moulin.Hon.Kept o R.S R.f C.file y k x →
    (∀ (j : E2E.Id), j ∈ R.N → C.file j = none) →
      ¬Threshold.Moulin.Hon.KemErr o U C →
        ∃ y', Threshold.Moulin.Hon.Serves o U (List.map (fun x => x - 128) R.N) R.f' (fun i => s.file (i + 128)) y' k x
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.reshare_serves
/-- info: 'Threshold.Moulin.Hon.reshare_serves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.reshare_serves

/--
info: Threshold.Moulin.Hon.set_exists (O : Threshold.Lang.Oracle) (o : Threshold.Moulin.Spec.Ops) (t : Threshold.Moulin.Spec.Tied O o) :
  ∃ W h J, Threshold.Moulin.Hon.Set O W h o J ∧ J.C.hd.kind = E2E.Kind.keygen
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.set_exists
/-- info: 'Threshold.Moulin.Hon.set_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.set_exists

/--
info: Threshold.Moulin.Hon.sound_batch (o : Threshold.Moulin.Spec.Ops) :
  ∃ C y k x,
    Threshold.Moulin.Hon.Crew.Sound (Threshold.Moulin.setup Threshold.Moulin.Hon.W5 Threshold.Moulin.Hon.fit5) C ∧
      C.hd.kind = E2E.Kind.batch ∧
        C.hd.kh = some k ∧
          C.name = some y ∧
            Threshold.Moulin.Hon.Kept o ((Threshold.Moulin.setup Threshold.Moulin.Hon.W5 Threshold.Moulin.Hon.fit5).par C.hd).places
              ((Threshold.Moulin.setup Threshold.Moulin.Hon.W5 Threshold.Moulin.Hon.fit5).par C.hd).f C.file y k x
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.sound_batch
/-- info: 'Threshold.Moulin.Hon.sound_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.sound_batch

/--
info: Threshold.Moulin.Hon.kept_exists (o : Threshold.Moulin.Spec.Ops) (G : List Threshold.Moulin.Place) (f : Nat) :
  ∃ fl y k x, Threshold.Moulin.Hon.Kept o G f fl y k x
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.kept_exists
/-- info: 'Threshold.Moulin.Hon.kept_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.kept_exists

/--
info: Threshold.Moulin.Hon.set_batch (O : Threshold.Lang.Oracle) (o : Threshold.Moulin.Spec.Ops) (t : Threshold.Moulin.Spec.Tied O o) (big : Bool) :
  ∃ W h J y k x,
    Threshold.Moulin.Hon.Set O W h o J ∧
      (W J.old =
          if big = true then { T := 3, f := 1, N := 5, b := 3, bad := [] }
          else { T := 3, f := 1, N := 4, b := 2, bad := [] }) ∧
        (List.getD J.inp 65 0 = if big = true then 2 else 1) ∧
          List.map (fun x => ↑x) ((Threshold.Moulin.setup W h).par J.C.hd).S = List.range (W J.old).N ∧
            ((Threshold.Moulin.setup W h).com J.C.hd.desc).need ((Threshold.Moulin.setup W h).par J.C.hd).S.length + 1 =
                ((Threshold.Moulin.setup W h).par J.C.hd).S.length ∧
              J.C.hd.kind = E2E.Kind.batch ∧
                J.C.hd.kh = some k ∧
                  J.C.name = some y ∧
                    Threshold.Moulin.Hon.Kept o ((Threshold.Moulin.setup W h).par J.C.hd).places
                      ((Threshold.Moulin.setup W h).par J.C.hd).f J.C.file y k x
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.set_batch
/-- info: 'Threshold.Moulin.Hon.set_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.set_batch

/--
info: Threshold.Moulin.Hon.set_reshare (O : Threshold.Lang.Oracle) (o : Threshold.Moulin.Spec.Ops) (t : Threshold.Moulin.Spec.Tied O o) :
  ∃ W h J y k x,
    Threshold.Moulin.Hon.Set O W h o J ∧
      J.C.hd.kind = E2E.Kind.reshare ∧
        J.C.hd.kh = some k ∧
          J.C.name = some y ∧
            Threshold.Moulin.Hon.Kept o ((Threshold.Moulin.setup W h).par J.C.hd).S ((Threshold.Moulin.setup W h).par J.C.hd).f J.C.file y
                k x ∧
              ∀ (j : E2E.Id), j ∈ ((Threshold.Moulin.setup W h).par J.C.hd).N → J.C.file j = none
-/
#guard_msgs (whitespace := lax) in #check Threshold.Moulin.Hon.set_reshare
/-- info: 'Threshold.Moulin.Hon.set_reshare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.set_reshare

/-- info: 'Threshold.Moulin.Hon.blank_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.blank_alone
