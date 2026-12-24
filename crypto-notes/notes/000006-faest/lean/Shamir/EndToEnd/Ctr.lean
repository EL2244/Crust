import Shamir.EndToEnd.CtrInstance
import Potluck.Threshold.Count
/-! The real game is the distinguisher's experiment with real streams. -/
namespace Faest.Shamir.E2E.Ctr
open Prog hiding pure bind
open Thr.Count (sim1 bind0 lazily0 deal0 keyGen0)
open Rep3.E2E (ctrStreams)
variable (D : Scenario) {α : Type} {G : Group}

/-- The payoff of the distinguisher's experiment, if the strings pre were drawn early. -/
noncomputable def value (F : α → Rat) : Prog (Boxes D.G) α → (Job D.G → Instance D.G) → (Job D.G → Early D) → Rat
  | .pure a, _, _ => F a
  | .unif _ k, s, pre => avg fun i => value F (k i) s pre
  | .query m k, s, pre => step D m (s m.job) (pre m.job) fun I p =>
    value F (k (viewOf D m.job I)) (update s m.job I) (update pre m.job p)

theorem update_twice (f : Job G → α) (j a b) : update (update f j a) j b = update f j b := by
  funext i; unfold update; split <;> rfl
theorem update_comm (f : Job G → α) {i j} (h : j ≠ i) (a b) : update (update f i a) j b = update (update f j b) i a := by
  funext k; unfold update; grind

theorem value_defer (F : α → Rat) (X s pre job S p) :
    value D F X s (update pre job p) = avg fun y => value D F X s (update pre job (fillOn D S p y)) := by
  induction X generalizing s pre with
  | pure a => simp only [value, avg_const]
  | unif n k ih => simp only [value, ih]; exact avg_comm _
  | query m k ih =>
    by_cases e : m.job = job
    · subst e; simp only [value, update_same, update_twice]
      exact step_defer D _ _ _ _ fun _ => ih _ _ _
    · simp only [value, update_other _ _ e, update_comm _ e]
      exact (congrArg _ (funext fun I => funext fun q => ih _ _ _)).trans (step_avg D ..)

/-- A member joins a malformed batch. -/
def improper (m : Move G) : Bool :=
  match m.action, m.job with | .join .., .presign b _ => !b.proper | _, _ => false

theorem real_expect (nd : D.ids.Nodup) (m nets f) :
    (realBoxes D m nets).expect f = realStep D m (nets m.job) fun N => f (N.view D.corrupted, update nets m.job N) := by
  unfold realBoxes realStep
  cases m.action <;> simp only [bind_eq, pure_eq, expect_bind, expect_pure, drawStrings_law nd, Net.act, avg_const]

theorem real_value (nd : D.ids.Nodup) (reads : ∀ job pk, job.Proper → (D.protocol job pk).Reads D.ids (D.length job)) (F : α → Rat)
    {X : Prog (Boxes D.G) α} (hX : X.AtMost improper 0) {nets s pre} (r : ∀ job, Rel D job (nets job) (s job) (pre job)) :
    (X.simulate (realBoxes D) nets).expect (fun r => F r.1) = value D F X s pre := by
  induction X generalizing nets s pre with
  | pure a => rfl
  | unif n k ih => rw [simulate_unif, expect_unif, value]; exact avg_congr fun i => ih i (hX i) r
  | query m k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 hX
    have ok : ¬ improper m = true := fun h => nomatch h1 h
    rw [ite_eq_right ok] at h2
    rw [simulate_query, expect_bind, real_expect D nd, value]
    refine step_real (r m.job) (fun i a b e => ?_) (fun _ _ => value_defer ..) fun N I p x => ?_
    · cases hj : m.job with
      | keyGen => trivial
      | presign b n => simpa [improper, e, hj, Job.Proper] using ok
    · dsimp only; rw [x.view (reads _)]
      refine ih _ (h2 _) fun job => ?_
      unfold update; split
      next e => exact e ▸ x
      next => exact r job

theorem ask_expect (nd : D.ids.Nodup) (job) (f : D.G.Party → St D) (F : Streams D.G.n → Rat) :
    ((D.askStreams job).lift (S := Rep3.E2E.Streams) (ctrStreams D.counter)).expect F = avg fun x : St D => F (streamOf D job f x) := by
  simp only [Scenario.askStreams, bind_eq, pure_eq, lift_bind, lift_pure, lift_mapList, expect_bind, expect_pure,
    lift_ask (S := Rep3.E2E.Streams)]
  have law := mapList_law (ctr_law D.counter (D.length job)) 0 (l := secret D) (nd.filter _) fun φ => F fun s => (φ s).getLsbD
  refine law.trans (avg_inj (shift D f) (fun x y h => funext fun s => ?_) _).symm
  have := Prod.mk.inj (congrFun h s)
  exact Prod.ext (by grind) (by grind)

theorem record_expect (nd : D.ids.Nodup) (m I) (K : Instance D.G → Early D → Rat) :
    ((D.record D.askStreams m I).lift (S := Rep3.E2E.Streams) (ctrStreams D.counter)).expect (K · fun _ => none) =
      step D m I (fun _ => none) K := by
  obtain ⟨job, a, pk⟩ := m
  cases a with
  | join i ident input =>
    simp only [Scenario.record, step, newcomer]
    split
    · rfl
    simp only [bind_eq, pure_eq, lift_bind, lift_drawStrings, expect_bind, drawStrings_law nd, Option.elim_some]
    refine avg_congr fun a => ?_
    split
    · simp only [lift_bind, lift_pure, expect_bind, expect_pure]
      exact (ask_expect D nd _ (enter D i (clip D.ids a) ⟨job, .join i ident input, pk⟩ I).fresh _).trans (avg_congr fun _ => rfl)
    · rfl
  | _ => rfl

theorem given_value (nd : D.ids.Nodup) (F : α → Rat) (X : Prog (Boxes D.G) α) (s) :
    ((X.simulate D.givenStreams s).lift (S := Rep3.E2E.Streams) (ctrStreams D.counter)).expect (fun r => F r.1) =
      value D F X s fun _ _ => none := by
  induction X generalizing s with
  | pure a => rfl
  | unif n k ih => simp only [simulate_unif, lift_unif, expect_unif, value, ih]
  | query m k ih =>
    have : update (fun _ => (fun _ => none : Early D)) m.job (fun _ => none) = fun _ _ => none := funext fun _ => ite_self _
    rw [simulate_query, value, ← record_expect D nd, Scenario.givenStreams]
    simp only [bind_eq, pure_eq, lift_bind, lift_pure, expect_bind, expect_pure, ih, this, viewOf]

/-! ## No honest member joins a malformed batch -/

def needsImproper : Need G → Bool | .box m => improper m | _ => false

theorem parties_proper (owner q s) : AtMost (S := Needs D.G) needsImproper (D.parties owner q s) 0 := by
  have move (m s) (h : improper m = false) : AtMost (S := Needs D.G) needsImproper (D.move m s) 0 := by
    simp [Scenario.move, AtMost, needsImproper, h]
  have expand (pk ses i) : AtMost (S := Needs D.G) needsImproper (D.expand pk ses i) 0 := fun _ => trivial
  have mask (pk r key i j) : AtMost (S := Needs D.G) needsImproper (D.mask pk r key i j) 0 := by
    unfold Scenario.mask; dsimp only; split
    · trivial
    · exact fun _ => trivial
  cases q with
  | join job i ident =>
    cases job with
    | keyGen =>
      simp only [Scenario.parties]; split
      · trivial
      · exact (move _ _ rfl).map _
    | presign b nonce =>
      simp only [Scenario.parties]; split
      next h =>
        refine bind0 (atMost_mapList (n := 0) fun _ _ => expand _ _ _) fun _ => (move _ _ ?_).map _
        simp only [improper, (Option.ite_none_right_eq_some.1 h).1.1, Bool.not_true]
      next => trivial
  | send | deliver => exact move _ _ rfl
  | round1 =>
    simp only [Scenario.parties]; split
    · trivial
    split
    · trivial
    exact bind0 (expand _ _ _) fun _ => (atMost_mapList (n := 0) fun _ _ => mask _ _ _ _ _).map _
  | round2 =>
    simp only [Scenario.parties]; split
    · trivial
    exact bind0 (expand _ _ _) fun _ => by split <;> trivial
  | sign => cases owner <;> trivial

theorem experiment_proper (strong A) : (D.experiment strong A).AtMost improper 0 := by
  refine bind0 ?_ fun owner => AtMost.map (sim1 (S := Needs D.G) (p := needsImproper) (fun q s => ?_)
    (sim1 (p := fun _ => false) (parties_proper D owner) (atMost_false _ 0) _) _) _
  · unfold Scenario.drawOwner; split
    · exact bind0 (keyGen0 D.G) fun _ => (deal0 D.G _).map _
    · trivial
  · cases q with
    | box m => exact (atMost_ask (S := Boxes D.G) m).map _
    | key name => exact lazily0 (atMost_bits _ _) _ _

end Ctr

open Prog in
theorem ctrStep (D : Scenario) : D.CtrStep := fun hD reads strong A => by
  have nd := hD.2.2.2.2.2.2
  simp only [Scenario.advantage, Scenario.distinguisher, prob_eq, lift_bind, lift_pure, expect_bind, expect_pure]
  exact (Ctr.real_value D nd reads (fun b => ind (b = true)) (Ctr.experiment_proper D strong A) (Ctr.rel_start hD)).trans
    (Ctr.given_value D nd _ _ _).symm

end Faest.Shamir.E2E
