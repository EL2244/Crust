import Rep3.EndToEnd.CtrInstance
import Potluck.Threshold.Count
/-! The real game is the distinguisher's experiment with real streams. -/
namespace Faest.Rep3.E2E.Ctr
open Prog hiding pure bind
open Thr.Count (sim1 bind0 lazily0 deal0 keyGen0)
variable (D : Scenario) (M : Simulation D.C) {α : Type}

/-- The payoff of the distinguisher's experiment, if the strings `pre` were drawn early. -/
noncomputable def value (F : α → Rat) : Prog (Boxes D.C) α → (Job → Instance D.C) → (Job → Option Seed) → Rat
  | .pure a, _, _ => F a
  | .unif _ k, s, pre => avg fun i => value F (k i) s pre
  | .query m k, s, pre => step D M m (s m.job) (pre m.job) fun I p =>
    value F (k (viewOf D m.job I)) (update s m.job I) (update pre m.job p)

theorem update_twice (f : Job → α) (j a b) : update (update f j a) j b = update f j b := by
  funext i; unfold update; split <;> rfl
theorem update_comm (f : Job → α) {i j} (h : j ≠ i) (a b) : update (update f i a) j b = update (update f j b) i a := by
  funext k; unfold update; grind

theorem value_defer (F : α → Rat) (X s pre job) :
    value D M F X s (update pre job none) = avg fun x => value D M F X s (update pre job (some x)) := by
  induction X generalizing s pre with
  | pure a => simp only [value, avg_const]
  | unif n k ih => simp only [value, ih]; exact avg_comm _
  | query m k ih =>
    by_cases e : m.job = job
    · subst e; simp only [value, update_same, update_twice]
      exact step_defer D M _ _ fun _ => ih _ _ _
    · simp only [value, update_other _ _ e, update_comm _ e, ih, step_avg]

/-- A party joins an empty batch. -/
def improper {C : Ctx} (m : Move C) : Bool :=
  match m.action, m.job with | .join .., .presign b _ => b.size = 0 | _, _ => false

theorem real_expect (m nets f) :
    (realBoxes D m nets).expect f = realStep D m (nets m.job) fun N => f (N.view D.corrupt, update nets m.job N) := by
  unfold realBoxes realStep
  cases m.action <;> simp only [bind_eq, pure_eq, expect_bind, expect_pure, expect_bits, SetUp.act, avg_const]

theorem real_value (reads : ∀ job pk, job.Proper → (D.protocol job pk).Reads (M.length job)) (F : α → Rat) {X : Prog (Boxes D.C) α}
    (hX : X.AtMost improper 0) {nets s pre} (r : ∀ job, Rel D M job (nets job) (s job) (pre job)) :
    (X.simulate (realBoxes D) nets).expect (fun r => F r.1) = value D M F X s pre := by
  induction X generalizing nets s pre with
  | pure a => rfl
  | unif n k ih => rw [simulate_unif, expect_unif, value]; exact avg_congr fun i => ih i (hX i) r
  | query m k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 hX
    have ok : ¬ improper m = true := fun h => nomatch h1 h
    rw [ite_eq_right ok] at h2
    rw [simulate_query, expect_bind, real_expect, value]
    refine step_real (r m.job) (fun i a b e => ?_) (fun _ => value_defer ..) fun N I p x => ?_
    · cases hj : m.job with
      | keyGen => trivial
      | presign b n => exact Nat.pos_of_ne_zero (by simpa [improper, e, hj] using ok)
    · dsimp only; rw [x.view (reads _)]
      refine ih _ (h2 _) fun job => ?_
      unfold update; split
      next e => exact e ▸ x
      next => exact r job

theorem ask_expect (n : Nat) (y : Seed) (f : BitVec n → Rat) :
    ((ask (S := Streams) n).lift (S := Streams) (ctrStreams D.counter)).expect f =
      avg fun x : Seed => f (bvOfFn n (ctrStream D.counter (x ^^^ y))) := by
  rw [lift_ask (S := Streams), ctrStreams, expect_bind, expect_bits]
  exact (avg_inj (· ^^^ y) (fun _ _ => (BitVec.xor_left_inj _).1) fun x => f (bvOfFn n (ctrStream D.counter x))).symm

theorem record_expect (m I) (K : Instance D.C → Option Seed → Rat) :
    ((D.record M (ask (S := Streams)) m I).lift (S := Streams) (ctrStreams D.counter)).expect (K · none) = step D M m I none K := by
  obtain ⟨job, a, pk⟩ := m
  cases a with
  | join i ident input =>
    simp only [Scenario.record, step, newcomer]
    split
    · rfl
    simp only [bind_eq, pure_eq, lift_bind, lift_bits, expect_bind, expect_bits, Option.elim_some]
    refine avg_congr fun a => avg_congr fun b => ?_
    split
    · simp only [lift_bind, lift_pure, expect_bind, expect_pure]
      exact (ask_expect D _ ((enter D i (a, b) ⟨job, .join i ident input, pk⟩ I).fresh (hid D + 2)).2 _).trans (avg_congr fun _ => rfl)
    · rfl
  | _ => rfl

theorem given_value (F : α → Rat) (X : Prog (Boxes D.C) α) (s) :
    ((X.simulate (D.givenStreams M) s).lift (S := Streams) (ctrStreams D.counter)).expect (fun r => F r.1) =
      value D M F X s fun _ => none := by
  induction X generalizing s with
  | pure a => rfl
  | unif n k ih => simp only [simulate_unif, lift_unif, expect_unif, value, ih]
  | query m k ih =>
    have : update (fun _ => (none : Option Seed)) m.job none = fun _ => none := funext fun _ => ite_self _
    rw [simulate_query, value, ← record_expect, Scenario.givenStreams]
    simp only [bind_eq, pure_eq, lift_bind, lift_pure, expect_bind, expect_pure, ih, this, viewOf]

/-! ## No honest party joins an empty batch -/

def needsImproper {C : Ctx} : Need C → Bool | .box m => improper m | _ => false

theorem parties_proper (owner q s) : AtMost (S := Needs D.C) needsImproper (D.parties owner q s) 0 := by
  have move (m s) (h : improper m = false) : AtMost (S := Needs D.C) needsImproper (D.move m s) 0 := by
    simp [Scenario.move, AtMost, needsImproper, h]
  have expand (pk ses i) : AtMost (S := Needs D.C) needsImproper (D.expand pk ses i) 0 := fun _ => trivial
  have mask (pk r key i j) : AtMost (S := Needs D.C) needsImproper (D.mask pk r key i j) 0 := by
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
        exact decide_eq_false (Nat.ne_of_gt (Option.ite_none_right_eq_some.1 h).1.1)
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
  refine bind0 ?_ fun owner => AtMost.map (sim1 (S := Needs D.C) (p := needsImproper) (fun q s => ?_)
    (sim1 (p := fun _ => false) (parties_proper D owner) (atMost_false _ 0) _) _) _
  · unfold Scenario.drawOwner; split
    · exact bind0 (keyGen0 (trio D.C)) fun _ => (deal0 (trio D.C) _).map _
    · trivial
  · cases q with
    | box m => exact (atMost_ask (S := Boxes D.C) m).map _
    | key name => exact lazily0 (atMost_bits _ _) _ _

end Ctr

open Prog in
theorem ctrStep (D : Scenario) (M : Simulation D.C) : D.CtrStep M := fun reads strong A => by
  simp only [Scenario.advantage, Scenario.distinguisher, prob_eq, lift_bind, lift_pure, expect_bind, expect_pure]
  exact (Ctr.real_value D M reads (fun b => ind (b = true)) (Ctr.experiment_proper D strong A) Ctr.rel_start).trans
    (Ctr.given_value D M _ _ _).symm

end Faest.Rep3.E2E
