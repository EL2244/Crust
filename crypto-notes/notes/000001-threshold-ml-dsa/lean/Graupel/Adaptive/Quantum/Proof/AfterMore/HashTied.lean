import Graupel.Adaptive.Quantum.Proof.Strong.MoreTied
import Graupel.Adaptive.Quantum.Proof.StrongAfter.SplitCounts
import Graupel.Adaptive.Quantum.Statement.AfterMore
/-! # After an altered dealer: the games from the keys on are the games of the claims -/
noncomputable section
namespace Graupel.Adaptive.After.More
open Classical Finset Function Common Common.Threshold Graupel.Falls
open Graupel.Adaptive.After.Strong.Front (Plays)
open Graupel.Adaptive.Strong (Mark hashAt pointGoal plainGoal ReleasedOn)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Release (Test)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type}
attribute [local irreducible] Tamper.Short
namespace Hash
theorem bind_of_leaves {P : α → Prop} {p : Prog Query Query.Ans α} {f g : α → Prog Query Query.Ans β} (h : Leaves P p)
    (e : ∀ a, P a → f a = g a) : p >>= f = p >>= g := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
variable (S) in
/-- The answers with the record of marks. -/
def marking (test : Test E) (x : Call S F T N) (s : Play F T N × List Mark) : Prog Query Query.Ans (Reply S F T N x × Play F T N × List Mark) :=
  (fun r => (r.1, r.2, ((r.2.record.take (r.2.record.length - s.1.record.length)).map
    fun e => (e, hashAt (s.1.g.state e.1).1 e.2.1 e.2.2.1.attempt)) ++ s.2)) <$> answer S F T N test x s.1
theorem keyed_eq (test) (win : List Mark → Goal (scheme F T N) α) (A : Plays F T N S α) :
    (fromKeys S F T N test win).chance A = (Env.random Query.law).Pr (opening F T N >>= fun y =>
      (A y.1).serve (marking S F T N test) (⟨false, false, y.2.1, y.2.2, []⟩, []) >>= fun r =>
        (fun won => r.2.1.changed ∧ Short r.2.1.κ ∧ won) <$> win r.2.2 r.1 r.2.1.g) := by
  unfold KeySeed.Keyed.chance opening Tamper.dealer
  simp only [Hop.via_bind, Common.via_sample, Hop.via_pure, LawfulMonad.bind_assoc, bind_map_left, LawfulMonad.pure_bind]
  rfl
/-- Each answer puts its entries in front of the record. -/
theorem grown (test) (x : Call S F T N) (s : Play F T N) : Leaves (fun r => ∃ n, r.2.record = n ++ s.record) (answer S F T N test x s) := by
  obtain ⟨a, b, κ, c, l⟩ := s
  rcases x with (x | d) | y
  · cases b
    · exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨[], rfl⟩) _)
    · exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨_, rfl⟩) _)
  · show ∃ n, Play.record (ite ..) = _
    split_ifs <;> exact ⟨[], rfl⟩
  · cases a
    exacts [fun _ => ⟨[], rfl⟩, ⟨[], rfl⟩]
theorem marks_fst {s s' : Play F T N} {l : List Mark} (h : l.map (·.1) = s.record) (u : ∃ n, s'.record = n ++ s.record) :
    (((s'.record.take (s'.record.length - s.record.length)).map
      fun e => ((e, hashAt (s.g.state e.1).1 e.2.1 e.2.2.1.attempt) : Mark)) ++ l).map (·.1) = s'.record := by
  obtain ⟨n, e⟩ := u
  rw [List.map_append, List.map_map, h, e, List.length_append, Nat.add_sub_cancel, List.take_left']
  exacts [congrArg (· ++ _) (List.map_id' _), rfl]
/-- The marks hold the record. -/
theorem forget (test) (p : Prog _ (Reply S F T N) α) : ∀ s l, l.map (·.1) = s.record →
    (fun r => (r.1, r.2.1, r.2.2.map (·.1))) <$> p.serve (marking S F T N test) (s, l) =
      (fun r => (r.1, r.2, r.2.record)) <$> p.serve (answer S F T N test) s := by
  induction p with
  | ret a => exact fun s l h => congrArg (fun m => Prog.ret (a, s, m)) h
  | draw q k ih => exact fun s l h => congrArg (Prog.draw q) (funext fun b => ih b s l h)
  | ask x k ih =>
    intro s l h
    refine (mb ..).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
    exact bind_of_leaves (grown F T N test x s) fun r u => ih r.1 r.2 _ (marks_fst F T N h u)
theorem unmarked (test) (p : Prog _ (Reply S F T N) α) (s l) :
    (fun r => (r.1, r.2.1)) <$> p.serve (marking S F T N test) (s, l) = p.serve (answer S F T N test) s :=
  Out.serve_onto (H := marking S F T N test) (h := answer S F T N test) Prod.fst (fun _ _ => (mm ..).trans (id_map _)) p (s, l)
/-- The state with no record. -/
def strip (s : Play F T N) : Play F T N := { s with record := [] }
/-- Beside the record, the runs under two tests are the same. -/
theorem stripped (t t' : Test E) (p : Prog _ (Reply S F T N) α) (s) :
    (fun r => (r.1, strip F T N r.2)) <$> p.serve (answer S F T N t) s = (fun r => (r.1, strip F T N r.2)) <$> p.serve (answer S F T N t') s := by
  have one (t : Test E) := Out.serve_onto (H := answer S F T N t) (h := fun x s => (fun r => (r.1, strip F T N r.2)) <$> answer S F T N t' x s)
    (strip F T N) (fun x s => by
      obtain ⟨a, b, κ, c, l⟩ := s
      rcases x with (x | d) | y
      · cases b <;> exact (mm ..).trans (Eq.symm (mm ..))
      · cases a <;> cases b <;> rfl
      · cases a <;> rfl) p s
  exact (one t).trans (one t').symm
theorem blind_eq (test) {win : List Mark → Goal (scheme F T N) α} (win' : List Release.Entry → Goal (scheme F T N) α)
    (blind : ∀ l, win l = win' (l.map (·.1))) (A : Plays F T N S α) :
    (fromKeys S F T N test win).chance A = (Env.random Query.law).Pr (opening F T N >>= fun y =>
      (A y.1).serve (answer S F T N test) ⟨false, false, y.2.1, y.2.2, []⟩ >>= fun r =>
        (fun won => r.2.changed ∧ Short r.2.κ ∧ won) <$> win' r.2.record r.1 r.2.g) := by
  rw [keyed_eq]
  refine congrArg _ (bind_congr fun y => ?_)
  have := congrArg (· >>= fun (r : α × Play F T N × List Release.Entry) => (fun won => r.2.1.changed ∧ Short r.2.1.κ ∧ won) <$> win' r.2.2 r.1 r.2.1.g)
    (forget F T N test (A y.1) ⟨false, false, y.2.1, y.2.2, []⟩ [] rfl)
  simp only [blind]
  exact (bm ..).symm.trans (this.trans (bm ..))
end Hash
open Hash
theorem tied : Tied := fun S E F T N test => by
  refine ⟨fun A => ⟨fun m => ?_, blind_eq F T N test (fun l => (model F T N).forged 4 fun w f => ∀ y z,
    (model F T N).New w (Released F T N l w y z) true 4 f) (fun _ => rfl) A⟩,
    fun A => blind_eq F T N test (fun l => pointGoal F T N (l.map (·, none))) (fun l => ?_) A⟩
  · refine (blind_eq F T N test (fun _ => (model F T N).forged 4 (Unsigned F T N m)) (fun _ => rfl) A).trans
      (congrArg _ (bind_congr fun y => ?_))
    have := congrArg (· >>= fun (r : Forgery types × Play F T N) => (fun won => r.2.changed ∧ Short r.2.κ ∧ won) <$>
      (model F T N).forged 4 (Unsigned F T N m) r.1 r.2.g) (stripped F T N test (fun _ _ _ _ _ => True) (A y.1) ⟨false, false, y.2.1, y.2.2, []⟩)
    exact (bm ..).symm.trans (this.trans (bm ..))
  · have e : ((l.map (·.1)).map fun e => ((e, none) : Mark)).map (·.1) = l.map (·.1) := List.map_map.trans (List.map_id' _)
    unfold pointGoal Adaptive.Strong.picked ReleasedOn
    rw [e]
end Graupel.Adaptive.After.More
