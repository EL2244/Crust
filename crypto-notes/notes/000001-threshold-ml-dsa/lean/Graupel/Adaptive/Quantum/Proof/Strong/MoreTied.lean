import Graupel.Adaptive.Keys.Proof.Clear
import Graupel.Adaptive.Quantum.Statement.StrongMore
import Graupel.KeySeed.Proof
/-! # The games at a release from the keys on are the games of the claims -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Finset Function Common Common.Threshold
open Graupel.Adaptive.After (dealing near stays)
open Graupel.KeySeed (Keyed serve_const)
open Graupel.Release (Reached serve_eq)
open Graupel.Tamper (mm mb bm)
namespace More
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
/-- The entries that a move adds. -/
abbrev News := Config (scheme F T N) → (x : Move (scheme F T N)) → x.Reply → List Release.Entry
def news (clear : Bool) (κ : Keys) : News F T N := fun g x r =>
  if clear then After.entries F T N Tamper.Release.Clear κ g x r else entries F T N g x r
/-- The answers with a record of marks, and with a record of entries. -/
def marking (new : News F T N) (x : Move (scheme F T N)) (g : Config (scheme F T N) × List Mark) :
    Prog Query Query.Ans (x.Reply × Config (scheme F T N) × List Mark) :=
  (fun r => (r.1, r.2, ((new g.1 x r.1).map fun e => (e, hashAt (g.1.state e.1).1 e.2.1 e.2.2.1.attempt)) ++ g.2)) <$>
    (model F T N).answer x g.1
def listing (new : News F T N) (x : Move (scheme F T N)) (g : Config (scheme F T N) × List Release.Entry) :
    Prog Query Query.Ans (x.Reply × Config (scheme F T N) × List Release.Entry) :=
  (fun r => (r.1, r.2, new g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1
/-- The game from the keys κ on. -/
def goes (new : News F T N) (win : List Mark → Goal (scheme F T N) α) (A : Threshold.Adversary (scheme F T N) α) (κ : Keys) :
    Prog Query Query.Ans Prop := do
  let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let r ← (A (κ.table, fun _ => none)).serve (marking F T N new)
    (⟨⟨κ.table, []⟩, fun i => (⟨Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩, []), ()⟩, [])
  win r.2.2 r.1 r.2.1
theorem keyed_eq (clear) (win : List Mark → Goal (scheme F T N) α) (A) :
    (fromKeys F T N clear win).chance A = (Env.random Query.law).Pr (dealing >>= fun κ => goes F T N (news F T N clear κ) win A κ) := by
  refine congrArg (Env.random Query.law).Pr ((LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => ?_))
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun K => ?_))
  have e : (fromKeys F T N clear win).answer = fun x (s : Keys × Config (scheme F T N) × List Mark) =>
      (fun r => (r.1, s.1, r.2)) <$> marking F T N (news F T N clear s.1) x s.2 := funext₂ fun x s => by
    unfold marking; rw [Functor.map_map]; rfl
  show (A _).serve (fromKeys F T N clear win).answer (κ, _) >>= _ = _
  rw [e]
  erw [serve_const fun κ => marking F T N (news F T N clear κ), bind_map_left]
  rfl
theorem success_eq (win : List Mark → Goal (scheme F T N) α) (A) :
    success F T N win A = (Env.random Query.law).Pr (dealing >>= goes F T N (entries F T N) win A) := by
  unfold success
  simp only [scheme, deal, via_bind, via_sample, via_pure]
  rfl
/-- The marks hold the entries. -/
theorem forget (new : News F T N) (p : Prog (Move (scheme F T N)) Move.Reply α) : ∀ g l,
    (fun r => (r.1, r.2.1, r.2.2.map (·.1))) <$> p.serve (marking F T N new) (g, l) = p.serve (listing F T N new) (g, l.map (·.1)) := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun g l => congrArg (Prog.draw q) (funext fun b => ih b g l)
  | ask x k ih =>
    intro g l
    refine (mb ..).trans ((bm ..).trans (Eq.trans (bind_congr fun r => (ih r.1 r.2 _).trans ?_) (bm ..).symm))
    rw [List.map_append, List.map_map]
    exact congrArg (fun m => (k r.1).serve _ (r.2, m ++ l.map (·.1))) (List.map_id' _)
theorem goes_plain (new : Keys → News F T N) (A κ) :
    goes F T N (new κ) (plainGoal F T N) A κ = After.fromKeys F T N A (fun κ => listing F T N (new κ)) κ :=
  congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.draw _) (funext fun _ =>
    Eq.symm ((congrArg (· >>= _) (forget F T N (new κ) _ _ []).symm).trans (bm ..))))
/-- On keys for which the evaluator is right, the two tests agree on all states that dealt parties reach. -/
theorem entries_same (t : 1 ≤ T) {κ} (h : E.Right κ) (a K) {g : Config (scheme F T N)}
    (u : ∀ i, Reached (Release.dealt F T N κ a K i) (g.state i).1) (x r) :
    After.entries F T N Tamper.Release.Clear κ g x r = entries F T N g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold After.entries Adaptive.entries
  dsimp only
  cases told : State.run (g.state i).1 run with
  | told s rid view live =>
    dsimp only
    refine List.filterMap_congr fun b _ => ?_
    cases m : live b with
    | none => rfl
    | some k =>
      cases v' b with
      | none => rfl
      | some v =>
        obtain ⟨-, -, ⟨α, block⟩, iff⟩ := Release.decrypts E κ T a _ (fun j => (g.state j).1) h t
          (fun _ => ⟨rfl, rfl, rfl, rfl⟩) u i run s rid view live told b k m
        exact if_congr ⟨fun c => (iff α block v).2 (c α block), fun o α' block' => (iff α' block' v).1 o⟩ rfl rfl
  | _ => rfl
theorem goes_same (t : 1 ≤ T) (win : List Mark → Goal (scheme F T N) α) (A κ) (h : ¬ ¬ E.Right κ) :
    goes F T N (news F T N true κ) win A κ = goes F T N (entries F T N) win A κ := by
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun K => congrArg (· >>= _) ?_))
  refine serve_eq (I := fun g => ∀ i, Reached (Release.dealt F T N κ a K i) (g.1.state i).1) (fun x g u => ?_)
    (fun x g u => Leaves.map _ (stays F T N x g.1 u)) _ _ fun _ => .start
  exact congrArg (· <$> _) (funext fun r => congrArg (fun l => (r.1, r.2, List.map _ l ++ g.2))
    (entries_same F T N t (not_not.1 h) a K u x r.1))
end More
open More
theorem tied : Tied := fun E F T N => by
  refine ⟨fun A => ⟨?_, ?_⟩, fun α win A => ⟨(keyed_eq ..).trans (success_eq ..).symm, fun ε t pos right => ?_⟩⟩
  · rw [keyed_eq, funext (goes_plain F T N (news F T N false) A)]
    unfold forgeUnreleased
    simp only [scheme, deal, via_bind, via_sample, via_pure]
    rfl
  · rw [keyed_eq, funext (goes_plain F T N (news F T N true) A)]
    unfold forgeClear Tamper.dealer
    simp only [via_bind, via_sample, via_pure]
    rfl
  · have same := goes_same F T N t win A
    have a := near pos (fun κ h _ => congrArg (lawWith _ · _) (same κ h)) right
    have c := near pos (fun κ h _ => congrArg (lawWith _ · _) (same κ h).symm) right
    have e := keyed_eq F T N true win A
    have e' := success_eq F T N win A
    exact abs_le.2 ⟨by linarith, by linarith⟩
end Graupel.Adaptive.Strong
