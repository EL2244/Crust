import Graupel.Turns.Keys.Proof.Run
import Graupel.Turns.Keys.Statement.Graupel
/-! # After key generation: the game with stages is the game of each origin -/
noncomputable section
namespace Graupel.Turns.Keys
open Classical Function Common Common.Threshold
open Graupel.IdealKeygen (bodies fillConfig)
open Graupel.OnRequest (InStep)
open Graupel.Release (Entry)
open Graupel.Tamper (Change Named Short mm mb bm)
open Graupel.Tamper.Release (Test entries)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party) (test : Test E) {α β : Type}
attribute [local irreducible] Short

/-- The state of the game with the change and the record. -/
abbrev Earlier.State := (Bool × Keys × Config (scheme F T N)) × List Entry
variable {F T N} in
/-- The same state in the game with stages, where t says whether the choice is still open. -/
def Earlier.State.staged (t : Option Unit) (s : Earlier.State F T N) : Staged (Dealt.Held (scheme F T N) Unit Entry) :=
  (t, if s.1.1 then some (decide (Short s.1.2.1)) else none, (s.1.2.1, s.1.2.2, ()), s.2)
abbrev answers := (graupel F T N C).answering o (model F T N) (entries F T N test)
theorem answers_live (x t) (s : Earlier.State F T N) (u : t.isNone ∨ onBelow Move.isOracle x) :
    answers F T N o C test (.inl x) (s.staged t) = (fun r => (r.1, Earlier.State.staged t r.2)) <$> Tamper.Release.answer F T N C test x s := by
  obtain ⟨⟨b, κ, g⟩, l⟩ := s
  rcases x with x | d
  · by_cases live : b = true ∨ x.isOracle
    · refine (staged_live ?_).trans ((mm ..).trans ((mm ..).trans (Eq.symm ((mm ..).trans ((congrArg _ (if_pos live)).trans (mm ..))))))
      cases b <;> simp_all [Earlier.State.staged]
    · refine (staged_refused ?_).trans (Eq.symm ((mm ..).trans ((congrArg _ (if_neg live)).trans ?_)))
      · cases b <;> simp_all [Earlier.State.staged]
      rcases x with _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | ⟨_, x⟩
      all_goals first | rfl | exact x.elim
  · obtain rfl : t = none := by simpa using u
    cases b <;> rfl
theorem answers_early (x) (s) (u : ¬ onBelow Move.isOracle x) :
    answers F T N o C test (.inl x) (some (), s) = pure (IdealKeygen.refusal F T N x, some (), s) := by
  rcases x with x | d
  · refine (staged_refused (by simpa using u)).trans ?_
    rcases x with _ | _ | _ | ⟨_, x⟩
    all_goals first | rfl | exact x.elim
  · rfl
theorem answers_choice (c κ g l) : answers F T N o C test (.inr c) (Earlier.State.staged (some ()) ((false, κ, g), l)) =
    (fun k => (some (bodies k), Earlier.State.staged none ((false, k, fillConfig F T N (bodies k) g), l))) <$> sample (o.draw c κ) := by
  have e (t κ g) : Earlier.State.staged (F := F) (T := T) (N := N) t ((false, κ, g), l) = (t, none, (κ, g, ()), l) := rfl
  simp only [e]; rfl
theorem verdict_eq (a t) (s : Earlier.State F T N) : Dealt.verdict (Release.goal F T N) a (s.staged t) =
    (fun forged => s.1.1 ∧ Short s.1.2.1 ∧ forged) <$> Release.goal F T N s.2 a s.1.2.2 := by
  refine congrArg (· <$> _) (funext fun w => ?_)
  cases e : s.1.1 <;> simp [Earlier.State.staged, e]
theorem oracle_keeps {x} (u : onBelow Move.isOracle x) (s : Earlier.State F T N) :
    ∃ p : Prog Oracle Oracle.Ans _, Tamper.Release.answer F T N C test x s = (·, s) <$> p := by
  rcases x with (z | _ | _ | _) | _ <;> cases u
  refine ⟨call z, ?_⟩
  rw [Tamper.Release.answer, Tamper.answer, if_pos (.inr rfl)]; rfl

theorem agrees_ideal (A) : forge F T N .ideal C test A = IdealKeygen.forge F T N C test A := by
  refine (Dealt.chance_eq ..).trans (Prog.Same.pr ?_ _)
  simp only [Hop.play, Dealt.begun, Dealt.opening, IdealKeygen.opening, Tamper.opening, graupel, via_self, bm]
  refine .right _ fun d => InStep.serve (h := answers F T N .ideal C test)
    (I := fun s t => s = Earlier.State.staged (cond t.1 none (some ())) t.2 ∧ (t.1 = false → t.2.1.1 = false ∧ t.2.2 = []))
    ?_ _ ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩ (by rintro a _ t ⟨rfl, -⟩; exact .of_eq (verdict_eq ..))
  rintro (x | c) _ ⟨_ | _, s⟩ φ φ' ⟨rfl, early⟩ u <;> dsimp only at early ⊢
  · by_cases live : onBelow Move.isOracle x
    · obtain ⟨p, e⟩ := oracle_keeps F T N C test live s
      rw [answers_live _ _ _ _ _ _ _ _ _ (.inr live), IdealKeygen.answer, if_pos (.inr live), e, bm, bm, bm, bm]
      exact .right _ fun r => u _ _ (false, s) ⟨rfl, early⟩
    · rw [IdealKeygen.answer, if_neg (by simpa using live)]
      exact (Prog.Same.of_eq (congrArg (· >>= φ) (answers_early F T N .ideal C test x _ live))).trans (u _ _ (false, s) ⟨rfl, early⟩)
  · rw [answers_live _ _ _ _ _ _ _ _ _ (.inl rfl), IdealKeygen.answer, if_pos (.inl rfl), bm, bm]
    exact .right _ fun r => u _ _ (true, r.2) ⟨rfl, nofun⟩
  · obtain ⟨⟨b, κ, g⟩, l⟩ := s
    obtain ⟨rfl, rfl⟩ : b = false ∧ l = [] := early rfl
    rw [cond, answers_choice, IdealKeygen.answer, if_neg nofun, bm, bm, Origin.draw]
    exact .right _ fun k => u _ _ (true, _) ⟨rfl, nofun⟩
  · exact u none _ (true, s) ⟨rfl, nofun⟩

/-- The answers of reveal. -/
def revealing (x : (Move (scheme F T N) ⊕ Change) ⊕ Unit) (s : Option Halves) :
    Prog _ (Named (Moves F T N) Change) (Reply .dealer (Moves F T N) Change x × Option Halves) := (reveal F T N (α := Unit)).host x s
theorem agrees_dealer (A) : forge F T N .dealer C test A = Tamper.Release.forge F T N C test ((reveal F T N).run A) := by
  refine (Dealt.chance_eq ..).trans (Prog.Same.pr ?_ _)
  simp only [Hop.play, Dealt.begun, Dealt.opening, Tamper.opening, Tamper.dealer, graupel, via_self, bm, LawfulMonad.bind_assoc, pure_bind]
  refine .right _ fun κ => .right _ fun a => .right _ fun K => ?_
  have run (y) : (reveal F T N).run A y = Prod.fst <$> (A (IdealKeygen.hide y)).serve (revealing F T N) (some (y.1.bodiesSk, y.1.bodiesOk)) := rfl
  rw [run, serve_map, serve_serve_pair, bm, bm]
  refine InStep.serve (h := answers F T N .dealer C test) (I := fun s t => s = Earlier.State.staged (t.1.map fun _ => ()) t.2 ∧
      ∀ b ∈ t.1, t.2.1.1 = false ∧ b = IdealKeygen.bodies t.2.1.2.1 ∧ (graupel F T N C).filled b t.2.1.2.2 = t.2.1.2.2)
    ?_ _ ⟨rfl, by rintro _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩ (by rintro a _ t ⟨rfl, -⟩; exact .of_eq (verdict_eq ..))
  rintro (x | c) _ ⟨h, s⟩ φ φ' ⟨rfl, early⟩ u <;> dsimp only at early ⊢
  · by_cases live : h.isNone ∨ onBelow Move.isOracle x
    · have e : revealing F T N (.inl x) h = (·, h) <$> call x := if_pos live
      rw [answers_live _ _ _ _ _ _ _ _ _ (by simpa using live), e, serve_map, serve_call, bm, bm, bm]
      rcases h with _ | b
      · exact .right _ fun r => u _ _ (none, r.2) ⟨rfl, nofun⟩
      obtain ⟨p, e⟩ := oracle_keeps F T N C test (by simpa using live) s
      rw [e, bm, bm]
      exact .right _ fun r => u _ _ (some b, s) ⟨rfl, early⟩
    · have e : revealing F T N (.inl x) h = pure (IdealKeygen.refusal F T N x, h) := if_neg live
      rcases h with _ | b
      · exact (live (.inl rfl)).elim
      rw [e]
      exact (Prog.Same.of_eq (congrArg (· >>= φ) (answers_early F T N .dealer C test x _ fun v => live (.inr v)))).trans
        (u _ _ (some b, s) ⟨rfl, early⟩)
  · rcases h with _ | b
    · exact u none _ (none, s) ⟨rfl, nofun⟩
    obtain ⟨⟨f, κ, g⟩, l⟩ := s
    obtain ⟨rfl, rfl, same⟩ : f = false ∧ b = IdealKeygen.bodies κ ∧ (graupel F T N C).filled b g = g := early b rfl
    refine (Prog.Same.sample_pure κ _).trans (u _ _ (none, (false, κ, g), l) ⟨?_, nofun⟩)
    exact congrArg (fun g => (none, none, (κ, g, ()), l)) same
theorem agrees_asking (A) : forge F T N .dealer C test ((asking F T N).run A) = Tamper.Release.forge F T N C test A := by
  refine (Dealt.chance_eq ..).trans (Prog.Same.pr ?_ _)
  simp only [Hop.play, Dealt.begun, Dealt.opening, Tamper.opening, Tamper.dealer, graupel, via_self, bm, LawfulMonad.bind_assoc, pure_bind]
  refine .right _ fun κ => .right _ fun a => .right _ fun K => ?_
  have all (p : Prog _ (Named (Moves F T N) Change) (Forgery types)) (s : Earlier.State F T N) :
      (p.serve (asking F T N (α := Forgery types)).host () >>= fun r => pure r.1).serve (answers F T N .dealer C test) (s.staged none) =
        (fun r => (r.1, Earlier.State.staged none r.2)) <$> p.serve (Tamper.Release.answer F T N C test) s := by
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih =>
      refine (congrArg (· >>= _) (answers_live F T N .dealer C test x none s (.inl rfl))).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
      exact bind_congr fun r => ih r.1 r.2
  refine (Prog.Same.sample_pure κ _).trans (.of_eq ((congrArg (· >>= _) (all _ ((false, κ, _), []))).trans ((bm ..).trans ?_)))
  simp only [verdict_eq]
  refine congrArg (fun x => (A (κ.table, x)).serve _ _ >>= _) (funext fun i => ?_)
  by_cases m : i ∈ C <;> simp only [Dealt.hide, m, if_true, if_false] <;> rfl

theorem reveal_passes : Passes (isOracle .dealer) (Tamper.isOracle F T N) (reveal F T N (α := α)) := by
  refine ⟨fun _ => ⟨_, rfl⟩, rfl, ?_, ?_⟩
  · rintro (x | _) s u
    exacts [⟨call x, ⟨u, one_pos, fun _ => trivial⟩, if_pos (.inr u)⟩, nomatch u]
  · rintro (x | _) s
    · simp only [reveal]; split_ifs
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · trivial
theorem reveal_sends {A : Player .dealer (scheme F T N) Change α} {n} (u : ∀ x, Law.Calls (!isOracle .dealer ·) (A x) n) (y) :
    Law.Calls (!Tamper.isOracle F T N ·) ((reveal F T N).run A y) n := by
  refine (reveal_passes F T N).calls ?_ u y
  rintro (x | _) s
  · simp only [reveal]; split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · trivial
theorem agrees : Agrees := fun _ F T N C test => ⟨agrees_ideal F T N C test, agrees_dealer F T N C test, agrees_asking F T N C test,
  fun _ _ _ u y => ⟨(reveal_passes F T N).calls (reveal_passes F T N).quiet (fun x => (u x).1) y, reveal_sends F T N (fun x => (u x).2) y⟩,
  fun _ _ _ _ u => ⟨(reveal_passes F T N).caps u, fun M w i =>
    (((reveal_passes F T N).alike u i).calls_iff M).1 (reveal_sends F T N w i)⟩⟩
end Graupel.Turns.Keys
