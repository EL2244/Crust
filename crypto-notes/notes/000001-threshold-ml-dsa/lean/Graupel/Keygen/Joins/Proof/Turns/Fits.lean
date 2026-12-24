import Graupel.Keygen.Joins.Proof.Turns.Goals
import Graupel.Keygen.Joins.Proof.Staged.Over
/-! # Form 0 and tokens meet what the step to the game with stages asks -/
noncomputable section
namespace Graupel.Keygen.Joins.Turning
open Classical Finset Function Common Common.Threshold
open Links.Trim (Near Calm Inside map_map leaves_via leaves_seq)
open IdealKeygen (Blind seeded fill)
open Tamper.Release (Test)
open Turns Turns.Keys Turns.Keys.Strong
variable {E : Evaluator} {α β : Type}

theorem calm_mild {P : α → Prop} {p : Prog Crew.Oracle Crew.Oracle.Ans α} (h : Near Mild P p) :
    Near (Sum.elim NoHalves fun _ => True) P p := near_imp h fun
  | .inl z, u => by cases z <;> trivial
  | .inr _, _ => trivial
theorem near_calm {Q : Type} {R : Q → Type} {G : Q → Prop} {P : α → Prop} {p : Prog Q R α} (h : Near G P p) : Calm G p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem near_onOracles {Ask : Type} {Ans : Ask → Type} {P : α → Prop} {p : Prog Crew.Oracle Crew.Oracle.Ans α} (h : Near Mild P p) :
    Near (Sum.elim (Sum.elim NoHalves fun _ => True) fun _ => True) P (Threshold.onOracles (Ans := Ans) p) :=
  near_via (calm_mild h) fun _ u => Near.call u
theorem pad_inputs (blind : Blind E) (F : Primitives E) (N s) (p : Secrets) : Release.padInputs F (recut N s p) = Release.padInputs F p := by
  obtain ⟨-, rest⟩ := blind s p.table
  obtain ⟨va, re, sw⟩ := rest p.id
  unfold Release.padInputs Evaluator.lockInput
  simp only [recut, inside, va, re, sw]; rfl

namespace Crews
variable (blind : Blind E) (C : Finset Party) (F : Crew.Primitives E) (Z : Crew.Sizes)
theorem mild_call {N} (k) (x) (h : Good (E := E) N x) : Calm Mild (Crew.primitives F k x) := by
  rcases x with x | _ | _
  exacts [mild_base F k x h, ⟨trivial, fun _ => trivial⟩, trivial]
theorem scheme_near {i} {st : State E} (h : Inside Z.N i st) (hi : i.val < Z.N) (run x c) :
    Near (Sum.elim (Sum.elim NoHalves fun _ => True) fun _ => True) (fun y => Inside Z.N i y.2) ((Crew.scheme F Z).step i run x c st) := by
  refine near_onOracles (p := (Crew.input Z st.secrets x).elim _ _) ?_
  cases Crew.input Z st.secrets x with
  | none => exact h
  | some x => exact near_map (near_via (step_near Z h hi run x) (mild_call F _)) fun _ u => u
include blind in
theorem scheme_lift {i} {st : State E} (h : Inside Z.N i st) (hi : i.val < Z.N) (run x c s) :
    (Crew.scheme F Z).step i run x c { st with secrets := recut Z.N s st.secrets } =
      (fun y => (y.1, ({ y.2 with secrets := recut Z.N s y.2.secrets } : State E))) <$> (Crew.scheme F Z).step i run x c st := by
  refine (congrArg Threshold.onOracles ?_).trans (via_map ..)
  obtain ⟨p, rn, batch⟩ := st
  rw [show Crew.input Z (recut Z.N s p) x = Crew.input Z p x from rfl]
  cases Crew.input Z p x with
  | none => rfl
  | some x =>
    have e := (step_near Z h hi run x).via (h := Crew.primitives F (recut Z.N s p).keys) (h' := Crew.primitives F p.keys) fun
      | .inl (.oracle _), _ | .inl (.hash _), _ | .inr (.mask _), _ => rfl
      | .inl (.prf j y), l => congrArg (fun k => (pure (F.prf k y) : Prog Crew.Oracle Crew.Oracle.Ans _))
          (show (recut Z.N s p).keys j = p.keys j from if_pos l.1)
      | .inr (.approval j y), l => congrArg (fun k => pure (F.approve (F.approvalKey k y.toDirection) y)) (if_pos l)
    have a := step_again Z blind s (recut Z.N s p).keys p rn batch run x
    have b : Crew.step Z ⟨p, rn, batch⟩ run x = _ := step_again Z blind p.table.seed p.keys p rn batch run x
    refine (congrArg (fun q => _ <$> Prog.via _ q) a).trans (Eq.trans ?_ (congrArg (fun q => _ <$> _ <$> Prog.via _ q) b).symm)
    simp only [via_map, e, Functor.map_map]
    exact Eq.symm ((Functor.map_map ..).trans (Functor.map_map ..))
include blind in
theorem note_lift {t t' : Test E} {κ κ' s} {g g' : Config (Crew.scheme F Z)} {i} (run x r) (e : ∀ p, t κ (recut Z.N s p) = t' κ' p)
    (h : g.state i = ({ (g'.state i : State E) with secrets := recut Z.N s (g'.state i : State E).secrets } : State E)) :
    FormZero.noting F Z t κ g (.step i run x) r = FormZero.noting F Z t' κ' g' (.step i run x) r := by
  rcases x with c | (_ | _ | _ | _ | _ | _ | v')
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  simp only [FormZero.noting, Crew.Pass.meeting, h, e, pad_inputs blind]
/-- The parts that do not read the goal. -/
def fits {win : List Release.Entry → Goal (Crew.scheme F Z) α} {out}
    (seed : ∀ s t ev st st' l a, win l a ⟨⟨seeded s t, ev⟩, st, ()⟩ = win l a ⟨⟨t, ev⟩, st', ()⟩) (mild : ∀ l a g, Calm Mild (win l a g)) :
    Joins.Form.Fits (⟨FormZero.dealt F Z C, Crew.model F Z, .beside fun _ => unif Opener, fresh, (), id, FormZero.noting F Z, win, out⟩ :
      Joins.Form E (Crew.scheme F Z) Tamper.Change Release.Entry α) (Z.f + 1) Z.N C where
  sound := Routing.beside_sound (fun _ => rfl) fun _ => rfl
  β := Fin (Z.f + 1 - 1) → RQ
  μ := unif _
  first κ K a i := (⟨⟨i, Z.f + 1, Z.N, κ.table, F.hash (.sharing κ.table.toPublished (Z.f + 1) Z.N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩ : State E)
  Inv := Inside Z.N
  noAsk := inferInstanceAs (IsEmpty Empty)
  deal := by
    simp only [FormZero.dealt, Tamper.dealer, via_bind, via_sample, via_pure, _root_.map_bind, map_pure]
    exact .right _ fun κ => .sample_swap _ _ _
  base _ := rfl
  change κ K e b κ' d h i hi w hd := by
    simp only [FormZero.dealt, Tamper.Change.state, Tamper.Change.share, fresh, id, hi, w, hd, false_or, if_true, Option.getD_some]
    rfl
  load _ _ := rfl
  fresh p e := ⟨rfl, e, fun _ => trivial, fun _ _ e => nomatch e⟩
  step i run x c st hi h := ⟨scheme_lift blind F Z h hi run x c, (scheme_near F Z h hi run x c).leaves, near_calm (scheme_near F Z h hi run x c)⟩
  allows _ _ _ _ _ := Iff.rfl
  note _ _ _ _ _ _ _ _ run x r e _ h := note_lift blind F Z run x r e h
  silent _ _ _ _ _ := rfl
  win l a s g g' e := by
    obtain ⟨w, st, _⟩ := g; obtain ⟨⟨t, ev⟩, st', _⟩ := g'; cases e
    exact seed ..
  quiet l a g := calm_mild (mild l a g)
def plain_fits : (crews C F Z).Fits (Z.f + 1) Z.N C := fits blind C F Z (goal_seed F Z) (goal_mild F Z)
def lists_fits (form n) : (crewLists C F Z form n).Fits (Z.f + 1) Z.N C :=
  fits blind C F Z (fun s t ev st st' l => lists_seed F Z s t ev st st' l form) fun l => lists_mild F Z l form
end Crews

namespace Tokens
variable (blind : Blind E) (C : Finset Party) (F : Turns.Whole.Primitives E) (Z : Turns.Whole.Sizes)
theorem mild_call {N} (k) (x) (h : Good (E := E) N x) : Calm Mild (Turns.Whole.primitives F k x) := by
  rcases x with x | _ | _ | _ | _
  exacts [mild_base F k x h, ⟨trivial, fun _ => trivial⟩, trivial, trivial, trivial]
theorem scheme_near {i} {st : Turns.Whole.State E} (h : Inside Z.N i st) (hi : i.val < Z.N) (run x c) :
    Near (Sum.elim (Sum.elim NoHalves fun _ => True) fun _ => True) (fun y => Inside Z.N i y.2) ((Turns.Whole.scheme F Z).step i run x c st) := by
  refine near_onOracles (p := (Turns.Whole.input Z st.secrets x).elim _ _) ?_
  cases Turns.Whole.input Z st.secrets x with
  | none => exact h
  | some x => exact near_map (near_via (step_near Z h hi run x) (mild_call F _)) fun _ u => u
include blind in
theorem scheme_lift {i} {st : Turns.Whole.State E} (h : Inside Z.N i st) (hi : i.val < Z.N) (run x c s) :
    (Turns.Whole.scheme F Z).step i run x c { st with secrets := recut Z.N s st.secrets } =
      (fun y => (y.1, ({ y.2 with secrets := recut Z.N s y.2.secrets } : Turns.Whole.State E))) <$> (Turns.Whole.scheme F Z).step i run x c st := by
  refine (congrArg Threshold.onOracles ?_).trans (via_map ..)
  obtain ⟨p, s1, rn, batch⟩ := st
  rw [show Turns.Whole.input Z (recut Z.N s p) x = Turns.Whole.input Z p x from rfl]
  cases Turns.Whole.input Z p x with
  | none => rfl
  | some x =>
    have e := (step_near Z h hi run x).via (h := Turns.Whole.primitives F (recut Z.N s p).keys) (h' := Turns.Whole.primitives F p.keys) fun
      | .inl (.oracle _), _ | .inl (.hash _), _ | .inr (.mask _), _ | .inr (.hash _), _ => rfl
      | .inl (.prf j y), l => congrArg (fun k => pure (F.prf k (.inl y))) (if_pos (show j.val < Z.N from l.1))
      | .inr (.prf j y), l => congrArg (fun k => pure (F.prf k (.inr y))) (if_pos l)
      | .inr (.approval j y), l => congrArg (fun k => pure (F.approve (F.prf k (.inr (.approvalKey y.toDirection))) y)) (if_pos l)
    have a := step_again Z blind s (recut Z.N s p).keys p s1 rn batch run x
    have b : Turns.Whole.step Z ⟨p, s1, rn, batch⟩ run x = _ := step_again Z blind p.table.seed p.keys p s1 rn batch run x
    refine (congrArg (fun q => _ <$> Prog.via _ q) a).trans (Eq.trans ?_ (congrArg (fun q => _ <$> _ <$> Prog.via _ q) b).symm)
    simp only [via_map, e, Functor.map_map]
    exact Eq.symm ((Functor.map_map ..).trans (Functor.map_map ..))
include blind in
theorem lock_input (N s) (p : Secrets) : Turns.Whole.Pass.lockInput F (recut N s p) = Turns.Whole.Pass.lockInput F p := by
  obtain ⟨-, rest⟩ := blind s p.table
  obtain ⟨va, re, sw⟩ := rest p.id
  unfold Turns.Whole.Pass.lockInput Evaluator.lockInput
  simp only [recut, inside, va, re, sw]
include blind in
theorem note_lift {t t' : Test E} {κ κ' s} {g g' : Config (Turns.Whole.scheme F Z)} {i} (run x r) (e : ∀ p, t κ (recut Z.N s p) = t' κ' p)
    (h : g.state i = ({ (g'.state i : Turns.Whole.State E) with secrets := recut Z.N s (g'.state i : Turns.Whole.State E).secrets } : Turns.Whole.State E)) :
    WithTokens.noting F Z t κ g (.step i run x) r = WithTokens.noting F Z t' κ' g' (.step i run x) r := by
  rcases x with c | (_ | _ | _ | _ | _ | _ | _ | v' | _)
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  simp only [WithTokens.noting, Turns.Whole.Pass.meeting, h, e, lock_input blind]
/-- The parts that do not read the goal. -/
def fits (one : Z.exact = false) {win : Turns.Whole.Pass.Aim F Z α} {out}
    (seed : ∀ s t ev st st' l a, win l a ⟨⟨seeded s t, ev⟩, st, ()⟩ = win l a ⟨⟨t, ev⟩, st', ()⟩) (mild : ∀ l a g, Calm Mild (win l a g)) :
    (tokens C F Z win out).Fits (Z.f + 1) Z.N C where
  sound := Routing.beside_sound (fun _ => rfl) fun _ => rfl
  β := (Fin Z.f → RQ) × (Fin Z.f → Vec 5 Fq)
  μ := (unif _).bind fun a => (unif _).map (a, ·)
  first κ K a := Turns.Whole.Pass.dealt F Z κ a.1 K a.2
  Inv := Inside Z.N
  noAsk := inferInstanceAs (IsEmpty Empty)
  deal := by
    refine .right _ fun κ => (Prog.Same.sample_swap _ _ _).trans (.right _ fun K => ?_)
    refine .symm ((Prog.Same.sample_bind _ _ _).trans (.right _ fun a => ?_))
    exact .sample_map _ _ _
  base _ := rfl
  change κ K e b κ' d h i hi w hd := by
    simp only [tokens, WithTokens.dealt, WithTokens.Shift.state, Turns.Whole.Pass.dealt, Tamper.Change.share, hi, w, hd, one, false_or, if_true,
      Option.getD_some, Pi.zero_apply, add_zero]
    rfl
  load _ _ := rfl
  fresh p e := ⟨rfl, e, fun _ => trivial, fun _ _ e => nomatch e⟩
  step i run x c st hi h := ⟨scheme_lift blind F Z h hi run x c, (scheme_near F Z h hi run x c).leaves, near_calm (scheme_near F Z h hi run x c)⟩
  allows _ _ _ _ _ := Iff.rfl
  note _ _ _ _ _ _ _ _ run x r e _ h := note_lift blind F Z run x r e h
  silent _ _ _ _ _ := rfl
  win l a s g g' e := by
    obtain ⟨w, st, _⟩ := g; obtain ⟨⟨t, ev⟩, st', _⟩ := g'; cases e
    exact seed ..
  quiet l a g := calm_mild (mild l a g)
def plain_fits (one : Z.exact = false) : (tokens C F Z (Turns.Whole.Pass.goal F Z) id).Fits (Z.f + 1) Z.N C :=
  fits blind C F Z one (goal_seed F Z) (goal_mild F Z)
def lists_fits (one : Z.exact = false) (form : Strong.Form) (n) : (tokens C F Z (form.goal F Z) (first n)).Fits (Z.f + 1) Z.N C :=
  fits blind C F Z one (fun s t ev st st' l => lists_seed F Z s t ev st st' l form) fun l => lists_mild F Z l form
end Tokens
end Graupel.Keygen.Joins.Turning
