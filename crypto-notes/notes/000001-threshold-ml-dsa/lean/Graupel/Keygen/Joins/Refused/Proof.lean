import Graupel.Keygen.Joins.Refused.Statement
import Graupel.Keygen.Joins.Main
import Graupel.Keygen.Joins.Proof.Staged.Signing
import Graupel.Keygen.Joins.Proof.Renamed
import Graupel.Tamper.Refused.Follows
/-! # The later games behind the swap -/
noncomputable section
namespace Graupel.Keygen.Joins.Refused.Proof
open Classical Finset Function Common Common.Threshold
open Common.Threshold.Refused (void void_start step_void)
open Turns.Keys (terms Player)
open Ideal (answer)
section
variable {E : Evaluator} {T N : ℕ} {C : Finset Party} {Aux Mark O X Y α D : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO}
  {P : Form E S X Y α} {c : Count}
def clear (s : ((voiding P).later T N C c D).S) : (P.later T N C c D).S := ((s.1.1, void s.1.2.1, s.1.2.2), s.2)
/-- The record does not read the log or the old committee of a command. -/
def Unread (P : Form E S X Y α) : Prop := ∀ t κ g i run x r, P.note t κ (void g) (.step i run (voided x)) r = P.note t κ g (.step i run x) r
theorem one (deaf : P.model.Deaf) (un : Unread P) (K) (x) (s : Ideal.Stage D × ((voiding P).later T N C c D).S) :
    (swap T N C P c D x).serve (answer T N C _ call K) (s.1, clear s.2) = (fun r => (r.1, r.2.1, clear r.2.2)) <$> answer T N C _ call K x s := by
  obtain ⟨k, ⟨u, g, l⟩, tab⟩ := s
  rcases x with (⟨i, run, x⟩ | z) | z | ch | d | i <;> refine (serve_call ..).trans ?_
  · simp only [answer, clear, Form.later, Later.over, Form.signing, voiding]
    split_ifs
    · erw [step_void deaf i run x g]
      simp only [via_map, Functor.map_map]
      erw [serve_map, serve_map, Functor.map_map, Functor.map_map]
      exact congrArg (· <$> _) (funext fun r => by rw [un])
    · rfl
  · simp only [answer, clear, Form.later, Later.over, Form.signing, voiding, via_map, Functor.map_map]
    erw [serve_map, serve_map, Functor.map_map, Functor.map_map]
  · simp only [answer, Functor.map_map]
  · cases k <;> first | rfl | simp only [answer, Functor.map_map]
  · cases k <;> rfl
  · cases k
    iterate 2 rfl
    simp only [answer, map_pure]
    split_ifs <;> rfl
theorem carried (deaf : P.model.Deaf) (un : Unread P) : Carried T N C P c := fun D B => by
  refine ⟨Ideal.chance_renamed (φ := clear) (one deaf un) (congrArg (fun g : Config S =>
      ((((∅, fun _ => none, False), g, []), fun _ => none) : (P.later T N C c D).S)) (void_start ..)) (fun _ _ => rfl) B,
    fun _ _ h t => ⟨Ideal.calls_renamed (fun x => ?_) (h t).1, Ideal.calls_renamed (fun x => ?_) (h t).2⟩⟩
  all_goals rcases x with (⟨i, run, x⟩ | z) | z | ch | d | i <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem secure_of (go : Carried T N C P c) (step : P.Staged T N C c) {b : Player .ideal S X α → ℕ → ℕ → ℝ}
    (le : Program.Sized T N C → ∀ D (B : Ideal.Adversary (P.later T N C c D)) qH M, Turns.Keys.Bounded .ideal (P.staged B) qH M →
      P.chance C c (P.staged B) ≤ b (P.staged B) qH M) : Secure T N C P c b := fun R J loads Q L n qH q₂ M m q₁ K₀ κ σ _ _ _ party G A Φ sized =>
  Main.carries T N C R J loads α _ _ (fun B qH M w => (go _ B).1.trans_le ((step _ _).1.trans
    (le sized _ _ qH M ((step _ _).2 qH M ((go _ B).2 _ _ w))))) Q L n qH q₂ M m q₁ K₀ κ σ party G A Φ sized
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
theorem held_deaf : ((OnRequest.rule F T N).model (model F T N)).Deaf := by
  have d := Tamper.Refused.Deaf.deaf F T N
  have e (w) : (OnRequest.rule F T N).log w.voided = ((OnRequest.rule F T N).log w).voided := by
    refine congrArg (Log.mk _) ((List.filterMap_map ..).trans (Eq.trans (List.filterMap_congr fun e _ => ?_) (List.map_filterMap ..).symm))
    rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _ | _, o, l⟩ | i <;> rfl
  refine ⟨fun i run x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  simp only [OnRequest.Rule.model, e]
  rcases x with t | x | x
  · have := d.allows ((OnRequest.rule F T N).log w) i run (.inl t)
    cases t <;> simpa [OnRequest.Rule.sort, voided] using this
  · simpa [OnRequest.Rule.sort, voided] using d.allows ((OnRequest.rule F T N).log w) i run (.inr x)
  · simp [OnRequest.Rule.sort, voided]
theorem carries : Carries := fun c E F T N C => by
  refine ⟨carried (Tamper.Refused.Deaf.deaf F T N) ?_, carried (held_deaf F T N) ?_, fun form n =>
    ⟨carried (Tamper.Refused.Deaf.deaf F T N) ?_, carried (held_deaf F T N) ?_⟩⟩
  all_goals intro t κ g i run x r
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  · rcases x with (_ | _ | _ | _ | _) | _ | _ <;> rfl
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  · rcases x with (_ | _ | _ | _ | _) | _ | _ <;> rfl
theorem unforgeable : Unforgeable := fun c E F T N C blind fit x hx y hy ε e r =>
  have step := Signing.staged c E F T N C blind fit
  have go := carries c E F T N C
  ⟨secure_of go.1 step.1 fun z _ _ _ _ b => (Turns.Keys.counts E F T N .ideal C c.ideal ε _ e r).trans
      ((add_le_add (Turns.Keys.forge_le (o := .ideal) hx z.2.1 z.2.2.1 z.2.2.2 e r hy b) (by rw [c.error_eq, sub_self])).trans_eq (add_zero _)),
    secure_of go.2.1 step.2.1 fun z _ _ qH M b => c.error_eq ε ▸
      Turns.Keys.on_request .ideal c.ideal x hx y hy E F T N C ε _ qH M z.2.1 z.2.2.1 z.2.2.2 e r (bounded_held b)⟩
theorem lists : Lists := fun c E F T N C blind fit x hx y hy ε e r form n =>
  have step := (Signing.staged c E F T N C blind fit).2.2 form n
  have go := (carries c E F T N C).2.2 form n
  have bound (z : Program.Sized T N C) (qH M) := Turns.Keys.strong form .ideal c.ideal x hx y hy E F T N C ε qH M n z.2.1 z.2.2.1 z.2.2.2 e r
  ⟨secure_of go.1 step.1 fun z _ B qH M b => c.error_eq ε ▸ (bound z qH M).1 _ b (Form.leaves_staged c (leaves_first n) B),
    secure_of go.2 step.2 fun z _ B qH M b => c.error_eq ε ▸ (bound z qH M).2 _ (bounded_held b) (Form.leaves_staged c (leaves_first n) B)⟩
end Graupel.Keygen.Joins.Refused.Proof
