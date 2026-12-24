import Graupel.Keygen.Links.Witness.Claims
import Graupel.Keygen.Links.Witness.ServedSpec
/-! # A party that has stored takes steps of signing, proved -/
noncomputable section
namespace Graupel.Keygen.Links.Relay
open Classical Finset Function Common Common.Threshold Whole
open Graupel.Control (Sure sure_bind sure_map sure_skip chance_zero allows_short)
open _root_.Graupel.Keygen.Links.Control

theorem Store.runs_oracles {Λ : Tools} {K : Store Λ} {w α} {p : Prog Oracle Oracle.Ans α} {P} (h : Sure (fun z => K.shown (.inl z)) p P) :
    K.Runs (onOracles Λ p) w fun a _ => P a := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem first_step {T N} {E : Evaluator} {F : Primitives E} {g i n x} {c : Config (scheme F T N)} (none : c.log.events = []) :
    Sure g ((model F T N).answer (.step i n x) c) fun r => ∃ y ∈ r.1, r.2.log.events = [.step i n x y.1 y.2] := by
  rw [Model.answer, if_pos ⟨by simp [Log.Corrupt, none], allows_short (by rw [none]; exact Nat.two_pow_pos 40) .., fun _ _ ⟨_, _, m⟩ => by simp [none] at m⟩]
  exact sure_skip fun _ => sure_skip fun _ => ⟨_, rfl, by simp [Log.add, none]⟩
theorem _root_.Graupel.Keygen.Links.Control.served : Control.Served := fun Λ T N E F two room most i n x inside => by
  refine ⟨?_, chance_zero _ fun g d _ => sure_map.2 (sure_bind.2 (sure_map.2 ?_))⟩
  swap
  · dsimp only [front]
    rw [if_neg (show ¬ (Seat.blank (Λ := Λ) i).round = 32 by simp [Seat.blank])]
    exact Bool.false_ne_true
  rw [← cutting_none]
  refine trial_ge fun y _ g e good => ?_
  have h := y.tied (by omega) room most e (fun _ => False) True
  refine (plays_good y h le_rfl good).bind fun _ ⟨b, ⟨s, c, l⟩, w⟩ hu => ?_
  have none : c.log.events = [] := hu.2.1.trans (by simp [Walk.log, firstConfig]; rfl)
  refine sure_bind.2 (sure_map.2 (show Store.Runs _ (front Λ T N ∅ (fun _ => True) F (.inl (.step i n x)) (s, c, l)) w
    (fun r _ => ∃ y ∈ r.1, r.2.2.1.log.events = [.step i n x y.1 y.2]) from
    Store.runs_pos (congrArg Seat.round (hu.2.2 i inside).1) (Store.runs_map (Store.runs_oracles (first_step none)))))
end Graupel.Keygen.Links.Relay
