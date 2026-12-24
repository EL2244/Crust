import MoulinMajority.Adaptive.Counted.Proof.Code.GameZero
import MoulinMajority.Adaptive.Counted.Proof.Code.SafeBase
import MoulinMajority.Adaptive.Counted.Proof.TablesBase
/-! # What a party holds on given streams and dithers -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} (k : Kit G)

theorem holds : Holds k :=
  ⟨_, fun E β π _ D j S d w ⟨T, e, i⟩ u hs ⟨h₀, h₁, h₂⟩ p => by
    have := hs.readFallen; have := hs.readCrew; have := hs.readSaid; have : Among d.task i := ⟨p⟩
    have : Var u T (atSeats d.task (atSeats d.task arc)) .fst 1 := ⟨fun _ => ⟨_, _, rfl, h₀, le_rfl⟩⟩
    have : Var u e (atSeats d.task fun y => diths (nth y)) (.comp .fst .snd) 3 := ⟨fun _ => ⟨_, _, rfl, h₁.1, le_rfl⟩⟩
    have : Var u i seat (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, h₂, le_rfl⟩⟩
    refine' ((Ev.want (e := S.own i) (r := holding d.task)).keep fun o q => (ev_three (evCells (s := 2 ^ 36 + 1) (r := arcs)
      (f := (Patch.holds D S d T e i).streams) ((Ev.want (e := seats d.task) (r := many seat 256)).among fun _ => id) fun a _ => ?a)
      (⟨_, _, rfl, q.2.1, le_rfl⟩ : Ev E (pair (pair w u) o) _ (handedAt d.task) (.comp (.comp .fst .snd) .snd) 5)
      (Safe.evIte (P := i ∈ d.task.rounders ∧ ¬ d.task.attempts = 0) (x := nth (e i)) (y := 0) (r := diths) Ev.wantCode
        (fun _ => (Ev.want (e := e i) (r := fun y => diths (nth y))).as fun _ => id) fun _ => diths0_made.spec E _)).as ?b).le ?c
    case a =>
      have : Var o (S.own i).1.named (atSeats d.task (maybe arcs)) .fst 1 := ⟨fun _ => ⟨_, _, rfl, q.1, le_rfl⟩⟩
      exact Ev.caseOption (fun y : Option (PairStreams × PairStreams) => y.getD _) (Ev.want (e := (S.own i).1.named a.a))
        (Safe.evIte ((Ev.wantCode (e := a.a ∈ D)).test (by rw [mem_fallen])) (fun _ => Ev.blank) fun _ =>
          ((Ev.want (e := T i a.a) (r := arc)).two (Ev.want (e := T a.a i) (r := arc))).as (by
            rintro _ ⟨_, _, rfl, g, g'⟩; exact ⟨⟨g, g'⟩, by have := g.2; have := g'.2; simp only [Val.size]; omega⟩)) fun y => ev_snd y.ok
    case b => rintro _ ⟨_, _, _, rfl, g, g', g''⟩; exact ⟨_, _, _, rfl, g.1, g', g''⟩
    case c => exact Lin.le π (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code
