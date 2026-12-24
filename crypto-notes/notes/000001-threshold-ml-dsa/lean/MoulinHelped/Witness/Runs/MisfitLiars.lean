import MoulinHelped.Witness.Runs.CorruptQuad
import MoulinHelped.Witness.Runs.LiarsChance
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)

theorem calls_moves_zero {G : Setup} (o : Move G → Bool) (ho : ∀ x, o x = false) :
    ∀ xs : List (Move G), Law.Calls o (moves xs) 0
  | [] => trivial
  | x :: xs => by
    show (o x).toNat ≤ 0 ∧ ∀ r, Law.Calls o (moves xs) (0 - (o x).toNat)
    rw [ho x]; exact ⟨le_rfl, fun _ => calls_moves_zero o ho xs⟩

def misAct (key : KeyInfo) : CorruptReply quad := ⟨fun _ => .disclosed 0 0, fun _ => ∅, ∅, 0, key, 4, none, false, textSearch, ∅, false, 0, 0⟩

def misLiars (xs : List (Move quad)) (key : KeyInfo) : Cheaters quad where
  σ := Bool
  first := false
  act x s := if s = false ∧ x.1.prep = [] ∧ x.1.online = [] then moves xs >>= fun _ => pure (misAct key, true)
    else pure (misAct key, true)
  apart x s := by
    split
    · rename_i h
      have ho : ∀ z, decide (x.1.Holds z) = false := by
        intro z; rw [decide_eq_false_iff_not]; intro hz
        unfold CoordRuns.Holds at hz; split at hz <;> simp_all
      exact (Law.calls_bind.2 (Law.calls_iff.1 (calls_moves_zero _ ho xs) |>.imp fun _ _ _ => trivial))
    · trivial

def MisfitWalk : Prop := ∃ (g : Oracles) (xs : List (Move quad)) (key : KeyInfo) (a : RunSummary quad) (z' : GameState quad),
  (∀ z, g z ∈ (Ora.law z).support) ∧
  Walk g ((((misLiars xs key).withCoordinator 1) ()).serve (host (mode realHooks fun _ _ _ => pure 0)) GameState.init) (a, z') ∧
  (∃ x ∈ a.2.2.1, x.2.blamed ≠ [] ∧ x.2.silent = [] ∧ x.2.disputes = [] ∧ ∀ i ∈ x.2.blamed, i ∈ quad.corrupt) ∧
  ∃ j, (j, a.1) ∈ z'.2.reports

theorem misfit_of (h : MisfitWalk) : Misfit := by
  obtain ⟨g, xs, key, a, z', hg, hW, hbad, hrep⟩ := h
  refine ⟨quad, misLiars xs key, 1, quad_ok, ?_⟩
  unfold odds
  refine chance_pos_walk _ _ g hg hW ?_
  convert Walk.pure (O := g) true using 2
  simp only [decide_eq_true_eq]
  exact ⟨hbad, hrep⟩
end MoulinHelped.Witness
