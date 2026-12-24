import Rime.BoundSessions.Witness.SureKeyAll
import Rime.BoundSessions.Witness.Record
open Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live Rime.BoundSessions.Model.Controls Rime.BoundSessions.Control
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
attribute [local irreducible] keyCheck gaussianSample
open Rime.BoundSessions.Recorded
open Rime.Recorded (noted path_noted path_agree)
variable {ρ : Row} {W : World ρ.n} {g : (z : Ora (signer ρ W)) → z.Ans}
theorem ceremony_in_run : CeremonyInRun := by
  intro ρ hρ W w g e p seed l o ho a
  refine (ceremony_at (g := filled g o.2) hρ ⟨w, works_filled a⟩ e p seed (fun i => by rw [filled_identity]; exact l i) o.1
    (path_iff.1 (path_filled (path_iff.2 ho)))).imp (·.1) fun ⟨m, k, h₁, h₂, h₃, h₄⟩ => ⟨m, k, h₁, h₂, ?_, h₄⟩
  rw [h₃, filled_matrix]
theorem works_at {α : Type} {p : X (signer ρ W) α} {o} (w : Serves g) (c : Lifted.OneH.Live.Path g (noted p) o) : WorksAt o.2 := by
  have e := path_noted c
  exact ⟨fun y x m r hx hm hr => w.signs y x m r hx
      (hm.imp id (.imp (fun ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, e _ h⟩) fun ⟨_, _, _, h⟩ => ⟨_, _, _, e _ h⟩))
      (hr.imp id (.imp (fun ⟨_, _, h⟩ => ⟨_, _, e _ h⟩) fun ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, e _ h⟩)),
    fun x r hx hr => w.opens x r (hx.imp id fun ⟨_, _, h⟩ => ⟨_, _, e _ h⟩)
      (hr.imp id (.imp (fun ⟨_, _, h⟩ => ⟨_, _, e _ h⟩) fun ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, e _ h⟩))⟩
/-- A table that gives each piece its key and label, each seed as its identity value, and 0 as each digest to sign, coins
and seed of the KEM. -/
def picked (key : PieceSet (setting ρ W) → Key) (lab : PieceSet (setting ρ W) → Dig) : (z : Ora (signer ρ W)) → z.Ans :=
  blank fun
    | .h (.pieceKey _ _ C) => key C
    | .h (.piece _ C _) => lab C
    | .h (.identity s) => s
    | z => z.law.support_nonempty.some
theorem picked_mem (key lab) (z : Ora (signer ρ W)) : picked key lab z ∈ z.law.support := by
  rcases z with x | _ | _ | _
  · cases x with
    | draw _ _ x => cases x <;> first | exact Set.Nonempty.some_mem _ | exact PMF.mem_support_uniformOfFintype _
    | _ => first | exact Set.Nonempty.some_mem _ | exact PMF.mem_support_uniformOfFintype _
  all_goals exact Set.Nonempty.some_mem _
theorem picked_serves (w : Correct W) (o : WorksAt (T := signer ρ W) []) (key lab) : Serves (picked (W := W) key lab) :=
  ⟨w, fun y x m r hx hm hr => o.signs y x m r hx
      (.inl (hm.elim id fun h => h.elim (fun ⟨_, _, _, _, h⟩ => h.symm) fun ⟨_, _, _, h⟩ => h.symm))
      (.inl (hr.elim id fun h => h.elim (fun ⟨_, _, h⟩ => h.symm) fun ⟨_, _, _, _, h⟩ => h.symm)),
    fun x r hx hr => o.opens x r (.inl (hx.elim id fun ⟨_, _, h⟩ => h.symm))
      (.inl (hr.elim id fun h => h.elim (fun ⟨_, _, h⟩ => h.symm) fun ⟨_, _, _, _, h⟩ => h.symm))⟩
theorem picked_drawn (t : 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) {key lab} {E : PieceSet (setting ρ W) → Pair}
    (h₁ : ∀ C, ρ.dist.draw (W.prf.use (key C) (.piece (lab C))) = some (E C) ∧ (ρ.t < ρ.n ∨ (setting ρ W).redraw (scaled (E C))))
    (h₂ : ∀ i (S : SignerSet (setting ρ W)), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf E i S)) (rs sid) :
    Live.val (picked key lab) (drawn rs sid) ≠ none := by
  have one (C) : Live.val (picked key lab) (do piece (← H (.dealDraw (rs (← need (dealer C))) (.seed C))) sid C) = some (0, E C) := by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    simp only [val_bind, val_need, hj, Option.bind_some, val_H]
    rw [piece, List.finRange_succ]
    simp only [pieceTries, val_bind, val_H, Option.bind_some, val_need]
    refine (congrArg (Option.bind · _) (h₁ C).1).trans ?_
    rw [Option.bind_some, if_pos (h₁ C).2]; rfl
  have e : (fun C => (((pieceSets (setting ρ W)).map fun C => ((0 : Fin 64), E C))[(pieceSets _).idxOf C]?.map (·.2)).getD 0) = E :=
    funext fun C => by rw [map_idx (mem_parts C)]; rfl
  rw [drawn, val_bind, val_mapM _ _ _ (fun C => (0, E C)) fun C _ => one C, Option.bind_some]
  simp only [e, val_bind, val_test, val_pure, if_pos h₂]
  nofun
theorem completes : Completes := by
  intro ρ hρ W w ⟨z, key, lab, E, h₁, h₂⟩
  have t := (by decide +kernel : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) ρ hρ
  have s := picked_serves w z key lab
  refine ⟨picked key lab, picked_mem key lab, fun _ => rfl, fun e p seed l o ho => ⟨works_at s (path_iff.2 ho), ?_⟩⟩
  have c := path_iff.2 ho
  rcases ceremony_at hρ s e p seed l o.1 (path_iff.1 (path_agree c (path_noted c))) with ⟨-, -, rs, sid, a⟩ | ⟨m, -, a, -⟩
  exacts [(picked_drawn t h₁ h₂ rs sid a).elim, ⟨m, a⟩]
/-- Honest key generation for primitives that may fail. -/
theorem inRun : InRun := ⟨ceremony_in_run, completes⟩
end Rime.BoundSessions.Model.Honest
