import MoulinTables.Witness.Two.Engine.Wins
import MoulinTables.Proof.Two.Engine.Draws
import MoulinCores.Proof.Engine.Runs.ToRuns

/-! # The game on the engine in two rounds with a sampler and the masked values can be won -/
noncomputable section
namespace MoulinTables.Two.Run.Passes
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Q Z β : Type} {A : Q → Type} {B : Z → Type}
open MoulinTables.Two.Run.Witness MoulinCores.Witness in
theorem shown_same (ν ν' : Shares → PMF Pair) (N : ℕ) (E : Ports F C C' Q A Z β B) :
    playShown ν N E (fun _ => keyThief F C C' β B) = playShown ν' N E (fun _ => keyThief F C C' β B) := by
  unfold playShown
  congr 3; funext key; congr 1; funext w; congr 1; funext υ; congr 1
  simp only [keyThief, serve_seq, serve_call]
  congr 1; funext r
  obtain ⟨k, s⟩ := r
  cases k with
  | none => rfl
  | some k => simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure]
open MoulinTables.Two.Run.Witness in
/-- **The game of `JoinedOnEngine` can be won** under each sampler, with chance at least 0.66. -/
theorem shown_won (ν : Shares → PMF Pair) (N : ℕ) (X : F.Rules C C') : 0.66 ≤ onMessagesShown ν N X fun _ => keyThief F C C' _ _ := by
  rw [onMessagesShown, shown_same ν (exactNoise p.row.n p.dev · 0), MoulinCores.Run.Swap.pr_same _ (play_unread N _ _), ← onMessages, (bothWon N X).1]
  exact (bothWon N X).2.2

end MoulinTables.Two.Run.Passes
