import MoulinCores.Witness.Engine.Runs.Won
import MoulinCores.Main

/-! # The game with a sampler and the opened values can be won -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame MoulinCores.Witness
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Q Z β : Type} {A : Q → Type} {B : Z → Type}

theorem shown_same (ν ν' : Vec 5 Short → PMF Pair) (N : Counts) (E : Ports F C C' Q A Z β B) :
    playShown ν N E (fun _ => keyThief F β B) = playShown ν' N E (fun _ => keyThief F β B) := by
  unfold playShown
  congr 3; funext key; congr 1; funext w; congr 1
  simp only [keyThief, askOn, serve_seq, serve_call]
  congr 1; funext r
  obtain ⟨k, s⟩ := r
  cases k with
  | none => rfl
  | some k => simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure]
/-- **Control.** A forger with no bound on its work wins this game too. -/
theorem shown_won (ν : Vec 5 Short → PMF Pair) (N : Counts) (X : F.Rules C C') : 0.6 ≤ onMessagesShown ν N X fun _ => keyThief F _ _ := by
  rw [onMessagesShown, shown_same ν (p.noise · 0), ← onMessagesShown, (Main.joinedOnEngine p F C C' X N).1]
  exact (bothWon N X).1

end MoulinCores.Run.Honest
