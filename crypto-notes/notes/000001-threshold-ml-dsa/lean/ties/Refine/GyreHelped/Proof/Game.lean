import Refine.GyreHelped.Proof.GameEnd
import GyreHelped.Main
/-! # The game on the code -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

theorem after {α β γ δ : Type} {Rel : γ → δ → Prop} (p : Pg α) (g : α → β) {f : α → Pg γ} {f' : β → Pg δ}
    (h : ∀ a, Sim Rel (f a) (f' (g a))) : Sim Rel (p >>= f) ((p >>= fun a => pure (g a)) >>= f') := by
  rw [LawfulMonad.bind_assoc]
  exact Sim.same p h

theorem carries [Wide] : Carries := by
  intro O P₀ B
  refine ⟨Sim.pr ?_, fun n Q hB ⟨pk, C, pair, x⟩ held => ⟨?_, ?_⟩⟩
  rotate_left
  · exact Prog.Calls.bind_le (Prog.Calls.serve (fun x s => (shim_calls O { P₀ with a := pk.1, t := pk.2 } C x s).1) (hB x held).1 _)
      (fun _ => .pure _ 0) (by omega)
  · exact Prog.Calls.bind_le (Prog.Calls.serve (fun x s => (shim_calls O { P₀ with a := pk.1, t := pk.2 } C x s).2) (hB x held).2 _)
      (fun _ => .pure _ 0) (by omega)
  refine Sim.same W.matrix fun a => Sim.same (sample Stock.key) fun s => ?_
  refine after (B.first (a, image a.2 s)) (fun r => (r.1, (a, image a.2 s), r.1.1, r.2.1, r.2.2)) ?_
  rintro ⟨⟨C, named⟩, pair, x⟩
  dsimp only
  by_cases c : P₀.T ≤ C.card
  · rw [if_pos c, if_pos c]; exact .pure id
  rw [if_neg c, if_neg c]
  refine Sim.same _ fun K₀ => Sim.same _ fun c1 => Sim.same _ fun cσ => ?_
  split
  · exact .of_forall _ fun _ => False.elim
  · rename_i p hp e
    obtain ⟨f, e', -⟩ := some?_exists (exists_signers { P₀ with a := a, t := image a.2 s } _ _ pair)
    cases e'.symm.trans e
  · rename_i p f hp hf
    have hp := some?_spec hp
    have hf := some?_spec hf
    exact played O hp (s := s) rfl C _ _ pair hf _

theorem unforgeable [Wide] : Unforgeable := by
  intro O P₀ B n Q L hB hL
  have := layerUnforgeable65' H expand lock P₀.N P₀.T n Q L (toLayer O P₀ B) ((carries O P₀ B).2 n Q hB)
    (by have := P₀.signers; unfold q; omega) hL
  have c : ((@Fintype.card lock.F lock.fin : ℕ) : ℝ) = (q : ℝ) ^ 11 := (congrArg Nat.cast card_F11).trans (Nat.cast_pow _ _)
  rw [c] at this
  exact (carries O P₀ B).1.trans this
end Refine.GyreHelped
