import MoulinUnaided.Carries.Proof.Model.Network
import MoulinUnaided.Carries.Statement.Solvers
import MoulinUnaided.Proof.Joined.Board
/-! # The protocol over the board, played in the game of `Joined` -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Crs World Tossed Top)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} (s : Crs (Z.setup C R))
/-- The real game of `Joined` as a host. -/
def realC (n : ℕ) (y : Engine.Move (rest Q Z C R).face) (t : Under Q Z C R) : Prog Oracle Oracle.Answer (y.Reply × Under Q Z C R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answerC (rules n) s (Engine.realC (rules n) s) y t.1)).serve (after Q Z C R).around t.2
theorem below_realC (x) (t : Under Q Z C R) : (below Q Z C R x).serve (realC s n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate Q t.2.1.2 (model Q).answer x t.2.1.1 := by
  rw [below, serve_call, realC, Engine.answerC_base, Engine.answer, if_pos (show (rest Q Z C R).face.outer (Sum.inl x) from rfl)]
  show _ <$> (((rest Q Z C R).functionality layout (.inl x) t.2).bind _) = _
  simp only [Engine.Rest.functionality]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
variable (B : Adversary (joined Q Z C R n).onBoard (Forgery τ))
omit s
theorem chance_realC {G : Engine.Setup} {F : Engine.Face G} {α : Type} (K : Engine.After F α) (ρ) (A) (p : Prog K.Z K.V Bool)
    (h : Prog.Same ((K.realC ρ).play A) p) : (K.realC ρ).chance A = (lazy K.ν p (fun _ => none) true).toReal :=
  Hop.chance_law (K.realC ρ) A (h.lazy_eq (K.realC ρ).ν fun _ => none)
end MoulinUnaided.Joined
