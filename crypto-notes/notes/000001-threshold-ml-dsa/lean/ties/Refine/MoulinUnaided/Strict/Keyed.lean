import Refine.MoulinUnaided.Strict.Proof.Game
import MoulinUnaided.Refused.Keyed.Main
/-! # The code behind the screen, where no missing key voids a win -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey (Tools)
open IdealSigner (Oracle)
open Refine.Feed

/-- **The game of MoulinUnaided/Refused/Keyed on the code has the value of the model's**, in each set-up and for each goal. So its figure at 2^190 calls bounds the
forgeries against the code that neither commands nor missing keys void. -/
def Unvoided : Prop := ∀ (S : Setup) Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ (Ψ : MadeKeys.Storing T) win (A : Player Q T L n κ σ X α), Slices A →
  (Env.random Oracle.law).Pr (Crossed.unvoided (π := plan T) party F₀ Ψ.prf (_root_.MoulinUnaided.Active.flat T)
    (Refine.MoulinUnaided.Active.game S win (Keyed.screened party A))) = Keyed.chance party F₀ Ψ win A

theorem Never.serve {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {p : Prog Q R α}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : Never c p) (hh : ∀ x s, c x = false → Never c' (h x s)) (s) : Never c' (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact .pure _
  | draw _ _ ih => exact ⟨fun b => (ih b ⟨e.1 b⟩ s).1⟩
  | ask x _ ih => exact (hh x s e.of_ask.1).bind fun r => ih r.1 (e.of_ask.2 r.1) r.2
theorem unvoided : Unvoided := fun S Q Z C R T L n α K₀ X κ σ _ _ _ party F₀ Ψ win A ok => by
  have slices : Slices (Keyed.screened party A) := fun w => Never.calls <| Never.map _ <| Never.serve ⟨ok w⟩ (fun y s hy => by
    unfold Keyed.screen
    split <;> first | exact .ask hy fun _ => .pure _ | (split_ifs <;> first | exact .pure _ | exact .ask hy fun _ => .pure _)) _
  have one := (model_near (mild S) win (Keyed.screened party A) rfl)
  have two := game_near S win (Keyed.screened party A) slices
  have tail {D D' : Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) OneKey.Stream}
      (e : Near (.random Oracle.law) (fun z => .ask (.inl (.inl z)) .ret) Eq D D') :
      (Env.random Oracle.law).Pr (Crossed.unvoided (π := plan T) party F₀ Ψ.prf (_root_.MoulinUnaided.Active.flat T) D) =
        (Env.random Oracle.law).Pr (Crossed.unvoided (π := plan T) party F₀ Ψ.prf (_root_.MoulinUnaided.Active.flat T) D') := by
    have g : Near (.random Oracle.law) (fun z => .ask (.inl (.inl z)) .ret) Eq (Prod.fst <$> D.serve (Crossed.gate party) (fun _ => none, False))
        (Prod.fst <$> D'.serve (Crossed.gate party) (fun _ => none, False)) :=
      (e.serve (Crossed.gate party) (ora' := fun z => .ask (.inl (.inl z)) .ret) (fun _ _ => rfl) _).bind fun _ _ e => .pure e.1
    exact Near.pr (Near.right _ fun ⟨keys, cap⟩ => g.via _ fun _ => rfl)
  exact (tail two).trans (tail one).symm
end Refine.MoulinUnaided.Strict
