import Refine.MoulinUnaided.Strict.Proof.Wired
import Refine.MoulinUnaided.Strict.Proof.Joint
import Refine.MoulinUnaided.Strict.Statement
/-! # The game of any set-up is the game of the lenient one -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey (Tools closed)
open EngineWire (Limits)
open JoinedWhole (Want)
open IdealSigner (Oracle)
open Refine.Feed
open Refine.MoulinUnaided.Active (machines)

theorem machines_same (S : Setup) {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {X α : Type} {RX : X → Type}
    (M) (win : LogGoal (heard Q T L n) α) (A : Beside (heard Q T L n) T.suite RX α)
    (brief : ∀ w, Never (marked fun x => Brief (x.map id (·.1))) (A w)) :
    Near (Q := (Ora (Z.setup C R) ⊕ X) ⊕ Point (τ := τ) T.suite) (R := Two (Two (Ora.Ans _) RX) fun _ => T.suite.Stream) (.random Oracle.law) (fun z => .ask (.inl (.inl (.inl z))) .ret) Eq
      ((machines S Q T L n).readGame (modelWith _ M) C win A) ((machines (mild S) Q T L n).readGame (modelWith _ M) C win A) :=
  readGame_same (P := heard Q T L n) (Γ := T.suite) (St := (machines S Q T L n).State) (first := (machines S Q T L n).first)
    (f := (machines S Q T L n).step) (f' := (machines (mild S) Q T L n).step) (W := fun z => Whole z.1)
    (I := fun i s z => Sound i (taken z.1) s.1.1) M (fun z => .ask (.inl z) .ret) C win A brief
    (Same.bind (Same.free _) fun _ _ _ => .ret ⟨⟨fun _ h => (nomatch h), fun _ _ h => nomatch h⟩, fun _ =>
      ⟨fun _ _ => Active.default_fits, fun _ h => absurd rfl h, fun _ => trivial, fun _ _ _ h => nomatch h⟩⟩)
    (fun i k x b bad r s z w h => (served_same S i k x b bad r s z w h).mono fun _ _ e => ⟨e.1, e.2.1, fun _ _ h => h.grow e.2.2⟩)
    fun d x bad z w => (net_sure bad d x z w).mono fun _ _ e => ⟨e.1, fun _ _ h => h.grow (outer_grows e.2)⟩
section
variable (S : Setup) {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α)
theorem game_near (ok : Slices A) :
    Near (.random Oracle.law) (fun z => .ask (.inl (.inl z)) .ret) Eq (Active.game S win A) (Active.game (mild S) win A) := by
  unfold Active.game
  rw [← Active.rules S, ← Active.rules (mild S)]
  refine (machines_same S _ _ _ fun w => Never.via ⟨ok w⟩ ?_).via _ fun _ => rfl
  rintro ((z | ⟨i, k, x⟩ | i | ⟨d, x⟩) | y) hx
  · exact .ask rfl fun _ => .pure _
  · refine .ask (decide_eq_false (not_not.2 ?_)) fun _ => .pure _
    rcases x with (_ | _ | r | r | _) | _ <;> first | trivial | exact not_lt.1 (of_decide_eq_false hx)
  · exact .pure _
  · exact .ask rfl fun _ => .pure _
  · exact .ask rfl fun _ => .pure _
theorem model_near (ok : S.lenient) :
    Near (.random Oracle.law) (fun z => .ask (.inl (.inl z)) .ret) Eq (_root_.MoulinUnaided.Active.game win A) (Active.game S win A) := by
  unfold Active.game _root_.MoulinUnaided.Active.game
  rw [← Active.rules]
  exact (readGame_near (E := .random Oracle.law) (Rel := Active.Rel) (fun z => .ask (.inl z) .ret) (Active.step_near S Q T L n ok)
    (fun _ _ => ⟨⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩, rfl⟩) (board Q T L n) C (logged win) (upward A)).via _ fun _ => rfl
end
theorem sameGame : SameGame := fun S Q Z C R T L n α K₀ X κ σ _ _ _ party F₀ Ψ win A ok => by
  rw [← Active.sameGame (mild S) Q Z C R T L n α K₀ X κ σ party F₀ Ψ win A rfl]
  have one := game_near S win A ok
  have two : Near (.random Oracle.law) (fun z => .ask (.inl (.inl z)) .ret) Eq (Crossed.gated party (Active.game S win A))
      (Crossed.gated party (Active.game (mild S) win A)) :=
    (one.serve (Crossed.gate party) (ora' := fun z => .ask (.inl (.inl z)) .ret) (fun _ _ => rfl) _).bind fun _ _ e => .pure (by dsimp only; rw [e.1, e.2])
  exact Near.pr (Near.right _ fun ⟨keys, cap⟩ => two.via _ fun _ => rfl)
theorem carried : Carried := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w q d b S a ok h₁ h₂ h₃ h₄ h₅ => by
  unfold Active.forgery; rw [sameGame S Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ A ok]
  exact Refused.Active.active_secure Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w q d b a h₁ h₂ h₃ h₄ h₅
theorem figured : Figured := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w q d b S ε ε' ok h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => by
  unfold Active.forgery; rw [sameGame S Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ A ok]
  exact (Refused.Active.active_numbers Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w q d b ε ε' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉).2
end Refine.MoulinUnaided.Strict
