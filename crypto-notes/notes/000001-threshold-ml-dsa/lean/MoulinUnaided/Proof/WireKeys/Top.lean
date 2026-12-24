import MoulinUnaided.Proof.WireKeys.Alone
import MoulinUnaided.Proof.WireKeys.Handles
import MoulinUnaided.Proof.Wire
import Common.Channels.Proof.Goals
/-! # The claims on keys -/
noncomputable section
namespace MoulinUnaided.WireKeys
open Classical Common Common.Channels Common.Threshold Moulin

theorem handles_all {O H X Y : Type} {RO : O → Type} [Fintype H] (D : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop) (s) :
    Handles (Fintype.card H) D s := by
  induction D generalizing s with
  | ret => trivial
  | draw d k ih => exact fun c => ih c s
  | ask x k ih => cases x; exacts [fun r => ih r s, ⟨Finset.card_le_univ _, fun r => ih r _⟩]
theorem oneKey_of (h : OnWire) (many : ManyKeys) : WireOneKey := fun f Q C A n ⟨le, a, b⟩ => by
  have k := handles_open (b := 2) (fun _ _ x _ _ => acts_step x) (model Q) C
    (onLog ((model Q).unanswered 4) (fun _ => .init, (.empty, 0), .init _)) (A := A) (n := n) fun w => (a w).of_le fun x => by cases x <;> exact id
  have := h f Q C A ⟨fun w => (a w).mono le, b⟩
  unfold wireCost at this
  have e : prfMany (.random IdealSigner.Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) =
      oneKey _ f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) (1280 * n) := many _ _ _ _ _ _ _ _ _ _ k
  rw [e] at this
  exact this
theorem exchanged_of (h : WireOneKey) (many : ManyKeys) (pair : PairKeys) : WireExchanged := by
  intro f Q C K₀ X _ _ _ κ σ F₀ slot A inj B
  have a := pair _ K₀ (Octets 32) X _ κ σ (.random IdealSigner.Oracle.law) F₀ (network f Q C slot A)
  rw [many _ _ _ _ _ _ _ _ _ _ (handles_all _ ∅), Fintype.card_fin] at a
  have b : (Env.random IdealSigner.Oracle.law).Pr (idealKeys F₀ (network f Q C slot A)) = _ := ideal_alone (τ := τ) (Γ := suite f) F₀ (model Q) _ C _ A inj
  have c : keyedForgery f Q C F₀ slot A ≤ wireForgery f Q C B + keyTerms f Q C F₀ slot A := by
    have : (wired (model Q)).adv (.random IdealSigner.Oracle.law) C (LogGoal.onWire (Γ := suite f)
      (onLog ((model Q).unanswered 4) (fun _ => .init, (.empty, 0), .init _))) B = wireForgery f Q C B :=
      congrArg ((wired (model Q)).adv _ C · B) (funext₂ fun a g => (via_self _).trans (by
        simp only [Model.unanswered, Model.forged, onLog, valid_eq, new_eq, answered_eq]))
    unfold keyedForgery keyTerms oneKey
    linarith
  refine ⟨c, fun n le s g => ?_⟩
  have st : Steps f Q B n := ⟨le, calls_alone F₀ s fun x => by cases x <;> exact id,
    calls_alone F₀ g fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id⟩
  exact ⟨st, by linarith [h f Q C B n st]⟩
end MoulinUnaided.WireKeys
