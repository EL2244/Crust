import MoulinUnaided.Statement.JoinedKeys
import MoulinUnaided.Proof.WireKeys.Top
/-! # Exchanged keys under the joined protocol -/
noncomputable section
namespace MoulinUnaided.Joined
open Classical Common Common.Channels Common.Threshold Moulin MoulinUnaided.WireKeys

theorem keyedSecure (h : WireSecure) (many : Channels.ManyKeys) (pair : PairKeys) : KeyedSecure := by
  intro Q Z C R n f K₀ X _ _ _ κ σ F₀ slot A α k M ok hQ hα inj s g hk hM le A' B D bound
  have a := pair _ K₀ (Octets 32) X _ κ σ (.random IdealSigner.Oracle.law) F₀ (network f slot A)
  rw [many _ _ _ _ _ _ _ _ _ _ (handles_all _ ∅), Fintype.card_fin] at a
  have b : (Env.random IdealSigner.Oracle.law).Pr (idealKeys F₀ (network f slot A)) = _ :=
    ideal_alone (τ := τ) (Γ := suite f) F₀ (board Q Z C R n) _ C _ A inj
  have c : keyedForgery f F₀ slot A ≤ wireForgery f A' + keyTerms f F₀ slot A := by
    have : (wired (board Q Z C R n)).adv (.random IdealSigner.Oracle.law) C (LogGoal.onWire (Γ := suite f) (onLog ((board Q Z C R n).unanswered 4)
      (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _))) A' = wireForgery f A' :=
      congrArg ((wired (board Q Z C R n)).adv _ C · A') (funext₂ fun a g => (via_self _).trans (by
        simp only [Model.unanswered, Model.forged, onLog, valid_eq, new_eq, answered_eq]))
    unfold keyedForgery keyTerms oneKey
    linarith
  have w := h Q Z C R n f A' α k M ok hQ hα ⟨calls_alone (τ := τ) (Γ := suite f) F₀ s fun x => by cases x <;> exact id,
    calls_alone (τ := τ) (Γ := suite f) F₀ g fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id⟩
    (fun w => calls_alone (τ := τ) (Γ := suite f) F₀ hk (fun _ => id) w) (fun w => calls_alone (τ := τ) (Γ := suite f) F₀ hM (fun _ => id) w) le
  exact ⟨c.trans (add_le_add_left w.1 _), c.trans (add_le_add_left w.2 _)⟩
end MoulinUnaided.Joined
