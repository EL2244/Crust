import Common.Threshold.Refused.Proof.Paired
import Refine.MoulinUnaided.Refused.Statement
import Refine.MoulinUnaided.Proof.Feed
import Refine.MoulinUnaided.Proof.GameOnline
import Refine.MoulinUnaided.Main
import MoulinUnaided.Refused.Forms.Proof
import Refine.Feed.Proof.Bearing
/-! # The last steps read only that the key was born -/
noncomputable section
section
namespace Refine.MoulinUnaided
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided Refine.Feed
open IdealSigner (Oracle)
variable {α α' : Type} {Rel : α → α' → Prop} {p : Prog Bytes (fun _ => Out) α}
variable (Q : Caps) {State : Type} (first : ℕ → Machine → State)
  (step : ℕ → ℕ → Command τ ⊕ In → Unit → State → Party ((Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × State))
  {Link : ℕ → Machine → State → Prop}
theorem adv_onBoardBorn (E : Env Oracle Oracle.Answer) (h₀ : ∀ i m, Link i m (first i m))
    (h₁ : ∀ i n x m s, Link i m s → Near E ora (fun y y' => y.1 = y'.1 ∧ Link i y.2 y'.2) (m.step i n x) (step i n x () s))
    (C : Finset ℕ) :
    (∀ A, (capped _ Q).adv E C ((capped _ Q).bearing.unanswered 4) A =
      (model Q).adv E C ((model Q).bearing.unanswered 4) ((Code.onBoard (protocol Q) State first step).relay A)) ∧
    ∀ A, (capped _ Q).adv E C (capped _ Q).delivered A =
      (model Q).adv E C (model Q).delivered ((Code.onBoard (protocol Q) State first step).relay A) := by
  have e : modelWith (Code.onBoard (protocol Q) State first step) (model Q) = capped _ Q := by
    simp only [modelWith, model, capped, started_back]; rfl
  have f := Follows.onBoard (P := protocol Q) (E := E) h₀ fun i n x _ m s e => h₁ i n x m s e
  rw [← e]
  exact ⟨Refine.Feed.unanswered_eqBorn f (fun _ _ k => k) C 4, delivered_eq f (fun _ _ k => k) C⟩
end Refine.MoulinUnaided
end

section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided moulin_unaided moulin_mpc Finset Classical Function
open Refine.Feed
open IdealSigner (Oracle)
theorem sameGameBorn : Refused.SameGame := fun σ Q C E ok hE =>
  adv_onBoardBorn Q _ _ (Link := fun i => Played.Link i) E (fun _ _ => ⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩)
    (fun _ _ x _ s h => by
      obtain ⟨m, κ⟩ := s; obtain ⟨rfl, h⟩ := h
      refine Played.near_step σ ?_ h ok x
      rcases hE with rfl | ⟨g, rfl⟩
      exacts [fun h => near_fed _ h, fun h => near_fed_fixed g _ h]) C
theorem sameWireBorn : Refused.SameWire := fun σ f Q C A ok => by
  have e : modelWith (onWire σ f Q) (wired (model Q)) = capped _ Q := by
    simp only [modelWith, wired, model, capped, started_plain, started_back]
    congr 1
    funext w i n x
    cases x <;> simp
  rw [← e]
  exact Refine.Feed.unanswered_eqBorn (Follows.onWire (P := protocol Q) (Rel := fun i => Played.Link i)
    (fun _ _ => ⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩) fun _ _ x _ _ s h => by
      obtain ⟨m, κ⟩ := s; obtain ⟨rfl, h⟩ := h; exact Played.near_step σ (fun h => near_fed _ h) h ok x) (fun _ _ k => k) C 4 A
theorem carried_ofBorn (secure : MoulinUnaided.Refused.Secure) : Refused.Carried := fun σ Q C A α n M ok names range calls sends few =>
  (sameGameBorn σ Q C _ ok (.inl rfl)).1 A ▸ secure Q C _ α n M ⟨names, range,
    fun _ => (calls_relay (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _).2 _ (calls _),
    fun _ => (calls_relay (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _).2 _ (sends _), few⟩
end Refine.MoulinUnaided
end

section
namespace Refine.MoulinUnaided
theorem same_gameBorn : Refused.SameGame := sameGameBorn
theorem same_wireBorn : Refused.SameWire := sameWireBorn
theorem carriesBorn : Refused.Carried := carried_ofBorn (MoulinUnaided.composesBorn Moulin.IdealSigner.secure_classical)
end Refine.MoulinUnaided
end

namespace Refine.MoulinUnaided
open Common Common.Threshold Common.Threshold.Refused.Proof
theorem largerBorn : Refused.Larger := ⟨by
  intro σ Q E C A; unfold codeForgery Refused.codeForgery
  exact (game_paired _ _ (unanswered_paired _ _) _).pr _, fun _ _ _ _ _ _ => (game_paired _ _ (unanswered_paired _ _) _).pr _⟩
end Refine.MoulinUnaided
