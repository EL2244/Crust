import Common.Threshold.Refused.Proof.Paired
import Refine.MoulinBlock.Refused.Statement
import Refine.MoulinBlock.Proof.Feed
import Refine.MoulinBlock.Proof.GameOnline
import Refine.MoulinBlock.Proof.Bounds
import Refine.MoulinBlock.Main
import Block.Refused.Forms.Proof
import Refine.Feed.Proof.Bearing
/-! # The last steps read only that the key was born -/
noncomputable section
section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold Common.Channels _root_.Moulin moulin_unaided moulin_mpc Finset Classical Function
open _root_.MoulinUnaided (Auth Attempt assemble Accepted)
open Refine.MoulinUnaided (Setup Setting Gives SentVIs Word must KeyingFits Sized)
open Refine.MoulinUnaided.Code (firstMessage seed seedCheck weights rhoOf opened openedCheck accepted conforms batchCheck pickOf)
open _root_.Block Refine.Feed
open MoulinTracked.Signer (Slot row)
open IdealSigner (Oracle)
variable [g : Grade]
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
end Refine.MoulinBlock
end

section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold Common.Channels _root_.Moulin moulin_unaided moulin_mpc Finset Classical Function
open _root_.MoulinUnaided (Auth Attempt assemble Accepted)
open Refine.MoulinUnaided (Setup Setting Gives SentVIs Word must must_eq must_of KeyingFits Sized)
open Refine.MoulinUnaided.Code (firstMessage seed seedCheck weights rhoOf opened openedCheck accepted conforms batchCheck pickOf)
open _root_.Block Refine.Feed
open MoulinTracked.Signer (Slot row)
open IdealSigner (Oracle)
variable [g : Grade]
omit g in
theorem sameGameBorn : Refused.SameGame := fun σ Q C E ok hE =>
  adv_onBoardBorn Q _ _ (Link := fun i => Played.Link i) E (fun _ _ => ⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩)
    (fun _ _ x _ s h => by
      obtain ⟨m, κ⟩ := s; obtain ⟨rfl, h⟩ := h
      refine Played.near_step σ ?_ h ok x
      rcases hE with rfl | ⟨t, rfl⟩
      exacts [fun h => near_fed _ h, fun h => near_fed_fixed t _ h]) C
omit g in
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
theorem bounded_ofBorn {N l} (secure : Block.Refused.Secure N l) : Refused.Bounded N l := fun σ Q C A α n M h a a' few =>
  (sameGameBorn σ Q C _ h.1 (.inl rfl)).1 A ▸ secure Q C _ α n M h.2.1 h.2.2.1 (within h a a' few)
theorem figured_ofBorn {N κ p e} (small : Small) (hN : N ≤ 2 ^ 64) (figure : Block.Refused.InNumbers N κ p e) : Refused.Figured N κ p e :=
  fun σ Q C A n M h r few => by
    have x := small Q n M h.2.2.2.1 r (h.2.1.trans hN) h.2.2.1 few
    have y := figure Q C _ n M r h.2.1 h.2.2.1 (within h (by norm_num) (by norm_num) (by omega)) few
    rw [(sameGameBorn σ Q C _ h.1 (.inl rfl)).1 A]
    exact ⟨y.1.trans (by gcongr), y.2.trans (by gcongr)⟩
theorem wired_ofBorn {N l} (secure : Block.Wire.Refused.Secure N l) : Refused.Wired N l := fun σ f Q C A α n M ok a b w =>
  sameWireBorn σ f Q C A ok ▸ secure f Q C _ α n M a b w
end Refine.MoulinBlock
end

section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold Common.Channels _root_.Moulin moulin_unaided moulin_mpc Finset Classical Function
open _root_.MoulinUnaided (Auth Attempt assemble Accepted)
open Refine.MoulinUnaided (Setup Setting Gives SentVIs Word must must_eq must_of KeyingFits Sized)
open Refine.MoulinUnaided.Code (firstMessage seed seedCheck weights rhoOf opened openedCheck accepted conforms batchCheck pickOf)
open _root_.Block Refine.Feed
open MoulinTracked.Signer (Slot row)
open IdealSigner (Oracle)
variable [g : Grade]
omit g
theorem carriedOnWire_ofBorn (h : Block.Wire.Refused.Lines) : Refused.CarriedOnWire :=
  ⟨⟨@wired_ofBorn ⟨.small⟩ _ _ h.1.1, @wired_ofBorn ⟨.small⟩ _ _ h.1.2⟩, @wired_ofBorn ⟨.large⟩ _ _ h.2.1, @wired_ofBorn ⟨.large⟩ _ _ h.2.2⟩
theorem carried_ofBorn (narrow : Block.LinesBorn) (wide : Block.WideLinesBorn) : Refused.Carried :=
  ⟨⟨@bounded_ofBorn ⟨.small⟩ _ _ narrow.1, @bounded_ofBorn ⟨.small⟩ _ _ narrow.2⟩, @bounded_ofBorn ⟨.large⟩ _ _ wide.1, @bounded_ofBorn ⟨.large⟩ _ _ wide.2⟩
theorem inNumbers_ofBorn (small : Small) (h : Block.Refused.Figure) : Refused.InNumbers :=
  ⟨⟨@figured_ofBorn ⟨.small⟩ _ _ _ _ small (by norm_num) h.1.1, @figured_ofBorn ⟨.small⟩ _ _ _ _ small le_rfl h.1.2⟩,
    @figured_ofBorn ⟨.large⟩ _ _ _ _ small (by norm_num) h.2.1, @figured_ofBorn ⟨.large⟩ _ _ _ _ small le_rfl h.2.2⟩
end Refine.MoulinBlock
end

section
namespace Refine.MoulinBlock
theorem carriedBorn : Refused.Carried := carried_ofBorn Block.secureBorn Block.secure_wideBorn
theorem inNumbersBorn : Refused.InNumbers := inNumbers_ofBorn Block.added_terms Block.in_numbersBorn
theorem carriedOnWireBorn : Refused.CarriedOnWire := carriedOnWire_ofBorn Block.Wire.Main.secure_on_wireBorn
end Refine.MoulinBlock
end

section
namespace Refine.MoulinBlock
theorem same_gamesBorn : Refused.Games := ⟨sameGameBorn, sameWireBorn, returns⟩
theorem bounds_carryBorn : Refused.Bounds := ⟨carriedBorn, inNumbersBorn, carriedOnWireBorn⟩
end Refine.MoulinBlock
end

namespace Refine.MoulinBlock
open Common Common.Threshold Common.Threshold.Refused.Proof
theorem largerBorn : Refused.Larger := ⟨by
  intro g σ Q E C A; unfold codeForgery Refused.codeForgery
  exact (game_paired _ _ (unanswered_paired _ _) _).pr _, fun _ _ _ _ _ _ => (game_paired _ _ (unanswered_paired _ _) _).pr _⟩
end Refine.MoulinBlock
