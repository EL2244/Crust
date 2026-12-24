import Refine.Feed.Proof.Game
import Refine.MoulinBlock.Statement.Game
/-! # The game with blocks on other machines -/
noncomputable section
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

/-- A program on H, and code on the answers that it gets, under the random oracles. -/
theorem near_fed (g₀) {f : (Bytes → Out) → α'} (hf : ∀ H, ∃ a, Gives H p a ∧ Rel a (f H)) :
    Near (.random Oracle.law) ora Rel (p.via fun y => ora (.hash y)) ((fed g₀ p f).via fun y => ora (.hash y)) :=
  Near.fed Oracle.hash Oracle.law g₀ hf
/-- The same under fixed functions g. -/
theorem near_fed_fixed (t : (z : Oracle) → z.Answer) (g₀) {f : (Bytes → Out) → α'} (hf : ∀ H, ∃ a, Gives H p a ∧ Rel a (f H)) :
    Near (.fixed t) ora Rel (p.via fun y => ora (.hash y)) ((fed g₀ p f).via fun y => ora (.hash y)) :=
  Near.fed_fixed Oracle.hash t g₀ hf
/-- Code that reads the hash part of g directly. -/
theorem near_fixed (t : (z : Oracle) → z.Answer) {a : α} {a' : α'} (ha : Gives (fun y => t (.hash y)) p a) (r : Rel a a') :
    Near (.fixed t) ora Rel (p.via fun y => ora (.hash y)) (pure a') := Near.fixed Oracle.hash t ha r

variable (Q : Caps) {State : Type} (first : ℕ → Machine → State)
  (step : ℕ → ℕ → Command τ ⊕ In → Unit → State → Party ((Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × State))
  {Link : ℕ → Machine → State → Prop}
/-- Machines whose steps are near those of the model give each adversary the chance of its relay. -/
theorem adv_onBoard (E : Env Oracle Oracle.Answer) (h₀ : ∀ i m, Link i m (first i m))
    (h₁ : ∀ i n x m s, Link i m s → Near E ora (fun y y' => y.1 = y'.1 ∧ Link i y.2 y'.2) (m.step i n x) (step i n x () s))
    (C : Finset ℕ) :
    (∀ A, (capped _ Q).adv E C ((capped _ Q).unanswered 4) A =
      (model Q).adv E C ((model Q).unanswered 4) ((Code.onBoard (protocol Q) State first step).relay A)) ∧
    ∀ A, (capped _ Q).adv E C (capped _ Q).delivered A =
      (model Q).adv E C (model Q).delivered ((Code.onBoard (protocol Q) State first step).relay A) := by
  have e : modelWith (Code.onBoard (protocol Q) State first step) (model Q) = capped _ Q := by
    simp only [modelWith, model, capped, started_back]; rfl
  have f := Follows.onBoard (P := protocol Q) (E := E) h₀ fun i n x _ m s e => h₁ i n x m s e
  rw [← e]
  exact ⟨unanswered_eq f (fun _ _ k => k) C 4, delivered_eq f (fun _ _ k => k) C⟩
/-- A program of the model that is written over a hash, at the party's oracle, is that program on H alone, renamed. -/
theorem digest_via (pk : PK) (msg : Bytes) :
    digest (fun y => ora (.hash y)) pk msg = (digest call pk msg : Prog Bytes (fun _ => Out) _).via fun y => ora (.hash y) := by
  simp only [digest, via_bind, via_call, via_pure]
theorem openV_via (a : Attempt) (first : Bool) (ρ d A mu W') : a.openV first (fun y => ora (.hash y)) ρ d A mu W' =
    (a.openV first call ρ d A mu W' : Prog Bytes (fun _ => Out) _).via fun y => ora (.hash y) := by
  simp only [Attempt.openV, pick, via_bind, via_call, via_pure, via_map, via_each]
theorem pick_via (A mu w) : pick (fun y => ora (.hash y)) A mu w =
    (pick call A mu w : Prog Bytes (fun _ => Out) _).via fun y => ora (.hash y) := by
  simp only [pick, via_bind, via_call, via_pure, via_map, via_each]
theorem assemble_via (pk msg p W' pub y Z) : assemble (fun y => ora (.hash y)) pk msg p W' pub y Z =
    (assemble call pk msg p W' pub y Z : Prog Bytes (fun _ => Out) _).via fun y => ora (.hash y) := by
  simp only [assemble, accepts, verify, recompute, digest, via_bind, via_call, via_pure]
end Refine.MoulinBlock
