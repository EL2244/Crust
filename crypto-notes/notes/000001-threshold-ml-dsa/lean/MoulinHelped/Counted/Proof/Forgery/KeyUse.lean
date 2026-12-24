import MoulinHelped.Counted.Proof.Forgery.KeyRead
import MoulinHelped.Counted.Proof.Programs.KeyCoin
import MoulinHelped.Counted.Proof.Programs.KeyDraw
open Cost Moulin.Proof.Box MoulinMajority.Reduction
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Forgery.Lattice
open Classical Finset Shared.Games Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinHelped.Counted.Programs MoulinHelped.Counted.Programs.Box MoulinHelped.Counted.Programs.Key
open Cost.Data (code)
open Moulin.Proof.Box (Stage Caps)
open Shared.Gauss.Numbers (coin gaussAt)
variable {Q α : Type} {E : Library} {δ : ENNReal} {c c' ct ch : Code} {b m m' n B f : ℕ} {j : At}

abbrev scene (j : At) : _root_.Cost.Rep Scene := _root_.Cost.both row (_root_.Cost.both pkey (_root_.Cost.both vecQ (_root_.Cost.both keyTries (pre j))))
abbrev result (j : At) (r : _root_.Cost.Rep α) : _root_.Cost.Rep (Option (α × Attempts × Cover)) := maybe (_root_.Cost.both r (_root_.Cost.both keyTries (post j)))
variable (C : Box.Caps)
abbrev Acts {X : Type} (r : _root_.Cost.Rep X) (u : X → MoulinMajority.IdealSigner.Use) (b π : ℕ) (n : ℕ → ℕ) (c : Code) (E : Library) (δ : ENNReal) : Prop :=
  ∀ f j (y : Scene × X) w, _root_.Cost.both (scene j) r y w → _root_.Cost.Ex E δ (hashPort (b + 2 ^ 14) f) w
    (MoulinMajority.Reduction.simulate C y.1.1 y.1.2.1 y.1.2.2.1 (u y.2) (y.1.2.2.2.1, y.1.2.2.2.2)) (result j (useValue (u y.2))) c (n f)

theorem block_key : Made (2 ^ 16) fun c => ∀ [Capped C] (E : Library) [Dice E] [Flips E] δ b π,
    Acts C (_root_.Cost.both (sized 320) (table offset)) (fun x => .block x.1 x.2) b π (fun _ => 2 ^ 43) c E δ := by
  apply Exists.intro; refine ⟨fun E _ _ δ b π f j y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [MoulinMajority.Reduction.simulate, useValue]
    exact (Ex.when (inferInstance : Ev E w (y.1.2.2.2.1.blocks.lookup y.2.1 = none ∧ y.1.2.2.2.1.blocks.length < cap C.blocks) _ _ _)
      (fun p => have := Fact.mk p.1; have := Fact.mk (p.2.trans_le Capped.blocks); Ex.into inferInstance) refuse).mono
      (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem next2_key : Made (2 ^ 12) fun c => ∀ (E : Library) [Dice E] δ b π,
    Acts C (_root_.Cost.both (sized 320) (_root_.Cost.both (sized 4) chal)) (fun x => .test x.1 x.2.1 x.2.2) b π (fun _ => 2 ^ 13) c E δ := by
  apply Exists.intro; refine ⟨fun E _ δ b π f j y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [next2_eq, useValue]
    exact (Ex.into inferInstance).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem next3_key : Made (2 ^ 18) fun c => ∀ (E : Library) [Dice E] δ [Gap δ] b π,
    Acts C (_root_.Cost.both (sized 320) (sized 4)) (fun x => .release x.1 x.2) b π (fun _ => 2 ^ 24) c E δ := by
  apply Exists.intro; refine ⟨fun E _ δ _ b π f j y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [next3_eq, useValue]
    exact (Ex.into inferInstance).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Forgery.Lattice
