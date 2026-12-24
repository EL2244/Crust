import Common.Hops.Proof.Eval
import Graupel.Proof.CommitVia
import Graupel.Proof.UpPadSpec
import Graupel.Proof.WeightsSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
open Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Up
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Sign (Engine Top Caps)
open scoped ENNReal
variable {Q σ : Type} {V : Q → Type}

theorem leaves_fixed {α : Type} {g : (x : Q) → V x} {P : α → Prop} {p : Prog Q V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact h
  | draw q k ih => intro b m; obtain ⟨c, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; exact ih c (h c) b m
  | ask x k ih => exact ih _ (h _)
theorem leaves_pure {α : Type} {P : α → Prop} {a} (h : P a) : Leaves P (pure a : Prog Q V α) := h
theorem leaves_any {α β : Type} {P : β → Prop} (p : Prog Q V α) {f : α → Prog Q V β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
  leaves_bind (leaves_true _) fun a _ => h a
end Graupel.Proof.Whole.Wide.Ground
