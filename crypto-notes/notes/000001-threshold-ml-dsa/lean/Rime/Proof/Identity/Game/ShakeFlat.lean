import Rime.Proof.Identity.Game.ShakePlan
import Rime.Proof.Shake.GroundFlat
open Common.Hop Rime.Keygen Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Shake.Swing
variable {ρ : Row} {σ α VK Z : Type} {V : Z → Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
theorem chain_by {W : World ρ.n} (C : Whole.Coding (signer ρ W)) (use : Bool)
    (g : (c : Shell.Sg (setting ρ W) ⊕ (chain C use).Z) → Prog Z V (Two (Signing W.identity (HonestParty (setting ρ W))) (chain C use).V c))
    (y : Model.Move ρ W) (s : (chain C use).σ) :
    ((chain C use).host (.inr y) s).via g = flatBy C.L (shift (shift (shift (shift g)))) y s := by
  refine (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans (Grounding.Each.serve ?_ (Grounding.sent_relay y s.1) _)))
  rintro _ t ⟨y, rfl⟩
  refine (via_right ..).trans ((via_forward _ _ _ _ _ _ _ rfl).trans ?_)
  refine (congrArg _ ((via_forward _ _ _ _ _ _ _ rfl).trans (congrArg _ (via_forward _ _ _ _ _ y.call
    (fun r => (r, kept y r t.2.2.1)) (by cases y <;> rfl))))).trans ?_
  exact (congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..)
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool)
theorem shifted_at (m : ℕ) : shift (shift (shift (shift fun c => (routed C use m c).via (ground C)))) = readingAt C m := by
  funext c
  rcases c with c | z
  · exact (congrFun (shifted C use) (.inl c)).trans (_root_.Rime.Keygen.via_call (reading C) (.inl c)).symm
  · refine (Swing.via_via ..).trans (Eq.trans (congrArg (Prog.via · _) (funext fun z => ?_)) (Swing.via_via ..).symm)
    exact (congrFun (shifted C use) (.inr z)).trans (_root_.Rime.Keygen.via_call (reading C) (.inr z)).symm
theorem moving_flat (y) (s : (chain C use).σ) : moving C use y s = flatBy C.L (readingAt C (runOf C use y s)) y s :=
  (Swing.via_via ..).trans ((chain_by C use _ y s).trans (congrArg (flatBy C.L · y s) (shifted_at C use _)))
end Rime.Shake.Identity
