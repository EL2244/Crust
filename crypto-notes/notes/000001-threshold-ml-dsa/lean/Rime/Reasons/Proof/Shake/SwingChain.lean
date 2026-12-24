import Rime.Proof.Shake.SwingChain
import Rime.Reasons.Proof.Shake.Plan
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Swing
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool)
namespace Shown
def lowHost (c : (Whole.Hash ⊕ Send ρ (marked W₀ lab σ)) ⊕ _root_.Empty) (s : Rest ρ (marked W₀ lab σ)) :
    Prog Ground (GroundAns C) (Two (Lower ρ (marked W₀ lab σ) (bytes C true).Rep) Nothing c × Rest ρ (marked W₀ lab σ)) :=
  Shown.grounded C use ((rest C use).inner Nothing c s)
theorem shifted : shift (shift (shift (shift fun c => (Shown.route C use c).via (ground C)))) = reading C := by
  funext c
  rcases c with ⟨j, y, r⟩ | z | c
  · exact congrArg (Prog.via (ground C)) (rfl : Shown.route C use (.inl (j, y, r)) = .ret (some ((y, r), none)))
  · have e : Shown.route C use (.inr (.inr (.inr (.inr (.inr (.inl z)))))) = pull C z := by generalize h : pull C z = u; unfold Shown.route; exact h
    simp only [shift, reading]; exact congrArg _ e
  · exact congrArg (Prog.via (ground C)) (rfl : Shown.route C use (.inr (.inr (.inr (.inr (.inr (.inr c)))))) = .ask (.inr (.inr c)) .ret)
theorem lowHost_send (y : Send ρ (marked W₀ lab σ)) (s) : lowHost C use (.inl (.inr y)) s = step C y s := by
  refine (via_via ..).trans ((via_right ..).trans ((via_forward _ _ _ _ _ _ _ rfl).trans ?_))
  refine (congrArg _ ((via_forward _ _ _ _ _ _ _ rfl).trans (congrArg _ (via_forward _ _ _ _ _ y.call
    (fun r => (r, kept y r s.2.2.1)) (by cases y <;> rfl))))).trans ?_
  refine (congrArg _ (Functor.map_map ..)).trans ((Functor.map_map ..).trans ?_)
  exact congrArg₂ _ rfl (congrArg (Prog.via · _) (shifted C use))
theorem chain_host (y : Model.Move ρ (marked W₀ lab σ)) (s : (Shown.chain C use).σ) : Shown.grounded C use ((Shown.chain C use).host (.inr y) s) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (Reasons.relay y s.1).serve (lowHost C use) s.2 :=
  (congrArg _ ((Hop.via_map ..).trans (congrArg _ (Hop.via_serve ..)))).trans ((Hop.via_map ..).trans (congrArg _ (Hop.via_serve ..)))
theorem chain_first (vk) : Shown.grounded C use ((Shown.chain C use).first vk) =
    pure ((Shell.begin (T := signer ρ (marked W₀ lab σ)) vk).1, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩, (), (), none, (Shell.begin vk).2) := rfl
theorem chain_last (f : Model.Output ρ (marked W₀ lab σ)) (s : (Shown.chain C use).σ) : Shown.grounded C use ((Shown.chain C use).last f s) =
    (Shell.low (Shell.found (handed use f s.2.2.2.1) s.2.2.2.2)).via (reading C) := by
  have e : ∀ (p : Shell.Full (signer ρ (marked W₀ lab σ)) (Option (Shell.Forged (setting ρ (marked W₀ lab σ))))), Shown.grounded C use (right (right (right (right p)))) =
      p.via (reading C) := fun p => by
    refine (via_via ..).trans ((via_right ..).trans ((via_right ..).trans ((via_right ..).trans ((via_right ..).trans ?_))))
    exact congrArg (Prog.via · _) (shifted C use)
  cases use <;> exact e _
end Shown
end Rime.Shake.Swing
