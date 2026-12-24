import Rime.Proof.Identity.Game.ShakeForgeShort
import Rime.Reasons.Proof.Shake.Forge
import Rime.Reasons.Proof.Shake.Identity.Flat
open Rime.Keygen Rime.Shake.Forge
noncomputable section
namespace Rime.Shake.Identity.Forging
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell Rime.Tool Rime.Shake.Forge
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (Tm W₀ lab σ)) (use : Bool)
namespace Shown
def before (m : ℕ) : (c : Shell.Sg (Gm W₀ lab σ) ⊕ (Shown.chain C use).Z) → Prog (Shell.Sg (Gm W₀ lab σ) ⊕ (Shown.chain C use).Z)
    (Two (Signing (marks lab σ) (HonestParty (Gm W₀ lab σ))) (Shown.chain C use).V) (Two (Signing (marks lab σ) (HonestParty (Gm W₀ lab σ))) (Shown.chain C use).V c)
  | .inr (.inr (.inr (.inr (.inr z)))) => (Identity.fresh m z).via fun z => call (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr z)))))
  | c => call c
theorem via_routed (m : ℕ) (p : Prog _ (Two (Signing (marks lab σ) (HonestParty (Gm W₀ lab σ))) (Shown.chain C use).V) α) :
    p.via (Shown.routed C use m) = (p.via (before C use m)).via (Shown.route C use) := by
  refine Eq.trans (congrArg (Prog.via · p) (funext fun c => ?_)) (Swing.via_via ..).symm
  rcases c with c | e | e | y | e | z
  · simp only [Shown.routed, before]; exact (Keygen.via_call (Shown.route C use) _).symm
  · exact e.elim
  · exact e.elim
  · simp only [Shown.routed, before]; exact (Keygen.via_call (Shown.route C use) _).symm
  · exact e.elim
  · exact Eq.trans (congrArg (Prog.via · _) (funext fun z => (Keygen.via_call (Shown.route C use) _).symm)) (Swing.via_via ..).symm
theorem moving_eq (y) (s : (Shown.chain C use).σ) :
    Shown.moving C use y s = Shown.grounded C use (((Shown.chain C use).host (.inr y) s).via (before C use (Shown.runOf C use y s))) :=
  congrArg (Prog.via (ground C)) (via_routed ..)
theorem moving_post {ok} (i : Fin ρ.n) (y) (s : (Shown.chain C use).σ) : Forge.Ends ok (Shown.moving C use y s) fun r =>
    Forge.Holds (brings y) (Shake.Forge.Shown.nowOf C use s) (Shake.Forge.Shown.nowOf C use r.2) ∧ Forge.Moved (Shake.Forge.Shown.nowOf C use s).2 y r.1.1 (Shake.Forge.Shown.nowOf C use r.2).2 := by
  rw [moving_eq]
  exact Shake.Forge.Shown.ends_grounded (Forge.Ends.via (ok := onLeft Marking) (fun | .inl _ => fun _ e => e | .inr _ => ends_all fun _ => trivial)
    (Shake.Forge.Shown.move_post C use i y s))
theorem moving_short {ok} (y) (s : (Shown.chain C use).σ) (h : Short (Shake.Forge.Shown.nowOf C use s).2) :
    Forge.Ends ok (Shown.moving C use y s) fun r => Short (Shake.Forge.Shown.nowOf C use r.2).2 := by
  rw [Shown.moving_flat]
  refine Ends.map ((Ends.serve (ok := Any) (P := fun _ => True) (Inv := fun t : Swing.Rest ρ (marked W₀ lab σ) => Short t.2.2.2)
    (fun c t u => ?_) (ends_all fun _ => trivial) _ h).mono fun _ v => v.2)
  rcases c with ((_ | _) | c) | e
  · exact ⟨trivial, u⟩
  · exact ⟨trivial, u⟩
  · exact Ends.map ((serve_short c.call _ u).viaAny.mono fun _ v => ⟨trivial, v⟩)
  · exact e.elim
theorem last_short {ok} (f) (s : (Shown.chain C use).σ) (h : Short (Shake.Forge.Shown.nowOf C use s).2) :
    Forge.Ends ok (Shown.grounded C use ((Shown.chain C use).last f s)) fun o => ∀ y ∈ o, y.2.1.1.length < 256 := by
  rw [Shake.Swing.Shown.chain_last]
  exact (found_short _ _ h).viaAny.viaAny
end Shown
end Rime.Shake.Identity.Forging
