import Rime.Proof.Core.Seed.Peek
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Model.Rarely
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Seeds
theorem seldom {I Q α σ Z : Type} {R : Q → Type} {V : Z → Type} {watch : Z → Bool} {rare : (z : Z) → Set (V z)}
    {ν : (z : Z) → PMF (V z)} {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
    {o : Q → Bool} {w N : ℕ} {ε : ℝ} {v : Gains} {A : I → Prog Q R α} (pos : 0 ≤ ε)
    (mass : ∀ z, watch z → (ν z).toOuterMeasure (rare z) ≤ .ofReal ε)
    (one : ∀ x, o x → ∃ (z : Z) (u : V z → R x), ∀ s, lower (h x s) = .ask (.inr z) fun r => .ret (u r, s))
    (first : Law.Calls watch f w) (step : ∀ x s, ¬ o x → Law.Calls watch (h x s) w) (last : ∀ a s, Law.Calls watch (l a s) w)
    (b : v.Bounds o A) (n : Sends o A N) :
    ((Game.on ν f h l).logged o watch fun _ _ t => ∃ a ∈ t, a.2 ∈ rare a.1).chance A ≤ max 0 (v.search 1 (w * (N + 2)) ε) := by
  refine ((tools.collides _ _ _ _ (Game.on ν f h l) o watch A).2 v 1 _ (fun x s e => ?_) b).2 rare _ pos mass
    ((tools.owns _ _ _ _ _ _ _ _ (Game.on ν f h l) o _ A N n).1 (fun _ => True) w
      ⟨fun _ => spends_of (calls_lower first) (leaves_true _), fun x s e _ => spends_of (calls_lower (step x s e)) (leaves_true _),
        fun a s _ => calls_lower (last a s)⟩)
  obtain ⟨z, u, h⟩ := one x e
  exact ⟨.ask (.inr z) fun r => .ret (u r), h s, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end Rime.BoundSessions.Model.Rarely
