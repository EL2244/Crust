import Common.Hops.Proof.On
import Rime.Proof.Core.Seed.Read
import Rime.Proof.Shake.Down
import Rime.Proof.Tools.PrimForge
open Common.Hop
noncomputable section
namespace Rime.Shake.Grounding
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool
open scoped ENNReal
variable {n : ℕ} {VK : Type} (σ : Type) (lab : Key ↪ VK) {P : Fin n → Prop} (i : {j // P j})
def marking : Game ({j // P j} → VK) (Signing (marks lab σ) {j // P j}) (Option ({j // P j} × Rime.Signed × Mark σ)) :=
  .on (Z := _root_.Empty) (V := Nothing) (fun e => e.elim)
    ((fun xi => (fun j => lab (xi j.1), ())) <$> sample (unif (Fin n → Key)))
    (fun c s => .ret (some (c.2, none), s)) fun a _ => .ret (decide (∃ y ∈ a, y.1 = i))
theorem of_dec {p : Prop} {_ : Decidable p} (h : decide p = true) : p := of_decide_eq_true h
theorem restrict {_ : Fintype ({j // P j} → Key)} :
    (unif (Fin n → Key)).map (fun x (j : {j // P j}) => x j.1) = unif ({j // P j} → Key) :=
  Roster.Core.Seeds.map_unif (AddMonoidHom.mk' (fun x (j : {j // P j}) => x j.1) fun _ _ => rfl) fun y =>
    ⟨fun j => if h : P j then y ⟨j, h⟩ else 0, funext fun j => by simp [j.2]⟩
theorem euf_le [Fintype {j // P j}] (D) : euf (marks lab σ) ((toSigner (marks lab σ) i).run D) ≤ (marking σ lab i).chance D := by
  have n0 : 0 ≤ (marking σ lab i).chance D := chance_nonneg ..
  rw [Hyb.euf_toSigner, ← ENNReal.toReal_ofReal n0]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  rw [valued, Hyb.forged, ← restrict, avg_map]
  have e : lazyT (marking σ lab i).ν (raise ((marking σ lab i).first ())) (fun _ => none) =
      (unif (Fin n → Key)).map fun xi => ((fun j => lab (xi j.1), ()), fun _ => none) := rfl
  rw [e]
  refine le_of_le_of_eq ?_ (avg_map ..).symm
  refine avg_le_avg fun x _ => val_le_rel (fun _ _ => True) (fun a s t _ => ?_) (fun c s t F F' _ h => ?_) _ _ _ trivial
  · show indB _ ≤ PMF.pure (decide (∃ y ∈ a, y.1 = i)) true
    unfold indB
    split_ifs with h
    · obtain ⟨y, hy, u, -⟩ := of_dec h
      rw [decide_eq_true ⟨y, hy, u⟩]; simp
    · exact zero_le
  · have : (marking σ lab i).law c t = .pure (some (c.2, none), t) := PMF.pure_map ..
    rw [this, Hyb.signing, avg_pure, avg_pure]
    exact h _ _ _ trivial
end Rime.Shake.Grounding
