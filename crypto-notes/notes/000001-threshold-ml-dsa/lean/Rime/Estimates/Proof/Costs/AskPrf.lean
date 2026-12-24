import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Proof.Costs.AskBase
import Rime.Estimates.Proof.Costs.AskSpec
import Rime.Estimates.Proof.KeyGeneration.EndShapeTac
import Rime.Estimates.Proof.KeyGeneration.Plan
import Rime.Estimates.Proof.Rest
import Rime.Proof.Tools.BoxSpec
import Shared.Circuit.Base1
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common Rime.Estimates.Keygen Rime.Estimates.Keygen.Shape
variable {G : Setting} {α β : Type} {κ : ℕ → Bool}
theorem spends_then {Q : Type} {R : Q → Type} {c : Q → Bool} {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} {n : ℕ}
    {P : Option β → ℕ → Prop} (up : ∀ y j j', P y j → j ≤ j' → P y j') (e : P none n) (h : Shape.Few c 0 p)
    (h' : ∀ a, Law.Spends c (f a).run n P) : Law.Spends c (p >>= f).run n P :=
  Law.spends_bind.2 (Law.spends_of_calls h (Nat.zero_le _) fun
    | none, _, l => up _ _ _ e l
    | some a, _, l => Hop.Pass.spends_up (h' a) l fun _ _ _ u v => up _ _ _ u (Nat.le.intro v))
def asksF (κ : ℕ → Bool) {P : Type} : Ask G P → Bool | .own u | .pair _ u => κ (purpose u) | _ => false
theorem key_uses {B : Unit → Prog (HiddenKey G × Use) (fun c => c.2.Ans) Bool} {n : ℕ} (h : ∀ j, Law.Calls (fun x => κ (purpose x.2)) (B j) n)
    (i y) : Law.Calls (fun u => κ (purpose u)) ((toKey G.W.prf i).run B y) n := by
  have := run_pays (toKey G.W.prf i) (c := fun u => κ (purpose u)) (Inv := fun _ => True) (Φ := fun _ => 0) (n₀ := 0)
    (fun _ _ _ => ⟨trivial, le_rfl⟩) (fun x s m _ => ?_) (fun _ _ _ => trivial) h y
  · exact this
  · simp only [toKey]; split_ifs
    exacts [⟨by simp [onBelow], fun _ => ⟨trivial, by simp [onBelow]⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨trivial, by simp [onBelow]⟩⟩, ⟨trivial, by simp⟩]
end Rime.Estimates.Costs
