import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
open Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Up.Ground
open Classical Finset Function
open Graupel.Proof.Sign (Engine Caps)
variable {E : Engine} {C : Caps}
  {j k : Party} {r n : ℕ}
  {h : Handle (seals C E)} {h₀ : Option (Handle (seals C E))}

theorem handle_kind {k r} (e : handle k r = some h) : h.1 = k ∧ h.2.val = r ∧ r < C.blocks := by
  unfold handle at e; split_ifs at e with u; cases e; exact ⟨rfl, rfl, u⟩

end Graupel.Proof.Up.Ground
