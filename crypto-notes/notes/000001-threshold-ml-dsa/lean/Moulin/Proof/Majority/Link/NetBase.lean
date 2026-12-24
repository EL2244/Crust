import Moulin.Proof.Engine.BridgeLaw
import Moulin.Proof.Majority.Link.Net
open Common.Coin
noncomputable section
namespace Moulin.Engine.Maj.Dig
open Classical Finset Moulin.Engine.Maj.Keys
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long]
variable {Λ : Game I R α}

theorem run_pure (b : β) (z) : run Λ (pure b) z = .pure (b, z) := rfl
theorem run_bind {γ : Type} (p : Prog Q R β) (f : β → Prog Q R γ) (z) : run Λ (p >>= f) z = (run Λ p z).bind fun r => run Λ (f r.1) r.2 := by
  rw [run, serve_bind, lawM_bind]; rfl
theorem run_map {γ : Type} (f : β → γ) (p : Prog Q R β) (z) : run Λ (f <$> p) z = (run Λ p z).map fun r => (f r.1, r.2) := by
  rw [run, serve_map, lawM_map]; rfl
theorem run_call (x : Q) (z) : run Λ (call x) z = Λ.law x z :=
  (lawM_bind _ _ _).trans ((PMF.bind_pure _).trans (Bridge.lawM_ofLaw _ _))
end Moulin.Engine.Maj.Dig
