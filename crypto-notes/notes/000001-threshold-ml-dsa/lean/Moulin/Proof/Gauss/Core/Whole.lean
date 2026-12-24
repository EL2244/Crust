import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Shared.Games.Base.Mean
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common.Hop
noncomputable section
namespace Shared.Gauss.Core
open Classical Finset Function Shared.Games Common
variable {β : Type}
theorem via_call' {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (x : Q) :
    (call x : Prog Q R (R x)).via h = h x := bind_pure (h x)
theorem via_each' {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) {n : ℕ} (f : Fin n → Prog Q R β) :
    (each n f).via h = each n fun i => (f i).via h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, Hop.via_pure, ih]
end Shared.Gauss.Core
