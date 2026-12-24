import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Digest.OnKeys
open Common MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed
open MoulinUnaided.Whole.DigestLayer.Lines (Many)
variable {G : Moulin.Engine.Setup} {It Pad Share Long P σ₀ Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R}
  {A : P → Codes G It Pad Share Long} {Y : Says G It} {nb : ℕ} {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α}
  {serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)} {y : Q} {f : Prog Q' R' (R y)}
theorem host_free (hy : B.free y) (p) (s : All G It Λ) (h : serve 0 y (s.lines 0).2 = (·, (s.lines 0).2) <$> f) :
    host B A Y nb route Λ serve p (.free y) s = (·, s) <$> some <$> f := by
  simp only [host, Seeded.layer, if_pos hy]
  show _ <$> (serve 0 y (s.lines 0).2 >>= _) = _
  rw [h, bind_map_left, _root_.map_bind, Functor.map_map, ← bind_pure_comp]
  exact bind_congr fun v => congrArg (fun t => Prog.ret (some v, (⟨s.born, s.ended, t⟩ : All G It Λ)))
    (Function.update_eq_self ..)
theorem _root_.MoulinUnaided.Whole.DigestLayer.OnKeys.host_free (hy : B.free y) (p₀) (t : Option P × All G It Λ) (h : serve 0 y (t.2.lines 0).2 = (·, (t.2.lines 0).2) <$> f) :
    OnKeys.host B A Y nb route Λ p₀ serve (.inl (.free y)) t = (·, t) <$> some <$> f := by
  refine (if_pos (.inr hy)).trans ?_
  rw [Handed.host_free hy _ _ h, Functor.map_map]
end MoulinUnaided.Whole.DigestLayer.Handed
