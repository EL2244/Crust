import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import MoulinUnaided.Whole.Digest.Layer
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open Common (ofCoins Two Tab lazyT avg)
open Common (Game Nothing)
variable {G : Moulin.Engine.Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}
open Common (Layer onBelow)
open Common.Hop (Weigh)
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {c : Q → Bool} {n : ℕ}

theorem coins_calls {p : Coin.Prog Q R β} (h : p.Calls c n) : Law.Calls c (ofCoins p) n := by
  induction p generalizing n with
  | ret a => trivial
  | coin m k ih => exact fun i _ => ih i (h i)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem layer_calls (ha : ∀ y, (B.act y).Calls c n) (hl : B.look.Calls c n) {x : Call B} (hx : ¬ x.isOra) (b) :
    Law.Calls c (ofCoins (layer A B nb x b)) (3 * n) := by
  have bind {γ δ : Type} {p : Coin.Prog Q R γ} {f : γ → Coin.Prog Q R δ} {i j} (h : p.Calls c i) (h' : ∀ a, Law.Calls c (ofCoins (f a)) j) :
      Law.Calls c (ofCoins (p >>= f)) (i + j) := by erw [ofCoins_bind]; exact Hop.calls_add (coins_calls h) h'
  cases x with
  | book => exact Law.calls_mono (bind (j := 0) hl fun _ => trivial) (by omega)
  | free x => rw [layer, if_neg (by exact hx)]; trivial
  | pass x off =>
    refine Law.calls_mono (bind (j := n + (n + 0)) hl fun v => ?_) (by omega)
    dsimp only
    split
    · exact bind (ha _) fun _ => bind hl fun _ _ _ => trivial
    · trivial
theorem up_calls {Z : Type} {V : Z → Type} {d : Q ⊕ Z → Bool} {p : Common.Prog Q R β} (h : Law.Calls (fun y => d (.inl y)) p n) :
    Law.Calls d (p.via (R' := Two R V) fun y => Common.call (Sum.inl y)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

end MoulinUnaided.Whole.DigestLayer
