import Moulin.Model.Window.Defs
import Moulin.Proof.Engine.TossCount
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Proof.Whole.Channels.LateNetCount
import MoulinUnaided.Whole.Digest.Seeded
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded
open Classical
open _root_.Common (ofCoins)
variable {G : Setup} {σ Q It Pad Share Long : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {S : Says G It} {nb : ℕ} {B : Stack G It Pad Share Long σ R} {c : Q → Bool}
def Call.heavy (c : Q → Bool) : Call B → Bool | .pass .. => true | .book => false | .free y => c y
theorem layer_once (ha : ∀ y, (B.act y).Calls c 1) (hl : B.look.Calls c 0) (x : Call B) (b) :
    Law.Calls c (ofCoins (layer A B S nb x b)) (x.heavy c).toNat := by
  refine coins_calls ?_
  cases x with
  | book => exact Toss.calls_bind' (m := 0) hl fun _ => trivial
  | free x => rw [layer]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  | pass x off =>
    refine Toss.calls_bind' (m := 1 + (0 + 0)) hl fun v => ?_
    dsimp only
    split
    · exact Toss.calls_bind' (ha _) fun _ => Toss.calls_bind' hl fun _ _ => trivial
    · trivial
end MoulinUnaided.Whole.DigestLayer.Seeded
