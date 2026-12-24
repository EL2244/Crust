import Rime.Counted.Hedged.Claim
import Rime.Counted.Proof.Plan
open Rime.Shake.Identity
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Hedged
open Classical Common Rime Rime.Keygen Rime.Counted
open Common (Bytes Prog)
open Rime.Shake (marker)
variable (x : Caps)

def heldUf (use : Bool) (j : HonestParty x.G) (A : Adversary x) : B 2592 → Prog _ (Hedges x.L) (Bytes × Bytes) :=
  (strip x.C.L (B 2592) []).run ((forger x.C x.S use j).run ((marker x.C x.S).run A))
def Forges (c : Row → ℕ → ℕ → ℕ) : Prop := ∀ (x : Caps) D, Hyps x D → ∀ use (j : HonestParty x.G),
  Solved x D 0 (c x.ρ 0) (B 2592) (Hedges x.L) (Bytes × Bytes) Sum.isLeft (heldUf x use j) fun _ => 0
end Rime.Counted.Hedged
