import Common.Hops.Gains
import Rime.Estimates.Proof.Recorded.Spec
import Rime.Estimates.Repair.Model.Signing
/-! # Suites 7 and 11: the game for the win on the challenge hash

The game of Model.Protocol with the verdict of Rime.Estimates.Proof.Recorded.Spec. A party has set its flag once any
of its devices has. -/
noncomputable section
namespace Rime.Estimates.Repair.Recorded
open Rime.Estimates.Recorded
variable [Caps]
open Classical Finset Function Shared.Games Common
variable {G : Setting}
export Rime.Estimates.Recorded (Log points heads Gave Notion Released zero verdict)
/-- The game with this verdict. -/
def game (T : Signer G) (Trivial : Notion G) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  { Repair.game T .released with
    last := fun f s => Hop.lower <| s.description.elim (pure false) fun p => do
      (← (check p f.recoveryData).run).elim (pure false) fun g =>
        verdict Trivial (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first }

/-- This win is at most the released win plus the chance of a zero challenge hash. -/
def Masked : Prop := ∀ (ρ : Row) (W : World ρ.n) A (v : Gains) (N : ℕ), v.Bounds Call.isOra A → Sends Call.isOra A N →
  (game (Masked.signer ρ W) Released).chance A ≤ (Repair.game (Masked.signer ρ W) .released).chance A +
    max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
/-- The weak win is at most this win and the released win, and the released win is at most the strong win. -/
def Order : Prop :=
  (∀ (ρ : Row) (W : World ρ.n) A, let T := Masked.signer ρ W
    (Repair.game T .weak).chance A ≤ (game T Released).chance A ∧
      (Repair.game T .weak).chance A ≤ (Repair.game T .released).chance A) ∧
  ∀ (G : Setting) (T : Signer G) A, (∀ x, Countable (T.A x)) →
    (Repair.game T .released).chance A ≤ (Repair.game T .strong).chance A
/-- Masked and Order. -/
def Claims : Prop := Masked ∧ Order
end Rime.Estimates.Repair.Recorded
