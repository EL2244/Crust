import Refine.MoulinSealedBound.Keys.Fresh.Statement
import Refine.MoulinSealedBound.Keys.WitnessRun
/-! # A witness for the premise on the attacker

The run of `Keys/WitnessRun`, which takes three honest parties through key generation, a batch, an approval and an online phase on the code, copies nothing and repeats no draw. It ends in a valid
signature on the approved message, and on a message that nobody approved the same signature reaches the goal. The limits of that run hold: chosen tables, no corrupt party, and no count that the bounds ask.
Its three starts of key generation pass the cap of its setup, which is one key, so no run within all premises on the attacker is shown to store a key. -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys.Fresh
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open Refine.Moulin (Tables)
open Moulin.Proof.Box (Ora)

def SoundSigns : Prop := System.Platform.numBits = 64 →
  ∃ (G : Setup) (T : Site) (X : Tables) (l : _) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig) (seed hedge : Party G → Dig),
  Suits T G X.K ∧ G.members T.home = univ ∧ 0 < G.n ∧ Sound (calling l) [] ∧
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calling l) (⟨⟨([], ()), []⟩, seed, hedge, fun _ => {}, false⟩ : World T G)).support,
    let t : MoulinMajority.Task G := .batch univ key 4
    e.2.broke = false ∧ Excused e.2.log key msg ∧
    (∃ w₂ w₆, (∀ i, Spoke e.2.log i t rid 20 (w₂ i) ∧ Spoke e.2.log i t rid 24 (w₆ i)) ∧ fixed X.ora (finish t key msg w₂ w₆) = .pure (some σ)) ∧
    fixed X.ora (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (table X) (forgedFree (key, msg', σ) e.2.read) = .pure True
end Refine.MoulinSealedBound.Keys.Fresh
