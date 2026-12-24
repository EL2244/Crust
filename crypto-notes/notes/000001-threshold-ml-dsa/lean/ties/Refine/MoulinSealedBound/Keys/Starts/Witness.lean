import Refine.MoulinSealedBound.Keys.Starts.Statement
import Refine.MoulinSealedBound.Keys.WitnessRun
/-! # A witness for the counts of starts

The run of `Keys/Fresh/Witness`, through key generation, a batch, an approval and an online phase on the code, asks for at most six starts, of which one is at a least honest signer. The limits of that witness hold:
chosen tables, three honest parties, and three starts of key generation where its setup caps keys at one, so that neither Sparing nor Suffices is met.

A key generation takes a start at each honest member (by a reading of the code). At the size of `AtSize`, the network that asks for these starts alone meets the premises on steps and starts from R = 17 on, and for no smaller R. -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys.Starts
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open Refine.Moulin (Tables)
open Moulin.Proof.Box (Ora)

open Refine.MoulinSealedBound.Keys.Fresh (Sound forgedFree)
/-- The run is sound, stays within these counts of starts, and ends in a valid signature. -/
def SparingSigns : Prop := System.Platform.numBits = 64 →
  ∃ (G : Setup) (T : Site) (X : Tables) (l : _) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig) (seed hedge : Party G → Dig),
  Suits T G X.K ∧ G.members T.home = univ ∧ 0 < G.n ∧ Sound (calling l) [] ∧ Law.Calls opens (calling l) 6 ∧ Law.Calls (leads T) (calling l) 1 ∧ ¬ Law.Calls (leads T) (calling l) 0 ∧
  ∃ e ∈ (lawWith (fun x w => .pure (World.move X x w)) (calling l) (⟨⟨([], ()), []⟩, seed, hedge, fun _ => {}, false⟩ : World T G)).support,
    let t : MoulinMajority.Task G := .batch univ key 4
    e.2.broke = false ∧ Excused e.2.log key msg ∧
    (∃ w₂ w₆, (∀ i, Spoke e.2.log i t rid 20 (w₂ i) ∧ Spoke e.2.log i t rid 24 (w₆ i)) ∧ fixed X.ora (finish t key msg w₂ w₆) = .pure (some σ)) ∧
    fixed X.ora (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (table X) (forgedFree (key, msg', σ) e.2.read) = .pure True
/-- At 17 of 25 with 8 corrupt parties, one start of key generation at each honest member lies within the premises of `AtSize` on steps and starts exactly if 17 ≤ R. -/
def OneKey : Prop := ∀ (T : Site) R task, Refine.Moulin.part task 1 = [1] →
  let A : Adversary (sized R) Unit := fun _ => calling ((univ \ (sized R).corrupt).toList.map fun i => (i, .inr (.open 0 task 0 0)))
  (Paced A (2 ^ 72) R ∧ Sparing T A R (2 ^ 64 - 1) (2 ^ 59 - 1) ↔ 17 ≤ R)
end Refine.MoulinSealedBound.Keys.Starts
