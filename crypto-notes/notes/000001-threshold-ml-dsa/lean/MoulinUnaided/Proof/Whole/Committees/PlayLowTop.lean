import MoulinUnaided.Proof.Shared.LinkWitCopy
import MoulinUnaided.Proof.Whole.Committees.PlayLowState
import MoulinUnaided.Proof.Whole.Committees.PlayPlan
noncomputable section
namespace Moulin.Proof.Late.Wit.Few
open Classical Finset Function MoulinUnaided.Join
open Shared.Games
open Moulin.Engine (Task Common Point Val Echo Piece scene)
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.Calm
open MoulinUnaided.Box.Wit (key1 ones)
open MoulinUnaided.Box.More (Unfixed table49 c49)
open Moulin.Proof.Wit (cells pattern strOf)
open MoulinUnaided.Layout (liveFrom unlisted tiesOf gateIx)
open MoulinUnaided.Proof.Names
open Moulin.Proof.Late.Wit.Later
open Moulin.Proof.Late.Wit.Carry (opening_sum shared_at spot two_piece)
open MoulinUnaided.Whole.PadLayer (vec)

open MoulinUnaided.Whole.Pairwise (Drawn)
section
variable {G : Setup} {k : Kit G} {ρ₀ : ℕ}
theorem Fair.good {dr} (F : Fair k ρ₀ dr) : ∃ sl, Good k ρ₀ dr sl :=
  good_of F.ok F.task F.apart F.caps.2.2.1 F.caps.2.2.2 F.key F.ct
theorem two_pieces {a b : Party G} (ne : a ≠ b) : ∑ _i ∈ ({a, b} : Finset (Party G)), (1 : Piece) ≠ 0 := fun e =>
  two_piece (by rw [sum_pair (by decide)]; rwa [sum_pair ne] at e)
end
theorem keyPath [Unfixed] : KeyPath := fun G k ρ₀ w m F => by
  obtain ⟨sl, g⟩ := F.good
  obtain ⟨vals, no, hv⟩ := stored_state F.ok F.task F.caps.1 F.caps.2.1 0 g table49 fun _ => rfl
  obtain ⟨cs, L, X, z, key, a, s₀, p, B, -, -, -, wr, e1, e2, e3, -⟩ := hv (fun x => vals x.2.1) fun _ _ => rfl
  exact ⟨_, z, X, key, p, ⟨sl, cs, L, B⟩, s₀, wr, e1, e2, by simp [e3]⟩
end Moulin.Proof.Late.Wit.Few
