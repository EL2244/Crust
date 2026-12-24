import Refine.QuorumLock.Statement

/-! # The locks of honest parties fit each other

The model's claims on the search take three facts about honest voters as premises: their rows are true, they reject no true
row, and their checks pass under their own keys. The claim of this file derives them from the crate's `lock`. -/

namespace Refine.QuorumLock.Rows
open Aeneas Aeneas.Std Result Polynomial Finset Rust
open quorum_lock (Params Ext)
open quorum_lock.vote (Vote)
open _root_.QuorumLock.Opening
open scoped Classical

/-- **A lock's row is rejected only by voters that sent no lock on the message.** The parties of `Locked` send what `lock`
gave them for `m` on a share of `Φ`, and the others send any strings. Then each party of `Locked` sends the true row,
passes its check under its own key and rejects no row that is true. No party of `Locked` rejects its row, so at most `f`
voters do if all voters but `f` are in `Locked`. An honest vote for another message counts among these `f`. There is no
premise on tags or checks. `OpenRefines` and `PartsRefine` tie `Rejects` and `Passes` to the calls. -/
def LocksStand : Prop :=
  ∀ (F : Type) [Field F] (U : F) [X : Ext] (H : Hashes F) (K T f : ℕ) (Φ : Coeffs F K T f) (α : Fin K → F) (p : Params) inst
    (m : Slice U8) (sent : Slice (alloc.vec.Vec U8)) (votes : Fin p.n.val → Option Vote) (Locked : Finset (Fin p.n.val))
    (x : Fin p.n.val → Slice U8), Root U → Plays U X p H → Lists p votes sent.val →
    let d := H.digest inst m.val
    let fits (j : Fin p.n.val) := ∀ y, (rowOf U p votes j).eval y = mixed Φ α (pt j) y
    Mults U X d α → (∀ i ∈ Locked, SentLock U Φ p inst m (x i) sent.val i) →
    ∀ i ∈ Locked, fits i ∧ Passes H p d votes i (mixed Φ α 0 (pt i)) ∧ (∀ j, fits j → ¬ Rejects U H p d votes i j) ∧
      rejecters (Rejects U H p d votes) (voters p votes) i ⊆ voters p votes \ Locked ∧
      ((voters p votes \ Locked).card ≤ f → (rejecters (Rejects U H p d votes) (voters p votes) i).card ≤ f)

end Refine.QuorumLock.Rows
