import Twins.FourTwinsUnfolding
import Twins.ViewDerivations
/-! The inductive unfolding JUnf, and the table that an accepted run of a committed id names. -/
open Classical
namespace LazyTwins
/-- The unfolding of a tree of nodes, over abstract types: each node's calls lie in B, its test holds, and so for its children. -/
inductive JUnf {I W N E : Type} (Ms : I → W → E → Prop) (Ex : I → W → Prop) (kd : I → W → List N) (id : N → I)
    (B : E → Prop) (X : N → W) : I → W → Prop
  | mk {i w} : (∀ e, Ms i w e → B e) ∧ Ex i w → (∀ y ∈ kd i w, JUnf Ms Ex kd id B X (id y) (X y)) → JUnf Ms Ex kd id B X i w
namespace Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D D0 : L T}
/-- committed ids: every accepted run names a satisfying table -/
theorem finds (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {n o} (c : b.com n.id) (a : S.Semi D n o) :
    ∃ W ∈ S.tab D n, ∃ x ∈ run (get D) (S.stm S.reg n.id n.rk n.root n.acc), S.valid ⟨n.id, n.rk, x⟩ W := by
  obtain ⟨t, x, ch, -, -, tb, hx, ps⟩ := read_tr k h a
  obtain ⟨_, _, _, _, -, -, -, r, -⟩ := ch.at (j := b.an n.id) (by rw [ps.1]; exact Nat.lt_succ_of_le (H.an _).1)
  exact ⟨_, tb, x, hx, (H.HCommitted ⟨n.id, n.rk, x⟩ _ t _ _ c ps _ r).1⟩
end Sys
end LazyTwins
