import LargeTables.Proof.Join.Keeps.Turn
import LargeTables.Proof.Join.Keeps.Kept

/-! # Moves keep the invariant -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
theorem Reach.step (ok : Setup F X C C') (hw : Rewrites C' M.change) {s s'} (h : Reach C C' X M k₀ s) (m : Moves C C' N X M k₀ s s') :
    Reach C C' X M k₀ s' := ⟨h.tidy_step ok hw m, h.kept_step ok hw m⟩
theorem reach_runM (ok : Setup F X C C') {ν : Shares → PMF Pair} {α : Type} (dealer : Bool) (key : KeyOnly.Key) (P : Acts F α) :
    Lands (fun r => Reach C C' X (star C' dealer key) (shownKey key) (r.2.1, r.2.2.1)) (runM C C' N X ν dealer key P) :=
  Lands.keeps (I := fun s : Mid F => Reach C C' X (star C' dealer key) (shownKey key) (s.1, s.2.1)) (fun
    | .inl z, s, hs => Lands.map (Lands.all _ fun _ => hs)
    | .inr x, s, hs => (middle_moves dealer key x s hs).mono fun _ m => hs.step ok (rewrites_setKey key) m) P reach_first

end LargeTables.Run.Over
