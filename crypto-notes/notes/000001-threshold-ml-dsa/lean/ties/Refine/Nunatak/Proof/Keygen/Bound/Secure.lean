import Refine.Nunatak.Proof.Keygen.Bound.Counted
import Refine.Nunatak.Proof.Keygen.Bound.Defs
import Nunatak.Engine.Keygen.Main
/-! # The model's bounds on the game with bound broadcasts, on the code -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen Function
open Game (padLength code padName linkMac field_large)

theorem secure_of (h : Carried) (g : Clashes) : Secure := fun W z B C Yr Yb _ _ _ _ rd F c keys n d q t e k => by
  have same (α E A) := h W z B C Yb α (Engine.Keygen.Wire.readBy rd F) c keys E A t e k
  have clash (α A) := (g W z B C Yb α (Engine.Keygen.Wire.readBy rd F) c keys A t e k).symm
  dsimp only
  refine ⟨fun α A a => ?_, fun A a => ?_, fun A J a b => ?_⟩
  · rw [clash, same, same]
    exact bindBinds field (kem B) Yb padLength _ _ _ _ expandA c _ α (toBind c A) n
      (.of_le (fun x => by rcases x with _ | x <;> [simp; cases x <;> simp]) (starts c a))
  · rw [clash, same, same]
    exact bindReduction field (kem B) Yb padLength _ _ _ _ expandA c _ (toBind c A) n
      (.of_le (fun x => by rcases x with _ | x <;> [simp; cases x <;> simp]) (starts c a))
  · rw [same]
    exact bindRealization field (kem B) Yr Yb rd padLength _ _ _ F expandA c _ (toBind c A) J d q field_large
      (fun _ _ => .pure _ 1) (.of_le (fun x => by rcases x with _ | x <;> [simp; cases x <;> simp]) (delivers c a)) (asks c b)

end Refine.Nunatak.Keygen.Bound
