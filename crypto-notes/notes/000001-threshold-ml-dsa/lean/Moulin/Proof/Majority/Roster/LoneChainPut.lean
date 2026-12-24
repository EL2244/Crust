import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Link.ComCoinWrap
import Moulin.Proof.Majority.Roster.LoneChainBase
open _root_.Common Moulin.Engine.Maj Moulin.Engine.Maj.Com MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Chain
open Classical Finset
open scoped ENNReal

abbrev Values := List (Com.Slot × Moulin.Engine.Piece × Bits)
abbrev Waits := List (Com.Slot × ComKey × Value)
theorem meanL_congr {p : Waits} {g g' : Values → ℝ≥0∞} (h : ∀ l, l.map (·.1) = p.map (·.1) → g l = g' l) : meanL p g = meanL p g' := by
  induction p generalizing g g' with
  | nil => exact h [] rfl
  | cons y p ih => exact congrArg (avg (late y.2.1 y.2.2)) (funext fun b => ih fun l e => h ((y.1, b) :: l) (congrArg (y.1 :: ·) e))
theorem look_map {κ β γ : Type} [BEq κ] [LawfulBEq κ] (l : List (κ × β)) (f : κ → β → γ) (x : κ) :
    (l.map fun y => (y.1, f y.1 y.2)).lookup x = (l.lookup x).map (f x) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨a, b⟩ := y
    rw [List.map_cons, look_cons, look_cons, ih]
    split_ifs with e
    · rw [e]; rfl
    · rfl
theorem look_none {κ β : Type} [BEq κ] [LawfulBEq κ] {l : List (κ × β)} {x : κ} (h : x ∉ l.map (·.1)) : l.lookup x = none :=
  List.lookup_eq_none_iff.2 fun _ hp => bne_iff_ne.2 fun e => h (e ▸ List.mem_map_of_mem hp)

end MoulinUnaided.Whole.KeyStore.Chain
