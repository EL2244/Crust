import Model.PF2.Gen
/-! Cells that are filled early and read once. -/
namespace Skel.U
open Classical Skel.Dist Skel.Prog

inductive CQ (J : Type) | fill (b : Nat) | read (b : Nat) (j : J)
section
variable {J α : Type} [DecidableEq J] (d : Dist α) (a₀ : α) (ix : List J)
/-- fill draws the cells ix of row b; a cell can be read once. -/
noncomputable def once : Step (Nat → J → Option α) (CQ J) α := fun s q => match q with
  | .fill b => (prodF (fun _ => d) (fun _ => a₀) ix).map fun c => (a₀, setAt s b fun j => if j ∈ ix then some (c j) else none)
  | .read b j => match s b j with
    | some x => .pure (x, setAt s b (setAt (s b) j none))
    | none => .zero
/-- Each read is a new draw. -/
noncomputable def fresh : Step Unit (CQ J) α := fun _ q => match q with
  | .fill _ => .pure (a₀, ())
  | .read .. => d.map fun x => (x, ())
end
def StOnce : Prop := ∀ (J α β : Type) [DecidableEq J] (d : Dist α) (a₀ : α) (ix : List J), d.mass = 1 → ix.Nodup →
  ∀ (T : Prog (CQ J) α β) (g : β → Rat), (∀ x, 0 ≤ g x) →
    (T.run (once d a₀ ix) fun _ _ => none).E (fun r => g r.1) ≤ (T.run (fresh d a₀) ()).E fun r => g r.1

end Skel.U
