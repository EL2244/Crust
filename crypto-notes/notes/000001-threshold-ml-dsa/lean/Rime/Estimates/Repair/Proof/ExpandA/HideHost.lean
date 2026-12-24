import Rime.Estimates.Proof.ExpandA.HideHost
import Rime.Estimates.Repair.Proof.ExpandA.Plan
noncomputable section
namespace Rime.Estimates.Repair.Wide.Hid
open Rime.Estimates.Wide Rime.Estimates.Wide.Hid
open Classical Function Shared.Games Common
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type}

export Rime.Estimates.Wide.Hid (mix)

export Rime.Estimates.Wide.Hid (Whole' Cells reading hits)
variable (ν : (z : Z) → PMF (V z))
export Rime.Estimates.Wide.Hid (cellLaw host host_ok first fresh answers serve_host chance_eq host_hidden)
theorem law_true (T : Tools) (p : Prog (Spot ⊕ Z) (With V) β) :
    lazy (cellLaw ν) (p.via (reading true)) (fun _ => none) = lazy (laws (fun _ => unif Stream) ν) p fun _ => none := by
  let m : (z : Spot ⊕ Z) → Two V (fun _ : Spot => Stream × Full) z.swap → With V z :=
    fun | .inl _ => fun v => if Whole' v.1 then v.2.1 else v.1 | .inr _ => id
  have a := T.tables.1 _ _ β (With V) (Two V fun _ : Spot => Stream × Full) (laws (fun _ => unif Stream) ν)
    (laws ν fun _ => (unif Stream).bind fun y => (unif Full).map (y, ·)) Sum.swap m p Sum.swap_leftInverse.injective
    fun | .inl _ => @mix Stream _ _ Whole' (inferInstance : Fintype Full) (inferInstance : Nonempty Full) | .inr _ => PMF.map_id _
  rw [← a, ← T.tables.2.2.1, via_via]
  congr 2; funext z; cases z <;> rfl
theorem law_false (T : Tools) (p : Prog (Spot ⊕ Z) (With V) β) :
    lazy (cellLaw ν) (p.via (reading false)) (fun _ => none) = lazy (laws (fun _ => unif Full) ν)
      (p.via (R' := Kept V) fun | .inl p => .ask (.inl p) fun u => .ret u.1 | .inr z => .ask (.inr z) .ret) fun _ => none := by
  let e : Spot ⊕ Z → Z ⊕ Spot ⊕ Spot := Sum.elim (.inr <| .inr ·) .inl
  let m : (z : Spot ⊕ Z) → Cells V (e z) → Kept V z := fun | .inl _ => id | .inr _ => id
  rw [← T.tables.1 _ _ β (Kept V) (Cells V) (laws (fun _ => unif Full) ν) (cellLaw ν) e m _
    (fun a b h => by cases a <;> cases b <;> simp_all [e]) fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _, via_via]
  congr 2; funext z; cases z <;> rfl
end Rime.Estimates.Repair.Wide.Hid
