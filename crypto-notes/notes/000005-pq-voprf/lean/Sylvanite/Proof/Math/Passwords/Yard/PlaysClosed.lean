import Sylvanite.Proof.Math.Passwords.Yard.PlaysLast
/-! The ledger after the raid's verdict. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
variable {K St SK α ι : Type} {shape : Bytes → Option Shape}
variable [Raid.Channel] {rates : Rate × Rate} {win : ∀ {K St SK}, ι → Hall K St SK → Prop}

def bump (ok : Bool) (sl : Option Sealed) (w : Ways K St) : Ways K St :=
  if ok then sl.elim { w with opened := w.opened + 1 } fun r => { w with made := w.made ++ [r] } else w

set_option maxHeartbeats 2000000 in
theorem closed_V {z : Trio K St SK} (hd : z.desk) {n} (hn : n = 1 ∨ n = 2) (r : Except Err α) (sl) :
    let z₀ : Trio K St SK := ⟨z.d, (z.l.1, bump r.isOk sl z.l.2), z.t⟩
    V shape rates @win z (tail (cutA n r)) (Way.closed (r.map fun _ => ()) n sl) (fun a _ z' => r = .ok a ∧ z₀.Calm z')
      fun y z' => z₀.Calm z' ∧ (y = some .badServer ↔ r = .error .badServer) := by
  obtain ⟨d, ⟨d', w⟩, t⟩ := z
  obtain ⟨r', rfl⟩ : ∃ r, d' = { d with records := r } := ⟨_, hd⟩
  obtain ⟨_, _, l, _, _, f, _, _, _⟩ := d
  rcases hn with rfl | rfl <;> rcases f with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rcases l with _ | ⟨_ | _, _⟩ <;>
    rcases r with (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> refine Over.pure ?_ <;>
    first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, iff_of_true rfl rfl⟩ |
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, iff_of_false nofun nofun⟩

end Sylvanite.Pw.Yard
