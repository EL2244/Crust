import SeedEngine.Witness.GameSmall
import SeedEngine.Statement.OwnLists
/-! # A rule that puts own lists in place

On the small setting a string is the reply at the one place. The owner of this place writes its own list over the string. -/
noncomputable section
namespace SeedEngine.Witness.Small
open Common Finset Function Classical Setting

/-- The rule. -/
def overwrite : G.Fill := fun P j _ sent e => if P.owner (.prog ()) = some j then sent (.prog ()) else e

/-- **The rule puts the lists in place,** for each profile of the small setting. -/
theorem overwrite_puts (P : Name → G.Program) : overwrite.Puts (profile P) := fun Q j r sent e m hm x hx ho => by
  obtain rfl := Option.some.inj hm
  cases x with
  | prog p =>
    have t : Q.target () = none := by
      unfold Program.owner at ho
      unfold Program.target
      split <;> simp_all
    simp [Program.keep, hx, overwrite, ho, t, Spot.IsBundle]
  | nbit j t _ => exact t.2.elim0
  | note j t => exact t.2.elim0
  | kbit j t _ => exact t.2.elim0
  | part j i => exact i.elim0
  | _ => simp [Program.owner] at ho

end SeedEngine.Witness.Small
