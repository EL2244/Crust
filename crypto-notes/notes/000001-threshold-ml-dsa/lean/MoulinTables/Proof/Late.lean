import MoulinTables.Proof.Late.Kits
import MoulinTables.Proof.Late.Nonces

/-! # The late draws -/
namespace MoulinTables
open Late Common Common.KeyOnly

theorem stepLate : StepLate := fun p N ball key good D => by
  have e : val (vaultWith N ball key.1.2 (flatAnswer key)) D (some ({}, {})) = val (guarded (fun x (t : (Seen₃ p × Nonces p) × Cells p) =>
      t.1.1.Allows N x.use) (fun x => (x.refuse, [])) (eager ball key)) D (some (asCells ({}, {}))) :=
    val_map (ok := fun (x : Ask p) (s : Seen₃ p × Vault p) => s.1.Allows N x.use) (h := vaultAnswer ball key.1.2 (flatAnswer key)) asCells
      (fun _ _ => Iff.rfl) (fun x t _ => flat_eager good.2.2.2.2 x t) D ({}, {})
  rw [odds_kept, odds_kept, through_late, e, asCells, cells_late, nonces_late]

end MoulinTables
