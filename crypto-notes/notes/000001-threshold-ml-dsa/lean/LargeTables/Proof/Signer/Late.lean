import LargeTables.Proof.Signer.Late.Kits
import LargeTables.Proof.Signer.Late.Nonces

/-! # The late draws -/
namespace LargeTables.Signer
open LargeTables.Signer.Late MoulinTables.Late Common Common.KeyOnly

theorem stepLate : StepLate := fun p N ball key good D => by
  have e : val (vaultWith N ball key.1.2 (flatAnswer key)) D (some ({}, {})) = val (MoulinTables.guarded (fun x (t : (Seen₁ p × Nonces) × Cells p) =>
      t.1.1.Allows N x.use) (fun x => (x.refuse, [])) (eager ball key)) D (some (asCells ({}, {}))) :=
    val_map (ok := fun (x : Ask p) (s : Seen₁ p × Vault p) => s.1.Allows N x.use) (h := vaultAnswer ball key.1.2 (flatAnswer key)) asCells
      (fun _ _ => Iff.rfl) (fun x t _ => flat_eager good.2.2.2.2 x t) D ({}, {})
  rw [odds_kept, odds_kept, through_late, e, asCells, cells_late, nonces_late]

end LargeTables.Signer
