import MoulinTables.Witness.Engine.Top.Stage
import MoulinTables.Witness.Engine.Top.Choice
import MoulinTables.Witness.Engine.Top.Noise
import MoulinTables.Witness.Engine.Top.At
import MoulinTables.Witness.Engine.Top.Down
import MoulinTables.Witness.Engine.Top.Batch
import MoulinTables.Witness.Engine.Top.Zero
import MoulinTables.Witness.Engine.Top.Row
import MoulinTables.Witness.Engine.Honest

/-! # A signing run in the topmost game, in three rounds -/
noncomputable section
namespace MoulinTables.Run.Top
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness Layer.Witness
open _root_.MoulinTables.Run.Frame MoulinTables.Top Run.Witness
open MoulinCores (bits)
open MoulinTables.Witness (large rows_ok chains_met)

/-- **The written run in the topmost game can sign.** -/
theorem signs : Signs := signs_of staged chooses cancels long signsAt down batch zeroSums (verdict coinTail knownErrors) knownErrors shifts
/-- **A run signs in the topmost game** on the row 17 of 25 beside 8, at the widths of chains that fit, with counted circuits, on one slot with no bundle and on nine slots with each place
in use packed, for each number of pages from `2^17` on. One point shows the signing, and luck would meet it too. Streams are read as numbers modulo the number of values, which is not
the sampler of the specification, both set-ups are toys with constant hashes and no PRF under pair keys, the corrupt set is empty, strings are numbered by choice, and on slots the frame names very many bundles. -/
theorem row_signs (n : ℕ) (hn : 2 ^ 17 ≤ n) : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    p.dev = devs 17 d ∧ ∀ κ ∈ [1, 9], ∃ F : Frame p, (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ Sized F ∧
      Fintype.card F.R.Slot = κ ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Plays D n d ∧ ∀ o x, o.Has x.item → (((D.plan o).bundle x).isSome ↔ κ = 9) :=
  row_signs_of signs n hn

end MoulinTables.Run.Top
