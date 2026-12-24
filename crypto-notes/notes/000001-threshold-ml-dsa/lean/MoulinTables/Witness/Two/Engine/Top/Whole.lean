import MoulinTables.Witness.Engine.Top.Stage
import MoulinTables.Witness.Engine.Top.Choice
import MoulinTables.Witness.Engine.Top.Noise
import MoulinTables.Witness.Two.Engine.Top.At
import MoulinTables.Witness.Two.Engine.Top.Down
import MoulinTables.Witness.Two.Engine.Top.Batch
import MoulinTables.Witness.Two.Engine.Top.Zero
import MoulinTables.Witness.Two.Engine.Top.Row

/-! # A signing run in the topmost game, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Top
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness Layer.Witness
open _root_.MoulinTables.Two.Run.Frame MoulinTables.Top _root_.MoulinTables.Two.Run.Witness
open MoulinCores (bits)
open MoulinTables.Witness (chains_serve)
open MoulinTables.Two.Witness (large middle rows_ok)
open MoulinTables.Run.Witness (card_bytes long_near longer_near)
open MoulinCores.Run.Witness.Nine (card_small fifteen)

/-- **The written run in the topmost game can sign.** -/
theorem signs : Signs := signs_of staged chooses cancels long signsAt down batch zeroSums
/-- **A run signs in the topmost game** on the rows 17 of 25 beside 8 and 7 of 10 beside 3, at the widths of chains that fit, with counted circuits, on one slot with no bundle and on nine or
four slots with each place in use packed but the residues modulo `P`, for each number of pages from `2^17` on. One point shows the signing, and luck would meet it too. Streams are read as
numbers modulo the number of values, which is not the sampler of the specification, both set-ups are toys with constant hashes and no PRF under pair keys, the corrupt set is empty, strings are numbered by choice, and on slots the frame names very many bundles. -/
theorem rows_sign (n : ℕ) (hn : 2 ^ 17 ≤ n) : ∀ x ∈ [(large, 9), (middle, 4)], ∃ d : Chains, ChainsFit d ∧ let p : Profile := { x.1 with dev := devs x.1.row.n d }
    p.dev = devs p.row.n d ∧
    (∃ F : Frame p, Capped F ∧ Sized F 1 ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Plays D n d ∧ ∀ o x, (D.plan o).bundle x = none) ∧
    ∃ F : Frame p, Capped F ∧ Sized F x.2 ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Plays D n d ∧
      ∀ o y, ((D.plan o).bundle y).isSome ↔ o.Has y.index ∧ y.ring ≠ some true :=
  rows_sign_of signs n hn

end MoulinTables.Two.Run.Top
