import Rime.Counted.Hedged.Numbers
import Rime.Counted.Hedged.Proof.Chain
import Rime.Counted.Hedged.Proof.Join
import Rime.Counted.Proof.Join.Check
noncomputable section
open Cost Rime.Counted Rime.Counted.Join Rime.Counted.Lin
theorem Rime.Counted.Join.hed_covered : ∀ ρ ∈ Rime.rows, HedCovers (Hedged.Numbers.table ρ 0) mark (onRow (fun x => { nums bare x with euf := hed x }) ρ).euf
    (onRow (nums bare) ρ).perms := by decide +kernel
