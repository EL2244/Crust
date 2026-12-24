import Pingo.Game.Inner.Replies.Tables
import Pingo.Game.Inner.Kernel
import Pingo.Game.Inner.Ledger.Lookup
import Pingo.Game.Inner.Ledger.Host

/-! # Pingo: the values that stage 4 leaves undrawn

Given the ledger, a cover is the one that its gate showed, or a cell of a uniform table. The value `sd` is the reply less the known
term and the covers, or before the reply a cell of a second table. A pad is the padded value less the cells. -/
noncomputable section
namespace Pingo.Game.Replies
open Classical Finset Function
open Common
open scoped ENNReal
variable {Γ : Family}

abbrev Covers (Γ : Family) := Dig × Place Γ → Place Γ → Sd
abbrev Sds (Γ : Family) := Dig × Serial × Place Γ → Sd
section
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (l : Ledger Γ)
/-- The reply of `j` holds the cover of `p`. -/
def Hides (ct : Dig) (p j : Place Γ) : Prop := ∃ y ∈ l.place ct, j ∈ Γ.keepers y.2.1 ∧ ¬ Γ.Active y.2.1 p ∧ y.2.2.S p ∉ C
/-- Place `j` has replied on the content `ct` of the block. -/
def Sent (pid : Dig) (b : Serial) (j : Place Γ) (ct : Dig) : Prop := (∃ L, l.place ct = some (pid, b, L)) ∧ l.replied ct j ≠ none
def coverOf (V : Covers Γ) (ct : Dig) (p j : Place Γ) : Option Sd :=
  (l.got (.gate ct p j)).elim (if l.replied ct j ≠ none ∧ Hides C l ct p j then some (V (ct, j) p) else none) (some ·.2)
def sdOf (U : Sds Γ) (cover : Dig → Place Γ → Place Γ → Option Sd) (pid : Dig) (b : Serial) (j : Place Γ) : Sd :=
  if ∃ ct, Sent l pid b j ct then
    (l.replied (epsilon (Sent l pid b j)) j).getD 0 - ∑ p, (cover (epsilon (Sent l pid b j)) p j).getD 0
  else if l.Has (.commit pid b j) then U (pid, b, j) else 0
/-- The cells of a nonce. -/
def cellsOf (y : Nonce) : Pad 10 := JointTest.cells (image key.1.2 (JointTest.parts y))
def padOf (s : St Γ) (pid : Dig) (b : Serial) (j : Place Γ) (k : Serial) : Pad 10 :=
  (l.twist pid b k j).elim 0 fun w => (l.got (.cells pid b k j w)).getD 0 - cellsOf key ((s.att pid b k j).elim 0 (·.nonce))
end
/-- The state with these values, pads and covers. -/
def fill (s : St Γ) (sd : Dig → Serial → Place Γ → Sd) (pad : Dig → Serial → Place Γ → Cells)
    (cover : Dig → Place Γ → Place Γ → Option Sd) : St Γ := { s with sd, pad, cover }
/-- The state of stage 3 from that of stage 4 and the two tables. -/
def lift (C : Finset (Party Γ)) (key : KeyOnly.Public) (l : Ledger Γ) (s : St Γ) (U : Sds Γ) (V : Covers Γ) : St Γ :=
  fill s (sdOf l U (coverOf C l V)) (padOf key l s) (coverOf C l V)
/-- The mean over both tables. -/
def both (g : Sds Γ → Covers Γ → ℝ≥0∞) : ℝ≥0∞ := mean (unif (Sds Γ)) fun U => mean (unif (Covers Γ)) fun V => g U V
def kernel (C : Finset (Party Γ)) (key : KeyOnly.Public) (t : Whole Γ) : PMF (Whole Γ) :=
  (unif (Sds Γ)).bind fun U => (unif (Covers Γ)).map fun V => ((t.1.1, t.1.2.1, lift C key t.1.1 t.1.2.2 U V), t.2)
theorem mean_kernel (C : Finset (Party Γ)) (key : KeyOnly.Public) (t : Whole Γ) (g : Whole Γ → ℝ≥0∞) :
    mean (kernel C key t) g = both fun U V => g ((t.1.1, t.1.2.1, lift C key t.1.1 t.1.2.2 U V), t.2) := by
  simp only [kernel, mean_bind, mean_map, both]

end Pingo.Game.Replies
