import Refine.GlazeLasting.Statement.Values
import Refine.MoulinUnaided.Statement.Wire
/-! # What a task fixes of a session, and the fields of its steps (section 6 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Rust glaze_lasting Classical
open MoulinUnaided.Wire (Field Form Route)

/-- For each slot whether its square opens, the groups of Check and their lanes. -/
structure Plan where
  opened : List Bool
  (groups lanes : ℕ)
def planOf (p : session.Plan) : Plan := ⟨p.opened.val, p.groups.val, p.lanes.val⟩
/-- The steps that send fields. -/
inductive Move | upload | project | early | multiply
/-- The bits bt of a share of a product among s signers. -/
def productBits (s : ℕ) : ℕ := 40 + Nat.clog 2 (15 * s + 1) + if s = 2 ∨ s = 4 then 1 else 0

namespace Plan
variable (p : Plan)
def n : ℕ := p.opened.length
def Fits : Prop := 0 < p.n ∧ 256 ∣ p.n ∧ p.n ≤ 16384 ∧ p.groups ≤ 64 ∧ (p.lanes = 3 ∨ p.lanes = 5)
/-- The first fresh value of a group, the count of fresh rows, and the place of cover e of a group. The cover of the early test has the place rows. -/
def first (group : ℕ) : ℕ := 48 + 2 * p.lanes * group
def rows : ℕ := (p.first p.groups + 11) / 12
def cover (group e : ℕ) : ℕ := p.rows + 1 + 2 * group + e
/-- The places of the stream of a leaf, and the pads toward one member. -/
def places : ℕ := p.cover p.groups 0
def pads : ℕ := 1 + 2 * p.lanes * p.groups
/-- The slots whose squares open, and the hidden slots that return to a place among s. -/
def shown : List ℕ := (List.range p.n).filter (p.opened[·]!)
def hidden (place s : ℕ) : List ℕ := (List.range p.n).filter fun i => !p.opened[i]! ∧ i % s = place
def field (r : Route) (f : Form) : Field := ⟨r, [f], [f], .signers, .signers⟩
def fields (s : ℕ) : Move → List Field
  | .upload => [field .summed ⟨p.n, 75, 0⟩, field .handed (.bytes ((132 * (31 * p.rows + 9) + 7) / 8 + 32))]
  | .project => [field .summed ⟨48, 73, 0⟩]
  | .early => [field .handed (.bytes 476)]
  | .multiply => [field (.products p.shown.length ((List.range s).map fun j => (p.hidden j s).length)) ⟨p.n, productBits s, 2 ^ productBits s⟩]
end Plan

end Refine.GlazeLasting
