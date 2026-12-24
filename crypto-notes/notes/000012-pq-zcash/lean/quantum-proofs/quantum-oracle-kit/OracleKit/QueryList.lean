import OracleKit.Notions
/-! The list of queries, which takes the place of the database for a classical attacker. Definitions only. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

/-- For each pair of oracles, the points at which H has answered so far. -/
abbrev Log (X Y : Type) := (X → Y) → (X → Y) → Finset X
/-- The list after a step: a round adds its inputs outside Rel. -/
def Log.next (L : Log X Y) (c : Cfg X Y M C n T) (o : Op X Y M C n T) : Log X Y := fun H H' =>
  L H H' ∪ univ.filter fun x => x ∉ c.rel ∧ ∃ w, c.ψ H H' w ≠ 0 ∧ o.Hits {x} w
/-- The queries with their answers. -/
def listed (A : Finset X) (H : X → Y) : DB X Y := fun x => if x ∈ A then some (H x) else none

namespace Prog
/-- The sum over nodes and leaves, with the list of queries. -/
def sumL (f : Cfg X Y M C n T → Log X Y → Op X Y M C n T → ℝ) (g : Cfg X Y M C n T → Log X Y → ℝ) :
    Prog X Y M C n T → Cfg X Y M C n T → Log X Y → ℝ
  | stop, c, L => g c L
  | step o k, c, L => f c L o + ∑ e, (k e).sumL f g (c.next o e) (L.next c o)

variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T)
/-- The sum of the β_r: the set of an uncoined Close meets the list outside Cl. -/
def betaList : ℝ := 𝔼 H, 𝔼 H', P.sumL
  (fun c L o => wt (fun _ => ∃ Z, o = .close Z ∧ ∃ x ∈ Z \ c.cl, x ∈ L H H') (c.ψ H H')) (fun _ _ => 0) .start fun _ _ => ∅
variable (H' : X → Y) (Bad : C → DB X Y → Prop)
/-- The probability that the list is bad at the end. -/
def badList : ℝ := 𝔼 H, P.sumL (fun _ _ _ => 0)
  (fun c L => wt (fun _ => Bad c.lab (listed (L H H') H)) (c.ψ H H')) .start fun _ _ => ∅
/-- η for the list. -/
def etaList : ℝ := 𝔼 H, P.sumL (fun c L o => wt (fun _ => ¬ Bad c.lab (listed (L H H') H) ∧
  ∃ l, o = .note l ∧ Bad l (listed (L H H') H)) (c.ψ H H')) (fun _ _ => 0) .start fun _ _ => ∅
end Prog

end OracleKit
