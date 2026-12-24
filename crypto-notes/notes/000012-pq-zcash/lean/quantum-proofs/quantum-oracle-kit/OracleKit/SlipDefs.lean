import OracleKit.Games
import OracleKit.Runs
import OracleKit.ViewDefs
/-! Open calls that may land on a closed point. Definitions only. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y] (a : X)

/-- Close and call a, then make an open call at a uniform point. If halt, the run stops with label none where that point is a. -/
def slip (halt : Prop) : One X Y := .close {a} ⨾ callAt a (.step (.draw (@unif X _ ⟨a⟩)) fun x =>
  if halt ∧ x = a then .note none ⨾ .stop else askAt x ⨾ .stop)

variable {M S : Type} {n T : ℕ} [Fintype M] [Fintype S] [Nonempty S] (pt : S ↪ X)
  (V : Y → Fin (T + 1) → Matrix (M × (Fin n → Y)) (M × (Fin n → Y)) ℂ) (hV : ∀ y c, (V y c)ᴴ * V y c = 1)
  (inp : Y → M → Fin n → Option X) (f : St Y M n T → X) (j : Fin n)
/-- The attacker, who is shown y, applies a unitary, makes a round and names a point. -/
def probe (y : Y) (k : X → Prog X Y M Bool n T) : Prog X Y M Bool n T :=
  .act (V y) (hV y) ⨾ .round (inp y) ⨾ .step (.read X f) k
def askOpen (x : X) : Op X Y M Bool n T := .round fun _ i => if i = j then some x else none
/-- A commitment, after which the challenger queries the point that the attacker names. -/
def unguarded : Prog X Y M Bool n T := commit pt (fun y => probe V hV inp f y fun x => askOpen j x ⨾ .stop) fun _ _ => .stop
/-- The same, halted where that point is the closed one. -/
def guarded : Prog X Y M Bool n T := .step (salt pt) fun s => .step (.call (pt s)) fun y => probe V hV inp f y fun x =>
  if x = pt s then .note true ⨾ .stop else askOpen j x ⨾ .release {pt s} ⨾ .stop

end OracleKit
