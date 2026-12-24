import Block.Requests.Joined.Statement
import Block.Joined.Proof.Toss.Top
/-! # The state of the game after the final check, with and without the list of coins -/
noncomputable section
namespace Block.Listed.Toss
open Block.Joined
open Block.Requests (τ' rounds' State lists model' protocol' forgery' unlist)
open Block.Joined.Toss
open Common Common.Threshold Moulin Classical
open MoulinBlock.Engine (Tossed)
open Block.Joined.Layout (signsOf)
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} {Q : Caps}

abbrev St (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) := (Config (lists Q) × Lives) × Tossed (Z.setup C R)
def prep (w : St Q Z C R) : Prep := w.1.1.shared.1.1
def setCoins (L : List (ℕ × kit.Pub)) (w : St Q Z C R) : St Q Z C R :=
  (({ w.1.1 with shared := (({ prep w with coins := L }, w.1.1.shared.1.2), w.1.1.shared.2) }, w.1.2), w.2)
def forget (w : St Q Z C R) : St Q Z C R := setCoins [] w
/-- The calls that do not read the list of coins, and a final call whose block has its coin there. -/
def Calm (L : List (ℕ × kit.Pub)) : (face Q Z C R).Q → Prop
  | .inl (.ideal _ (.inl (.coin _))) => False
  | .inr (some v, .final a _ _) => a.t.kind matches .batch .. → L.lookup v.sid = some (signsOf a.signs)
  | _ => True
end Block.Listed.Toss
