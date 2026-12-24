import Glaze.Joined.Statement.Honest
import Glaze.Joined.Statement.List
import Glaze.Counted.Statement.Rules
/-! # Glaze, joined and counted: witnesses and controls on the rules

The words of Lemma B1 of proofs/glaze-counted.md can be met in the game, and a claim fails where one of four rules is dropped: the drop on a lane, the early
mark, the test on the count of marks and the test of the ledger. The tests on `A` and on the
size of a set, `Closes` and the two clauses of `Counts` on `Q_e` have no control. All runs have one honest member `x` in the set, so none shows the cycle in the proof of part (c). The release runs on the rows 211 to 213 of the joined form, and not on a row of
Table 2 of that file. No rate is shown. -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {κ : Count} {α : Type}

/-- A listed set of `T` members and a request that the rules admit. -/
def Admits (κ : Count) (S : Finset (Party Γ.ρ)) (B : Order Γ) : Prop :=
  #S = Γ.ρ.T ∧ #S = B.line.T' ∧ Γ.Δ.listed S B.row ∧ B.size < 2 ^ 16 ∧ 1 ≤ B.blocks ∧ B.size ≤ κ.most ∧ 0 < κ.pools
abbrev Moves (Γ : Setting) (κ : Count) := Prog (Move (counted Γ κ)) Move.Reply
def move (y : Move (counted Γ κ)) : Moves Γ κ Unit := (fun _ => ()) <$> call y
variable (x : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (B : Order Γ)
def send (y : Joined.In Γ) : Moves Γ κ Unit := move (.step x 0 (.inr (.step y)))
/-- `x` approves a message. It joins a pool, the others enter nothing, and the network asks for the toss. It commits and binds a block. -/
def approving (k : Public) : Moves Γ κ Unit := move (.step x 0 (.inl (.sign ⟨holding k, S, [], ()⟩)))
def tossing (id : Sid) : Moves Γ κ Unit := do
  send x (.join id S B); (S.erase x).toList.forM fun l => move (.ideal (some l) (.enter id fun _ => none)); move (.ideal none (.toss id 0 0)); send x (.ready id)
def binding (id : Sid) (b : ℕ) : Moves Γ κ Unit := do send x (.commit id b); send x (.reveal id b 0)
/-- **A block waits, and with no drop two blocks of a lane wait**, on each path and in both forms. -/
def TwoWait : Prop := ∀ (Γ : Setting) κ S (B : Order Γ) x id, Admits κ S B → x ∈ S → 0 < κ.lanes → κ.lanes < B.blocks →
  Leaves (fun r => Waits r.2 id κ.lanes ∧ (Waits r.2 id 0 ↔ ¬ κ.drops))
    ((model Γ κ).play (S.erase x) fun y => do approving x S y.1.1; tossing x S B id; binding x id 0; binding x id κ.lanes)
/-- **One pool for a set.** The first pool is tossed and has a complete block. The second one is tossed in the late form, where the mark bounds no toss. It has a complete block only with no test on the count. -/
def TwoPools : Prop := ∀ (Γ : Setting) κ S (B : Order Γ) x id id', Admits κ S B → x ∈ S → id ≠ id' → κ.pools = 1 →
  Leaves (fun r => TossShown r.2 id ∧ Complete r.2 id 0 ∧ (TossShown r.2 id' ↔ ¬ κ.early ∨ ¬ κ.limits) ∧ (Complete r.2 id' 0 ↔ ¬ κ.limits))
    ((model Γ κ).play (S.erase x) fun y => do approving x S y.1.1; tossing x S B id; tossing x S B id'; binding x id 0; binding x id' 0)

/-- A network of the joined form, in the game with counts. -/
def lifted (A : Adversary (scheme Γ) α) : Adversary (counted Γ κ) α := fun x => (A (x.1, fun i => (x.2 i).map (·.1))).via fun
  | .oracle z => call (Q := Move (counted Γ κ)) (.oracle z) | .step i run y => call (Q := Move (counted Γ κ)) (.step i run (y.map id .step))
  | .ideal c y => call (Q := Move (counted Γ κ)) (.ideal c y) | .corrupt _ => pure none
/-- **A release comes** with a positive chance under all rules, on a line of the joined form with `T` signers, if the ledger holds one charge. **Control.** With no test it also comes at `U = 0`, where `Q_r` is zero. -/
def Releases : Prop := ∀ (Γ : Setting) R Z tail fail κ (J : Job Γ) x, Γ.OnLines → Γ.Sound R → Chances J.B.line Γ.R Z tail fail → fail ≤ 1 / 2 → Admits κ J.S J.B → J.B.blocks = 1 → x ∈ J.S →
  (κ.tests → 557 ≤ κ.bound) → 0 < (model Γ κ).adv (world Γ).env (J.S.erase x) (fun _ g => pure (∃ y, Released g J.id 0 y)) (lifted J.network)
/-- **The premises are met** on each of the rows 211 to 213, by a list with its tests and the cut of key generation, with the counts of row 171. -/
def Met : Prop := ∀ r ∈ [211, 212, 213], ∃ ρ, ∃ l : Listing ρ, ∀ heavy, let Γ := l.setting ρ.cut (l.tests ρ.cut) heavy; let κ : Count := { early := true, pools := 1, most := 8190, lanes := 2, bound := 22900 }
  Γ.OnLines ∧ (∃ R, Γ.Sound R) ∧ (Γ.line r).number = r ∧ (∃ Z tail, Chances (Γ.line r) Γ.R Z tail (1 / 2)) ∧ ∃ S, S.Nonempty ∧ Admits (Γ := Γ) κ S ⟨1, r, 0, []⟩ ∧ Admits (Γ := Γ) κ S ⟨3, r, 0, []⟩

end Glaze.Game.Joined.Counted
