import Quantum.Lift.Statement.Recipe
import Quantum.Lift.Statement.Further
import Quantum.Textbook.Statement
/-! # Controls: the counts of a quantum adversary are met exactly, and a lift cannot lower them

A claim on a reduction says that its circuit keeps within counts, so no proof fails if a count is looser than its words. Here one small
adversary meets each form of the counts at one point and fails it below, and each form of a lift needs the adversary's queries and layers. -/
noncomputable section
namespace Quantum.Floors
open Classical Common Common.KeyOnly
variable {I Q α : Type} {R : Q → Type}

/-- Two slots over one input, with a bit as answer. -/
abbrev two : Regs := { X := Unit, V := ZMod 2, W := Unit, K := 2 }
def ground (z : two.Basis) : ℂ := if z = (fun _ => (), 0, ()) then 1 else 0
/-- A layer on both slots and then, after a measurement with one outcome, a layer on one slot, each with the routine `f`. -/
def twice (f : Prog Q R (ZMod 2)) (a : α) : Attacker I Q R α :=
  ⟨two, ground, fun _ => .layer {0, 1} (fun _ => f) (.act 0 (fun _ => 1) fun _ => .layer {0} (fun _ => f) (.ret a))⟩
abbrev Bit (_ : Bool) := ZMod 2
/-- It draws a bit, sends a message (`false`), calls the oracle (`true`) once or twice as the bit says, and then runs the two layers. -/
def mixed (f : Prog Bool Bit (ZMod 2)) : Attacker Unit Bool Bit Unit := ⟨two, ground, fun i => .draw (unif Bool) fun b => .ask false fun _ => .ask true fun _ =>
  if b then .ask true fun _ => (twice f ()).tree i else (twice f ()).tree i⟩
/-- **Exact counts.** Three slots, two layers and two classical calls, where the message counts only if it is marked. A routine of two calls
needs `j = 2` and is no query of the usual model. -/
def Exact : Prop := ∀ j q d h, let one : Prog Bool Bit (ZMod 2) := call true; let both := one >>= fun _ => one
  ((mixed one).Caps id j q d h ↔ 1 ≤ j ∧ 3 ≤ q ∧ 2 ≤ d ∧ 2 ≤ h) ∧ ((mixed both).Caps id j q d h ↔ 2 ≤ j ∧ 3 ≤ q ∧ 2 ≤ d ∧ 2 ≤ h) ∧
  ((mixed one).Usual id (fun _ r => r) q d h ↔ 3 ≤ q ∧ 2 ≤ d ∧ 2 ≤ h) ∧ ¬ (mixed both).Usual id (fun _ r => r) q d h ∧
  ¬ (mixed both).Meets id (Known id fun _ r => r) q d h ∧ ((mixed one).Within id (Law.Plain id · j) q d h ↔ 1 ≤ j ∧ 3 ≤ q ∧ 2 ≤ d ∧ 2 ≤ h) ∧
  (Textbook.Queries (mixed one) q d h ↔ 3 ≤ q ∧ 2 ≤ d ∧ 3 ≤ h) ∧ ¬ Textbook.Queries (mixed both) q d h
/-- **A lift keeps the queries and layers,** whatever the reduction is, where calls below have answers. So do the forms for solvers and for
many keys. -/
def Kept : Prop := (∀ (I J Q G α β : Type) (R : Q → Type) (RG : G → Type) [Nonempty J] [∀ y, Nonempty (RG y)] f (a : α)
    (F : (I → Prog Q R α) → J → Prog G RG β) c ok q d n, Lifts F (twice f a) c ok q d n → 3 ≤ q ∧ 2 ≤ d) ∧
  (∀ (F : Signer) f a code q d h sim, SolversQuantum (F := F) (twice f a) code q d h sim → 3 ≤ q ∧ 2 ≤ d) ∧
  ∀ (I P Q α : Type) (RP : P → Type) (R : Q → Type) [∀ y, Nonempty (R y)] (Γ : SigScheme Q R) [Nonempty Γ.PK] [Nonempty Γ.Sig] F c f (a : α) enc q d n N,
    (∀ pk, Law.Calls Sum.isLeft (c.first pk) n) → Forges Γ (I := I) (RP := RP) F c (twice f a) enc q d n N → 3 ≤ q ∧ 2 ≤ d
/-- The reduction that makes `k` calls of its own and then runs the adversary. -/
def late : ℕ → (Unit → Prog Bool Bit Unit) → Unit → Prog Bool Bit Unit | 0, p, i => p i | k + 1, p, i => .ask true fun _ => late k p i
/-- **A lift counts the reduction's own calls.** -/
def Own : Prop := ∀ k n, Lifts (late k) (twice (call true) ()) id (Law.Plain id · 1) 3 2 n ↔ k ≤ n
/-- **The gains at the counts of the notes,** `2^128` queries in `2^64` layers and `2^128` classical calls, behind a relay with `2^80` calls of its own. -/
def Sizes : Prop := ∀ v ∈ [Gains.quantum (2 ^ 128) (2 ^ 64) (2 ^ 128), sharp (2 ^ 128) (2 ^ 64) (2 ^ 128)], let n := 2 ^ 80
  v.hideX 1 n (1 / 2 ^ 384) ≤ 1 / 2 ^ 95 ∧ v.hideE 1 n (1 / 2 ^ 384) ≤ 1 / 2 ^ 255 ∧ v.search 1 n (1 / 2 ^ 384) ≤ 1 / 2 ^ 189 ∧
  v.freshX 1 n (2 ^ 64) (1 / 2 ^ 512) ≤ 1 / 2 ^ 159 ∧ v.freshE 1 n (2 ^ 64) (1 / 2 ^ 512) ≤ 1 / 2 ^ 318 ∧ v.factor 1 n (2 ^ 512) ≤ 1 / 2 ^ 121
/-- The same for a classical program with `2^128` calls. -/
def ClassicalSizes : Prop := let v := Gains.counted (2 ^ 128); let n := 2 ^ 80
  v.hideX 1 n (1 / 2 ^ 256) = 0 ∧ v.hideE 1 n (1 / 2 ^ 256) ≤ 1 / 2 ^ 127 ∧ v.search 1 n (1 / 2 ^ 256) ≤ 1 / 2 ^ 127 ∧ v.collide 1 n (1 / 2 ^ 384) ≤ 1 / 2 ^ 128 ∧
  v.freshX 1 n (2 ^ 64) (1 / 2 ^ 512) = 0 ∧ v.freshE 1 n (2 ^ 64) (1 / 2 ^ 512) ≤ 1 / 2 ^ 319 ∧ v.factor 1 n (2 ^ 384) ≤ 1 / 2 ^ 128
/-- The two steps of FIPS 204 meet the premises of `TwoSteps`, at each ranking of the challenges. -/
def StepsMet : Prop := ∀ rank, Set.BijOn rank (Set.Iio Ball.card) Ball → (fips rank).Apart ∧ (fips rank).Near Ladder.uniformBall (1 / 2 ^ 400) (1 / 2 ^ 158)
end Quantum.Floors
