import Sylvanite.Spec.Quantum
/-!
The game of Appendix H: decisional second-preimage resistance with many targets and a collection oracle.

`S`, `T`, `M` and `Y` are the seeds, tweaks, messages and hashes, and `D` holds the messages of the targets' length.
-/
open Sylvanite
namespace Upgrade.Dspr
variable (S T M Y : Type)

/-- The attacker's calls. -/
inductive Call
  /-- A query to `H`. -/
  | query (x : S × T × M)
  /-- A request for a hash under the hidden seed. -/
  | request (t : T) (m : M)
  /-- A request that is a target. -/
  | target (t : T) (m : M)
  /-- The end of the first stage. -/
  | reveal

variable {T M} in
/-- A request may be refused. -/
abbrev Answer : Call S T M → Type
  | .query _ => Y
  | .request .. | .target .. => Option Y
  | .reveal => S

/-- What the game remembers: the tweaks of all requests that it answered, the targets, and the stage. -/
structure State where
  tweaks : List T := []
  targets : List (T × M) := []
  revealed : Bool := false

/-- A classical attacker, which ends with a claim or without. -/
abbrev Attacker := Comp (Call S T M) (Answer S Y) (Option (T × M))

/-- A quantum attacker, which queries `H` in superposition with the register `G`. -/
abbrev QAttacker (G : Quantum.Reg (S × T × M)) :=
  Quantum.Prog (fun _ => Y) G (Call S T M) (Answer S Y) (Option (T × M))

variable {S T M Y} (D : Finset M)

/-- Queries are counted, and requests are free. -/
def cost : Call S T M → ℕ
  | .query _ => 1
  | _ => 0

open Classical in
/-- The answer to a call. Requests are refused in the second stage, and whenever a target's tweak would appear twice. -/
noncomputable def answer (H : S × T × M → Y) (P : S) : (c : Call S T M) → State T M → Answer S Y c × State T M
  | .query x, s => (H x, s)
  | .request t m, s =>
    if s.revealed ∨ ∃ m', (t, m') ∈ s.targets then (none, s)
    else (some (H (P, t, m)), { s with tweaks := t :: s.tweaks })
  | .target t m, s =>
    if s.revealed ∨ t ∈ s.tweaks ∨ m ∉ D then (none, s)
    else (some (H (P, t, m)), { s with tweaks := t :: s.tweaks, targets := (t, m) :: s.targets })
  | .reveal, s => (P, { s with revealed := true })

/-- No other message of the length of `m` has its hash. -/
def Lone (H : S × T × M → Y) (P : S) (t : T) (m : M) : Prop :=
  ∀ m' ∈ D, H (P, t, m') = H (P, t, m) → m' = m

variable [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]

open Classical in
/-- The game. It returns `some true` for a right claim, `some false` for a wrong one, and `none` if no target is claimed. -/
noncomputable def game (A : Attacker S T M Y) : PMF (Option Bool) := do
  let H ← PMF.uniformOfFintype (S × T × M → Y)
  let P ← PMF.uniformOfFintype S
  let (claim, s) ← A.run (fun c s => pure (answer D H P c s)) {}
  pure (claim.bind fun x => if x ∈ s.targets then some (decide (Lone D H P x.1 x.2)) else none)

/-- The probability `R` of a right claim. -/
noncomputable def right (A : Attacker S T M Y) : ℝ := (game D A (some true)).toReal

/-- The probability `W` of a wrong claim. -/
noncomputable def wrong (A : Attacker S T M Y) : ℝ := (game D A (some false)).toReal

open Classical in
/-- A quantum attacker as the game meets it. -/
noncomputable def QAttacker.den {G : Quantum.Reg (S × T × M)} (A : QAttacker S T M Y G) : Attacker S T M Y :=
  Quantum.den (fun x => Comp.ask (R := Answer S Y) (.query x)) A

end Upgrade.Dspr
