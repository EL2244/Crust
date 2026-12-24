import MoulinMajority.Sealed.OnBytes.Statement
/-! # The sealed game on bytes: no copy and no repeated draw

The bounds of `OnBytes/Statement` count a win only within the budget on forks. Here the budget is not asked. The network still names the period and the seed of each draw, and so knows
them. Runs count in which it copies no process and names no period and seed twice at one machine. The chance of a fork in such a run is at most the terms for collisions of hashes and nonces, hidden keys, equal secrets and guessed tags, so a forgery or a right secret
costs what it costs within the budget, plus these terms once more.

Limits. Those of `OnBytes/Statement`, but for the budget. A caller with uniform seeds repeats one with chance at most M^2 / 2^513, which is not added here. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Common Common.Threshold
open MoulinMajority.Sessions (types)
variable {G : Setup} {V α : Type} {N : Setting G V}

/-- The periods and seeds that the network has named at machine i. -/
def draws (w : Log (onBytes N)) (i : Party G) : List (ℕ × Dig) := w.events.filterMap fun
  | .step j _ (.inr (.open _ _ period seed)) _ _ => if j = i then some (period, seed) else none
  | _ => none
/-- No process was copied, and no machine got one period and seed twice. -/
def Once (w : Log (onBytes N)) : Prop := (∀ i run p p' y notes, .step i run (.inr (.copy p p')) y notes ∉ w.events) ∧ ∀ i, (draws w i).Nodup
/-- The steps of some party under some identifier do not lie on one line. -/
def Forks {D : Form G V} (w : Log (layered D)) : Prop := ∃ j rid, ¬ (ages w j rid).Nodup
variable (N)
/-- The chance of a fork with no copy and no repeated draw. -/
def forkOnce (A : Threshold.Adversary (onBytes N) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law G)) G.corrupt (fun _ g => pure (Once g.log ∧ Forks (asRead g).log)) A
/-- The chance of reaching a goal with no copy and no repeated draw, within the budget or not. -/
def reachOnce (win : Goal (layered N.form) α) (A : Threshold.Adversary (onBytes N) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => do pure ((← (win a (asRead g)).via N.oracle) ∧ Once g.log)) A
/-- Searches for pair keys, hedges and draws, and under the root equal secrets, guessed tags and collisions of hashes and nonces. -/
def forkRoot (v : Gains) (G : Setup) (M : ℕ) : ℝ := 3 * v.hideX 1 (own G M) (secrets G M / 2 ^ 512)
def forkTerm (v : Gains) (G : Setup) (M : ℕ) : ℝ := 3 * v.hideE 1 (own G M) (secrets G M / 2 ^ 512) + 3 * secrets G M ^ 2 / 2 ^ 513 + M * G.n / 2 ^ 256 +
  v.collide 1 (own G M) (1 / 2 ^ 512)
/-- A fork is rare: against n classical calls, and against n calls in superposition in d layers and h classical calls. -/
def ForkRare : Prop := ∀ (G : Setup) (V α : Type) (N : Setting G V) M, G.Ok → N.Apart →
  (∀ n (A : Threshold.Adversary (onBytes N) α), (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
    forkOnce N A ≤ forkTerm (.counted (n + 4 * M)) G M + 1 / 2 ^ 2000) ∧
  ∀ n d h (A : Threshold.Adversary (onBytes N) α), (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
    let v := (Gains.quantum n d h).under (· + 1) (4 * M); forkOnce N A ≤ (forkRoot v G M + √(forkTerm v G M)) ^ 2 + 1 / 2 ^ 2000
/-- Each goal is reached within the budget, or by a fork. -/
def OnceWithin : Prop := ∀ (G : Setup) (V α : Type) (N : Setting G V) (win : Goal (layered N.form) α) A, G.Ok → reachOnce N win A ≤ reach N win A + forkOnce N A
end MoulinMajority.Sealed.OnBytes
