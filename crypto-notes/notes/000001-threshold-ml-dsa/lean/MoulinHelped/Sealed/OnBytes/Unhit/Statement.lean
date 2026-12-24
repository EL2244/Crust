import MoulinHelped.Sealed.OnBytes.Statement
/-! # The sealed game of helped Moulin on bytes with no copy and no repeated draw

The bounds of `OnBytes/Statement` count a win only within the budget. Here the budget leaves the goal. The adversary still names each draw, but it copies no process and names
no period and seed twice at one machine, as in Theorem A of proofs/resets-moulin-majority.md. Then no honest party forks, but for a collision among the first 64 bytes of Hash, XOF and PRF,
so each goal is reached at most that much more often than within the budget. The condition is read on the record of the run, so it may also hold by chance, as for fresh seeds. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Common Common.Threshold
variable {G : Setup} {V α : Type} {N : Setting G V}

/-- The periods and seeds of the starts that machine i was asked for. -/
def draws (w : Log (onBytes N)) (i : Party G) : List (Fin (2 ^ 64) × Dig) := w.events.filterMap fun
  | .step j _ (.inr (.open _ _ period seed)) _ _ => if j = i then some (period, seed) else none
  | _ => none
/-- No process was copied, and no machine was given one period and seed twice. -/
def Unhit (w : Log (onBytes N)) : Prop := (∀ i run p p' y notes, .step i run (.inr (.copy p p')) y notes ∉ w.events) ∧ ∀ i, (draws w i).Nodup
variable (N)
/-- The chance of reaching a goal in such a run, within the budget or not. -/
def reachUnhit (win : Goal (layered N.form) α) (A : Threshold.Adversary (onBytes N) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => do pure ((← (win a (asRead g)).via N.oracle) ∧ Unhit g.log)) A
/-- A bound on the calls of Hash, XOF and PRF in M steps. -/
def hashed (G : Setup) (M : ℕ) : ℕ := (2 ^ 9 * G.n + 2 ^ 17) * M
/-- For each goal, and each adversary with the gains v and M steps. -/
def UnhitBorne : Prop := ∀ (G : Setup) (V α : Type) (N : Setting G V) (win : Goal (layered N.form) α) A (v : Gains) M, G.Ok → N.Apart →
  v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M → reachUnhit N win A ≤ reach N win A + v.collide 1 (hashed G M) (1 / 2 ^ 512)
end MoulinHelped.Sealed.OnBytes
