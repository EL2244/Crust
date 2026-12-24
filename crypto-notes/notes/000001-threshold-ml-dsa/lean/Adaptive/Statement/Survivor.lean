import Mathlib

/-!
# One survivor for each session: the hybrid argument

Sessions of a preprocessing engine are ranked as a run of the game goes on. When a session is
ranked, a *rule* decides whether the challenger redraws its hidden totals. All else in the game
(adversary, honest parties, oracles) is a function of the coins `ω` and of these decisions. The
claim bounds the game with no redraw by the game that redraws all sessions, from one hypothesis
for each *run* (one honest party's part in a session): the engine's security against all parties
but the owner of that run.
-/

namespace Adaptive.Survivor

open Finset

variable {Ω Sess Run : Type}

/-- The ranked sessions so far, oldest first, each with the decision to redraw it or not. -/
abbrev Trace (Sess : Type) := List (Sess × Bool)

/-- A rule decides on a session that is ranked now. -/
abbrev Rule (Sess : Type) := Trace Sess → Sess → Bool

/-- The game, but for the rule. -/
structure Game (Ω Sess Run : Type) where
  /-- the weight of the coins -/
  weight : Ω → ℝ
  /-- the session that is ranked next, if any -/
  next : Ω → Trace Sess → Option Sess
  /-- the run is a part of the session -/
  part : Run → Sess → Bool
  /-- the adversary wins -/
  win : Ω → Trace Sess → Bool
  /-- at the end, the run of a party that was never corrupted, in the session of a given rank -/
  survivor : Ω → Trace Sess → ℕ → Run

/-- The trace after at most `k` rankings. -/
def Game.trace (G : Game Ω Sess Run) (ρ : Rule Sess) (ω : Ω) : ℕ → Trace Sess
  | 0 => []
  | k + 1 =>
    let tr := G.trace ρ ω k
    match G.next ω tr with
    | none => tr
    | some s => tr ++ [(s, ρ tr s)]

/-- Redraw the first `b` sessions. -/
def first (b : ℕ) : Rule Sess := fun tr _ => decide (tr.length < b)

/-- Redraw the sessions that are ranked before the session of the run `r`. -/
def Game.before (G : Game Ω Sess Run) (r : Run) : Rule Sess :=
  fun tr s => !(tr.any fun e => G.part r e.1) && !G.part r s

/-- Redraw these and the session of `r` too. -/
def Game.upTo (G : Game Ω Sess Run) (r : Run) : Rule Sess :=
  fun tr _ => !(tr.any fun e => G.part r e.1)

/-- No session of rank under `i` holds the run `r`, and the session of rank `i`, if any, does. -/
def Game.At (G : Game Ω Sess Run) (i : ℕ) (r : Run) (tr : Trace Sess) : Prop :=
  (∀ j (hj : j < tr.length), j < i → G.part r tr[j].1 = false) ∧
    ∀ hi : i < tr.length, G.part r tr[i].1 = true

/-- The adversary wins, and `r` is the survivor's run in the session of rank `i`. -/
def Game.Cell (G : Game Ω Sess Run) (i : ℕ) (r : Run) (ω : Ω) (tr : Trace Sess) : Prop :=
  G.win ω tr = true ∧ i < tr.length ∧ G.At i r tr ∧ G.survivor ω tr i = r

open Classical in
/-- The chance of an event under a rule, with at most `B` ranked sessions. -/
noncomputable def Game.chance [Fintype Ω] (G : Game Ω Sess Run) (B : ℕ) (ρ : Rule Sess)
    (E : Ω → Trace Sess → Prop) : ℝ :=
  ∑ ω, if E ω (G.trace ρ ω B) then G.weight ω else 0

/-- **One survivor for each session.** The hypothesis for the run `r` is what a reduction to the
engine's security gives: it plays the two games that differ in the session of `r` alone, and at
the end it outputs 1 with chance `w i` if the adversary won and `r` is the survivor's run at rank
`i`. The engine's error `ε` is paid once for each run, with no guess of the corrupt set.

This is the telescoping step alone: the inequality for each run is a hypothesis, and the claim holds no reduction that gives it. The factor `F ^ B` says something only when `B * log F` is
small, as at `log F = 2 ^ (-75)` and `B = 2 ^ 64`. At `F = 1 + 2 ^ (-20)` and `B = 2 ^ 30` it is
about `2 ^ 1477`, and the bound is empty. -/
def Claim : Prop :=
  ∀ (Ω Sess Run : Type) [Fintype Ω] [Fintype Run] (G : Game Ω Sess Run) (B : ℕ) (F ε : ℝ),
    1 ≤ F → (∀ ω, 0 ≤ G.weight ω) →
    (∀ ρ ω i, i < (G.trace ρ ω B).length →
      G.At i (G.survivor ω (G.trace ρ ω B) i) (G.trace ρ ω B)) →
    (∀ (r : Run) (w : ℕ → ℝ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ∑ i ∈ range B, w i * G.chance B (G.before r) (G.Cell i r) ≤
        F * ∑ i ∈ range B, w i * G.chance B (G.upTo r) (G.Cell i r) + ε) →
    G.chance B (first 0) (fun ω tr => G.win ω tr = true) ≤
      F ^ B * (G.chance B (first B) (fun ω tr => G.win ω tr = true) + Fintype.card Run * ε)

end Adaptive.Survivor
