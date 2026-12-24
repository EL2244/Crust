import Seed.OwnKeys.Statement.Game
import Seed.OwnKeys.Statement.Late
/-! # Late release in the secrecy game: a sealed message stays secret until its view has a certificate

The game of one view u, played on a log of votes. The adversary has the moves of Seed.OwnKeys.Statement.Game, with two
changes: it corrupts at most f parties in all, adaptively, and it fixes a table at any threshold above f. It also schedules
votes on all views. A corrupt party casts any vote. An honest party casts each vote that the adversary names and the
rule admits, and a vote that carries u shows its release. No move is refused for the number of releases shown. The
adversary's answer counts only if u has no certificate at the end. Signatures are ideal and are not replayed from
another chain or epoch, as in Seed.OwnKeys.Statement.Late. -/
noncomputable section
namespace Seed.OwnKeys.Timed
open Classical Common Finset Late

/-- A move of a game with calls Q, or a vote. -/
inductive Call (N : ℕ) (Q : Type) | play (c : Q) | vote (v : Vote N)
variable {N : ℕ} {Q Ω F V W L Lb Sd EK DK C : Type} {R : Q → Type}
abbrev Call.Reply (R : Q → Type) (W : Type) : Call N Q → Type | .play c => R c | .vote _ => Option W
/-- The calls that p marks. Votes are free. -/
def Call.marked (p : Q → Bool) : Call N Q → Bool | .play c => p c | .vote _ => false
/-- The rule of late release for one honest vote v after the votes of log: the clause of Late.Ruled. -/
def Obeys (T : ℕ) (log : List (Vote N)) (v : Vote N) : Prop := match v.kind with
  | .finalize => Certified T log v.view
  | _ => v.view = 0 ∨ Certified T log (v.view - 1) ∨ Certified T log v.view

/-- One move, if honest parties vote by rule. step and answer are those of the game under the votes, and the set opened
of its state holds the corrupt parties. -/
def move (rule : List (Vote N) → Vote N → Prop) (u : ℕ) (step : Q → State N W Lb EK → State N W Lb EK)
    (answer : State N W Lb EK → (c : Q) → R c) (release : Fin N → W) :
    (c : Call N Q) → State N W Lb EK × List (Vote N) → c.Reply R W × State N W Lb EK × List (Vote N)
  | .play c, s => (answer (step c s.1) c, step c s.1, s.2)
  | .vote v, s => if v.party ∈ s.1.opened then (none, s.1, v :: s.2)
      else if rule s.2 v then (if v.Carries u then some (release v.party) else none, s.1, v :: s.2) else (none, s)
/-- The chance that 𝒜 returns true and u has no certificate of T votes. -/
def closed [Fintype Ω] [Nonempty Ω] (rule : List (Vote N) → Vote N → Prop) (T u : ℕ)
    (step : Q → State N W Lb EK → State N W Lb EK) (answer : Ω → State N W Lb EK → (c : Q) → R c)
    (release : Ω → Fin N → W) (𝒜 : Prog (Call N Q) (Call.Reply R W) Bool) : ℝ :=
  chance (fun ω => move rule u step (answer ω) (release ω)) ({}, []) 𝒜 fun b _ s => b ∧ ¬ Certified T s.2 u
/-- The reduction to the game under the votes, whose rules are inner. It runs 𝒜 once, keeps the log, shows no release
in a vote, passes each move on unless own answers it, and returns false if u has a certificate. -/
def reduction (T u : ℕ) (inner : Q → State N W Lb EK → State N W Lb EK) (own : (c : Q) → State N W Lb EK → Option (R c))
    (𝒜 : Prog (Call N Q) (Call.Reply R W) Bool) : Prog Q R Bool :=
  (fun r => r.1 && decide (¬ Certified T r.2.2 u)) <$> 𝒜.serve (fun c (s : State N W Lb EK × List (Vote N)) => match c with
      | .play c => (own c s.1).elim ((fun a => (a, inner c s.1, s.2)) <$> call c) fun a => pure (a, s)
      | .vote v => pure (none, s.1, if v.party ∈ s.1.opened ∨ Obeys T s.2 v then v :: s.2 else s.2)) ({}, [])

/-- The rules of the model's game, with a bound f on corrupt parties in place of the test Few. -/
def step (f : ℕ) : OwnKeys.Call N V W L Lb EK C → State N W Lb EK → State N W Lb EK
  | .corrupt j, s => if #(insert j s.opened) ≤ f then {s with opened := insert j s.opened} else s
  | .fix tb t, s => if f < t ∧ s.table = none ∧ ∃ a ∈ s.salt, ∀ j,
      (tb j = .own → j ∉ a.2) ∧ ∀ e, tb j = .other e → j ∈ s.opened then {s with table := some (tb, t)} else s
  | c, s => c.step s
/-- The two moves that step refuses and the reduction therefore answers itself. -/
def refused (f : ℕ) : (c : OwnKeys.Call N V W L Lb EK C) → State N W Lb EK → Option (c.Reply Sd)
  | .corrupt j, s => if #(insert j s.opened) ≤ f then none else some none
  | .fix _ t, _ => if f < t then none else some ()
  | _, _ => none

abbrev Adversary (N : ℕ) (V W L Lb Sd EK C : Type) :=
  Prog (Call N (OwnKeys.Call N V W L Lb EK C)) (Call.Reply (OwnKeys.Call.Reply Sd) W) Bool
variable [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]
/-- The chance of an answer true that counts, when the challenge follows the bit β. -/
def guess (rule : List (Vote N) → Vote N → Prop) (T f u : ℕ) (𝒜 : Adversary N V W L Lb Sd EK C) (β : Bool) : ℝ :=
  closed rule T u (step f) (fun (d : (Fin N → W) × V × Hashes N V W L Lb Sd C) => answer x k β d.1 d.2.1 d.2.2)
    (fun d => d.1) 𝒜

/-- Secrecy until the certificate. With at most f < T corrupt parties and honest votes that obey the rule, the bound of
Hidden holds at the reduction, for q calls of the oracles and verdicts and any number of votes. -/
def HiddenUntil : Prop := (∀ j, x j ≠ 0) → ∀ (T f u : ℕ), f < T → ∀ (𝒜 : Adversary N V W L Lb Sd EK C) (q : ℕ),
  𝒜.Calls (Call.marked (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .verdict ..)) q →
    let ℬ := reduction T u OwnKeys.Call.step (refused f) 𝒜
    |guess x k (Obeys T) T f u 𝒜 true - guess x k (Obeys T) T f u 𝒜 false| ≤
      ∑ j, (k.cca (toCca x k ℬ j) true - k.cca (toCca x k ℬ j) false) + N * k.fails +
        3 * N * q / Fintype.card W + q / Fintype.card V + (q + Fintype.card V) / Fintype.card L
end Seed.OwnKeys.Timed
