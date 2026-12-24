import Graupel.Keygen.Program.Statement.Gives
import MoulinUnaided.Statement.EngineWhole
/-! # Graupel's key generation on the lattice engine (Game 3 of proofs/graupel-keygen.md)

Honest parties run the engine's code on the program of rounds 4 to 17. Each time the least honest party of a session of all N
parties passes the final check, the rows go to the honest parties, and a later protocol H takes them. A win is then at most as
likely as the engine's terms plus a factor near 1 times a win over the ideal engine, which draws afresh for each session. The
adversary is classical, holds the coordinator, and corrupts fewer than T parties before the game.

*The later protocol* gets the rows and nothing else: no name of the session, digest, pair key or coin key. The specification's
rounds 23 to 32 read all of these. So H stands for them only with digests, pads, echoes, streams and coins ideal, and no claim of this file
takes the step from real messages in these rounds. The ideal engine hands out any false sum that the adversary names, so these
bounds give no correctness. No claim of this file takes the step from many sessions to one, for which Theorem 1 of proofs/graupel-keygen.md pays a factor (Game 2).

*The terms* count n runs of single parties, where proofs/graupel-keygen.md guesses one run. A session passes only if n is at least the
number h of honest parties. At n = h = 128, which is one session, the terms that are no advantages come to 2 ^ -123.6 (computed),
where that file has 2 ^ -130.7. OnNetwork has 32 N terms of module-LWE with 6 samples, 2 n h with 38 samples, and 6 n of ring-LWE. Each solver runs
all of H with oracles of its own, so the terms mean something only for a feasible H whose win can be decided. The draw of the
solvers forms sk² and g_j ok as ring products on a basis, and the translator tests the simulator's accounts, whose layout is the
task's own. No claim counts this work.

OnNetwork keeps the engine's channels, echoes, tosses and reference string ideal, as MoulinUnaided.Statement.Engine says. There the
adversary may start the task that deals nothing, which is the specification's, or the task that also deals unused cells.
OnWire has the real messages of MoulinUnaided.Statement.EngineWhole for rounds 0 to 22. Pair keys, nonces, coins and the reference
string stay ideal, G is a random oracle, openings go bare, and the ranges of C3 are left out. That model reads the fixed escrow
matrices only in the task that deals. So the first session there also deals 5,901 unused cells and 1,301 wide masks and opens
a fourth toss, which the specification leaves out. The term for collisions reads whole replies, as in Fixed, and no claim bounds it on bytes. -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Common Whole
open Moulin.Engine (Setup Account Results Crs Tossed Rules nth soundnessError factor)
open MoulinUnaided.Engine (Rest Draw Consistent)
variable {α : Type} (H : Host α) (T N : ℕ) (C : Finset Party) (R : ℕ)

/-! ## The ideal engine, for any number of sessions -/
/-- The answers of the ideal engine, where each naming counts. -/
def every : (x : H.Q ⊕ Names) → H.S → Prog H.Z H.V (Tamper.Named H.R Names x × H.S)
  | .inl x, s => H.answer x s
  | .inr σ, s => do let d ← sample Drawn.law; pure ((), ← H.enter (handed N C σ d.whole) s)
def everyChance (A : H.Adversary) : ℝ := (Env.random H.ν).Pr do
  let y ← H.init
  let r ← (A y.1).serve (every H N C) y.2
  H.last r.1 r.2
/-- The protocol that takes the rows of the first session alone. -/
@[reducible] def single : Host α := { H with
  S := Bool × H.S
  init := (fun y => (y.1, false, y.2)) <$> H.init
  answer := fun x s => (fun r => (r.1, s.1, r.2)) <$> H.answer x s.2
  enter := fun x s => if s.1 then pure s else (true, ·) <$> H.enter x s.2
  last := fun a s => H.last a s.2 }
/-- For this protocol the game is that of Whole.Statement.Engine. A retry after round 22 lies outside it. -/
def First : Prop := ∀ (α : Type) (H : Host α) N C A, everyChance (single H) N C A = H.chance N C A

/-! ## The protocol on the engine -/
/-- One committee of N parties. R caps the fourth tosses and the starts of tasks that deal, and it enters no bound. -/
abbrev setup : Setup := ⟨N, R, 0, 0, 0, {j | Fin.ofNat 128 j.val ∈ C}, fun _ => 0, (·.val + 1), fun _ => T⟩
/-- The protocol H after the engine. -/
@[reducible] def rest : Rest (setup T N C R) α where
  σ := H.S
  Z := H.Z
  Q := H.Q
  I := H.I
  W := Unit
  T := Unit
  V := H.V
  R := H.R
  ν := H.ν
  init := H.init
  answer := H.answer
  takes t _ := t.old = univ
  enter _ e s := ((), ·) <$> H.enter (fun j => nth (fun i => held (unlisted (e.shares i))) j) s
  last a s := (decide ·) <$> H.last a s
def rules (n : ℕ) : Rules (setup T N C R) := ⟨n, layout⟩
variable {T N C R} in
/-- The names for the ideal engine. The rows of corrupt parties join the coordinator's term. -/
def names (a : Account (setup T N C R)) (out : Results) : Names
  | none => named a out none + ∑ c ∈ (setup T N C R).C, named a out (some c)
  | some j => nth (fun i => if i ∈ (setup T N C R).C then 0 else named a out (some i)) j
/-- The final call of the functionality as a written program: the step of the ideal engine. The solvers run this form. -/
def draw : Draw (rest H T N C R) := fun _ a _ out s => every H N C (.inr (names a out)) s

/-- The translator passes calls on, draws the fourth tosses, tests each account and names its rows. -/
def translator : (x : (rest H T N C R).Call) → Tossed (setup T N C R) →
    Prog (H.Q ⊕ Names) (Tamper.Named H.R Names) ((rest H T N C R).Reply x × Tossed (setup T N C R))
  | .inl x, w => .ask (.inl x) fun r => .ret (r, w)
  | .inr (none, .toss ρ v), w => if w.length < R then (fun g => (some g, (ρ, v, g) :: w)) <$> sample (unif _) else pure (none, w)
  | .inr (some _, .final a u out), w => if a.t.old = univ ∧ Consistent layout w a u out then
      .ask (.inr (names a out)) fun _ => .ret (some (), w) else pure (none, w)
  | .inr (some _, .toss ..), w => pure (none, w)
  | .inr (none, .final ..), w => pure (none, w)
def translate (B : H.I → Prog (rest H T N C R).Call (rest H T N C R).Reply α) : H.Adversary :=
  fun i => Prod.fst <$> (B i).serve (translator H T N C R) []
/-- The committee has T to 128 parties, and fewer than T are corrupt. -/
def Sized : Prop := 2 ≤ T ∧ T ≤ N ∧ N ≤ 128 ∧ #C < T

/-! ## On ideal channels -/
abbrev Attacker := H.I × Crs (setup T N C R) → Prog (Moulin.Engine.Move (rest H T N C R).face) Moulin.Engine.Move.Reply α
/-- The adversary over the ideal engine: the engine's simulator around A, under the translator. -/
def reduce (n : ℕ) (A : Attacker H T N C R) : H.Adversary :=
  translate H T N C R ((Moulin.Engine.simulator (F := (rest H T N C R).face) (rules T N C R n)).run A)
/-- **Game 3**, with the trapdoors of Game 2 and without its guess, for at most n runs of single parties. -/
def OnNetwork : Prop := ∀ (α : Type) (H : Host α) T N C R n (A : Attacker H T N C R), Sized T N C →
  let ρ := rules T N C R n; let P := (draw H T N C R).after layout
  (((rest H T N C R).after layout).real ρ).chance A ≤ P.trapdoorTerms ρ A + soundnessError n +
    factor n * (P.hidingTerms ρ A + everyChance H N C (reduce H T N C R n A))
variable {H T N C R} in
/-- The mark c on the calls of the later protocol, and b on the moves that ask for a pass. No other move counts. -/
def netMark (c : H.Q → Bool) (b : Bool) : Moulin.Engine.Move (rest H T N C R).face → Bool
  | .base (.inl x) => c x | .pass .. => b | _ => false
/-- **Calls of the reduction.** It passes each call of the later protocol on once, and it names rows at most once for each move
that asks for a pass. The calls of the solvers are not counted. -/
def Counted : Prop := ∀ (α : Type) (H : Host α) T N C R n (A : Attacker H T N C R) (c : H.Q → Bool) (b : Bool) k,
  (∀ i, Law.Calls (netMark c b) (A i) k) → ∀ i, Law.Calls (Sum.elim c fun _ => b) (reduce H T N C R n A i) k

/-! ## On real messages in rounds 0 to 22 -/
open MoulinUnaided.EngineWire MoulinUnaided.Engine.Shared in
/-- The adversary over the ideal engine: the compiler from real messages and the simulator around A, under the translator. -/
def reduceWire (n : ℕ) {Γ : Suite (setup T N C R)} (Φ : Wider Γ) (L : Limits) (A : Asker (rest H T N C R).face Γ α) : H.Adversary :=
  translate H T N C R ((simulator (F := (rest H T N C R).face) (naming L (setup T N C R)) (rules T N C R n)).run
    (compileParts L (drawingParts Φ A)))
open MoulinUnaided.EngineWire MoulinUnaided.Engine.Shared in
/-- The same form for m ≤ R messages to honest parties and q calls of G, where a call for one part counts as one (see Asks). It has
content if L.first = 0 and L allows a try, which is a session that deals. The lattice terms run over 256 (tries + 1) names of
matrices, whatever N is: 8,192 (tries + 1) trapdoor terms, and 128 (tries + 1) names in each run's hiding terms. The term for
the PRF is one advantage under all keys. -/
def OnWire : Prop := ∀ (α : Type) (H : Host α) T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits)
  (A : Asker (rest H T N C R).face Γ α) m q, Sized T N C → Asks A m q →
  let ρ := rules T N C R n; let K := (rest H T N C R).after layout; let P := (draw H T N C R).after layout
  let ν := naming L (setup T N C R); let B := compileParts L (drawingParts Φ A)
  wholeChance Φ ρ L K A ≤ trapdoorTerms ν ρ P B + soundnessError n + factor n *
    (hidingTerms ν ρ P B + everyChance H N C (reduceWire H T N C R n Φ L A)) + wholeCost Φ ρ L K A m q
open MoulinUnaided.EngineWire in
variable {H T N C R} in
/-- The same marks on real messages. Calls of G do not count. -/
def wireMark {Γ : Suite (setup T N C R)} (c : H.Q → Bool) (b : Bool) : Move (rest H T N C R).face Γ ⊕ Small Γ → Bool
  | .inl (.base (.inl x)) => c x | .inl (.pass ..) => b | _ => false
open MoulinUnaided.EngineWire in
/-- **Calls of this reduction**, as in Counted. -/
def CountedWire : Prop := ∀ (α : Type) (H : Host α) T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits)
  (A : Asker (rest H T N C R).face Γ α) (c : H.Q → Bool) (b : Bool) k,
  (∀ i, Law.Calls (wireMark c b) (A i) k) → ∀ i, Law.Calls (Sum.elim c fun _ => b) (reduceWire H T N C R n Φ L A i) k
end Graupel.Keygen.Program
