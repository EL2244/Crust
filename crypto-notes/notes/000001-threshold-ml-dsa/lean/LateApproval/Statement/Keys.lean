import LateApproval.Statement.Three
import LateApproval.Statement.Two
import MoulinTables.Statement.Keys

/-! # Frazil after a late approval: many keys

The game is that of `MoulinTables/Statement/Keys`, over the ideal steps, with its limits. Each key has a form, a profile, a book, a vault and now a gate of
its own. An approval names its key, and counts at the gate of this key alone. All terms add over the keys. `Two R R'` is the type of replies to two families of calls, and
`Two.door` and the like belong to two rounds. -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Setup Profile keeper)

namespace Keys
@[reducible] def profile : Setup → Profile | .three p .. => p | .two p .. => p.toProfile
def door : (s : Setup) → Door (profile s) s.Reply | .three .. => Three.door | .two .. => Two.door
/-- The moves and approvals for one key, with their replies. -/
abbrev Call (s : Setup) := s.Call ⊕ Approval (profile s)
abbrev Reply (s : Setup) : Call s → Type := Two s.Reply fun _ => Unit
abbrev State (s : Setup) := Gate (profile s) × s.State
/-- One call under the key, through the gate. -/
def whole (key : Key) (s : Setup) (x : Call s) (t : State s) : P (Reply s x × State s) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((door s).step (.inr x) t.1).serve (fun | .inl z, u => (·, u) <$> call z | .inr y, u => s.whole key y u) t.2
/-- The key has passed its test, and the message is not excused. -/
def New (ν : Notion) : (s : Setup) → State s → Bytes → Prop
  | .three _ C .., t, msg => t.2.1.key ≠ none ∧ ¬ Three.Excused C t.2.1 t.1 msg ν
  | .two _ C .., t, msg => t.2.1.key ≠ none ∧ ¬ Two.Excused C t.2.1 t.1 msg ν
/-- The game and the key-only forger of the form. -/
def game (ν : Notion) : (s : Setup) → Announcer (profile s) s.Reply (Bytes × Sig) → P Prop
  | .three _ C C' Q => Three.game C C' Q ν | .two _ C C' Q => Two.game C C' Q ν
def forger (m : ℕ) : (s : Setup) → s.Adversary → Public → P (Bytes × Sig)
  | .three _ C C' Q => Three.forger C C' Q m | .two _ C C' Q => Two.forger C C' Q m

variable {G : ℕ} (s : Fin G → Setup)
/-- The adversary names a key in each call, and the key of its forgery. -/
abbrev Keyed := Prog (Bytes ⊕ (g : Fin G) × Call (s g)) (Two (fun _ => Out) fun x => Reply (s x.1) x.2) (Fin G × Bytes × Sig)
/-- The game with `G` keys. -/
def gameKeyed (ν : Notion) (A : Keyed s) : P Prop := do
  let key ← sample (each G fun _ => ideal Stock.key)
  let ((g, msg, σ), st) ← A.serve (σ := (g : Fin G) → State (s g)) (fun
    | .inl x, st => (·, st) <$> call x
    | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> whole (key x.1) (s x.1) x.2 (st x.1)) fun g => ({}, (s g).start)
  pure ((← accepts call 55 (key g).pub.pk msg σ) ∧ New ν (s g) (st g) msg)
/-- The adversary against the key `g`. It passes the calls for this key on, and runs the other keys itself. -/
def atKey (g : Fin G) (A : Keyed s) : Announcer (profile (s g)) (s g).Reply (Bytes × Sig) := do
  let key ← sample (each G fun _ => ideal Stock.key)
  let ask := call (R := Two (fun _ => Out) (Reply (s g)))
  (·.1.2) <$> A.serve (σ := (g : Fin G) → State (s g)) (fun
    | .inl x, st => (·, st) <$> ask (.inl x)
    | .inr ⟨j, x⟩, st => if e : j = g then (fun r => (by subst e; exact r, st)) <$> ask (.inr (e ▸ x)) else
      (fun r => (r.1, update st j r.2)) <$> (whole (key j) (s j) x (st j)).via fun y => ask (.inl y)) fun g => ({}, (s g).start)
end Keys
open Keys

/-- **The chances add,** and each move for another key costs at most 544 calls of the hash. So the forger for one key makes at most `h + 1,088 m` calls, beside `G` key generations, and `FineKeyed` gives `h + 544 n` for `n` signing moves. -/
def EachKey : Prop := ∀ (G : ℕ) (s : Fin G → Setup) (ν : Notion) (A : Keyed s), Pr (gameKeyed s ν A) ≤ ∑ g, Pr (game ν (s g) (atKey s g A)) ∧
  ∀ h m, Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → ∀ g,
    Law.Calls (beside Sum.isLeft) (atKey s g A) (h + 544 * m) ∧ Law.Calls (beside Sum.isRight) (atKey s g A) m
/-- **The theorem, for many keys,** and in numbers. Approvals count among the `m` other calls here. -/
def UnforgeableKeyed : Prop := ∀ (G : ℕ) (s : Fin G → Setup) (ν : Notion) (A : Keyed s) (h m : ℕ), (∀ g, (s g).Ok) →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → let h' := h + 544 * m
  let x (g : Fin G) : ℝ := World.rom.nma65 true (forger m (s g) ((door (s g)).shut (atKey s g A)))
  Pr (gameKeyed s ν A) ≤ ∑ g, bound (s g).row (s g).tries h' m (x g) ∧ ∀ a, Pr (gameKeyed s ν A) ≤ ∑ g, numbers (s g).row (s g).tries h' m a (x g)
/-- **Its first form ends in the lattice problems,** at the solvers of `ToLattices`. The step to the published SelfTargetMSIS adds about `2^-110` for each key at `h = m = 2^128`. -/
def KeyedLattices : Prop := ∀ (G : ℕ) (s : Fin G → Setup) (ν : Notion) (A : Keyed s) (h m : ℕ), (∀ g, (s g).Ok) →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → let B (g : Fin G) := forger m (s g) ((door (s g)).shut (atKey s g A))
  Pr (gameKeyed s ν A) ≤ ∑ g, bound (s g).row (s g).tries (h + 544 * m) m
    (World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (B g)) + World.rom.stmsis65 (Ladder.toStmsis .rom true (B g)))

end LateApproval
