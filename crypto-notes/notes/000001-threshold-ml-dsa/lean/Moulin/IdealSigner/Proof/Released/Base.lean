import Moulin.IdealSigner.Statement.Released
import Moulin.IdealSigner.Proof.Top
/-! # The games between the signer and the solvers, for late approval -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common Classical Function
variable (C : Caps)

/-! ## The first simulator, with the book of releases -/
def bookStart : Code (Unit × Held × Book) := (fun y => (y.1, y.2, Book.empty)) <$> simStart real
def bookHost (x : Call) (u : Held × Book) : Code (x.Reply × Held × Book) :=
  (fun y => (y.1, y.2, u.2.note y.2.2.1.log.head? x y.1)) <$> simHost C x u.1
def bookLast (o : Output) (u : Held × Book) : Code Bool := wins u.1.2.2.read .mu o { u.1.2.1 with log := u.2.released }
def booked : Game Unit Call.Reply Output := Game.on simLaw bookStart (bookHost C) bookLast

/-! ## The second simulator -/
abbrev Kept := (Instance × LateSeed) × (State × Table) × Verdicts
def spareHost (x : Call) (u : Kept) : Code (x.Reply × Kept) := (fun y => (y.1, u.1, y.2)) <$> simulate C u.1.1 u.1.2 x u.2
def spareStart (k : Mat → PMF (Vec 6 Fq)) : Code (Unit × Kept) :=
  (fun y => (y.1, y.2.1, y.2.2, fun _ => (0, false))) <$> simStart k
/-- The game against the second simulator, with t drawn from k A and the last step l. -/
def spare (k : Mat → PMF (Vec 6 Fq)) (l : Output → Kept → Code Bool) : Game Unit Call.Reply Output :=
  Game.on simLaw (spareStart k) (spareHost C) l
def unwritten (o : Output) (u : Kept) : Code Bool := (fun b : Prop => decide b) <$> lastUnwritten o u.1.1 u.2.1

/-! ## The steps -/
/-- A caller of the first game that wins just when the adversary wins the late game. -/
def Wraps : Prop := ∃ wrap : Adversary → Adversary, ∀ C A, (game C .mu).chance A ≤ (IdealSigner.game C .mu).chance (wrap A) ∧
  (sim C real verdict).chance (wrap A) ≤ (booked C).chance A ∧ ∀ (v : Gains) M, v.Bounds Call.isOracle A → Sends Call.isOracle A M →
    (v.under id (8 * (M + 2))).Bounds Call.isOracle (wrap A) ∧ Sends Call.isOracle (wrap A) (M + 2)
/-- From the first simulator to the second. -/
def Spares : Prop := ∀ C A (v : Gains) M, C.attempts ≤ 2 ^ 60 → v.Bounds Call.isOracle A → Sends Call.isOracle A M →
  Proof.Rows.Small v (34 * (M + 2)) C.attempts → (booked C).chance A ≤ late ((spare C real unwritten).chance A) - 1 / 2 ^ 200
/-- From a win against the second simulator to the problems. -/
def Ends : Prop := ∀ C A, (∀ (v : Gains) M, v.Bounds Call.isOracle A → Sends Call.isOracle A M →
    (spare C real unwritten).chance A ≤ toForgery C A + max 0 (v.search 1 (64 * (M + 2)) (1 / 2 ^ 512))) ∧
  (spare C real unwritten).chance A ≤ toLattices C A + 1 / 2 ^ 5000
/-- From messages to their digests. -/
def Digests : Prop := ∀ C A (v : Gains) M, v.Bounds Call.isOracle A → Sends Call.isOracle A M →
  (game C .message).chance A ≤ (game C .mu).chance A + v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512)
end Moulin.IdealSigner.Released
