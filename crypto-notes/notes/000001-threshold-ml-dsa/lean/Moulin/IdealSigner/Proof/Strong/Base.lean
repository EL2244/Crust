import Moulin.IdealSigner.Statement.Strong
import Moulin.IdealSigner.Proof.Released.Redraw
/-! # The games between the signer and the solvers, for the strong form -/
noncomputable section
namespace Moulin.IdealSigner.Strong
open Common Classical Function
open Released (spareStart late lastUnwritten)
open Moulin.Proof.Chain (eCell)
variable (C : Caps)

/-! ## The first simulator, with a book whose entries are read from the hash -/
def readEntry : (x : Call) → x.Reply → State × Table → Code (Option Entry)
  | .commit _ _ msg rest pub, some w, u => u.1.key.elim (pure none) fun k =>
    let mu := (u.1.log.head?.map Prod.snd).getD []
    Option.map (fun p => ⟨msg, mu, p.ct⟩) <$> pick u.2.read k.1.A mu (rounded w rest pub)
  | _, _, _ => pure none
def bookStart : Code (Unit × Held × Book) := (fun y => (y.1, y.2, Book.empty)) <$> simStart real
def bookHost (x : Call) (u : Held × Book) : Code (x.Reply × Held × Book) :=
  simHost C x u.1 >>= fun y => (fun e => (y.1, y.2, u.2.note e x y.1)) <$> readEntry x y.1 y.2.2
def bookLast (o : Output × Sig) (u : Held × Book) : Code Bool := wins u.1.2.2.read .mu o u.1.2.1.key u.2.released
def booked : Game Unit Call.Reply (Output × Sig) := Game.on simLaw bookStart (bookHost C) bookLast

/-! ## The third simulator -/
abbrev Kept := Released.Kept
def spareHost (x : Call) (u : Kept) : Code (x.Reply × Kept) := (fun y => (y.1, u.1, y.2)) <$> simulate C u.1.1 u.1.2 x u.2
def spare (k : Mat → PMF (Vec 6 Fq)) (l : Output × Sig → Kept → Code Bool) : Game Unit Call.Reply (Output × Sig) :=
  Game.on simLaw (spareStart k) (spareHost C) l
/-- Two different valid signatures at one point. -/
def lastTwin (o : Output × Sig) (u : State × Table) : Code Prop := u.1.key.elim (pure False) fun k =>
  o.1.forgery.elim (pure False) fun f => do
    let ok ← accepts u.2.read 55 k.1 f.1 f.2; let ok' ← accepts u.2.read 55 k.1 f.1 o.2
    let r ← recompute u.2.read k.1 f.1 f.2; let r' ← recompute u.2.read k.1 f.1 o.2
    pure (ok ∧ ok' ∧ o.2.ct = f.2.ct ∧ o.2 ≠ f.2 ∧ r.2.1 = r'.2.1)
def free (o : Output × Sig) (u : Kept) : Code Bool := do
  let a ← selected lastUnwritten o u.1.1 u.2.1; let b ← lastTwin o u.2.1
  pure (decide (a ∨ b))

/-! ## The steps -/
def Wraps : Prop := ∃ wrap : Adversary → IdealSigner.Adversary, ∀ C A,
  (game C .mu).chance A ≤ (IdealSigner.game C .mu).chance (wrap A) ∧ (sim C real verdict).chance (wrap A) ≤ (booked C).chance A ∧
  ∀ (v : Gains) M, v.Bounds Call.isOracle A → Sends Call.isOracle A M →
    (v.under id (40 * (M + 2))).Bounds Call.isOracle (wrap A) ∧ Sends Call.isOracle (wrap A) (M + 2)
/-- The cost of redrawing points that are hit with twice the chance of a uniform commitment. -/
def Thin (v : Gains) (n m : ℕ) : Prop := 0 ≤ v.freshE 1 n m (2 * eCell) ∧ v.freshE 1 n m (2 * eCell) ≤ 1 / 2 ^ 4996 ∧
  0 ≤ v.freshX 1 n m (2 * eCell) ∧ v.freshX 1 n m (2 * eCell) ≤ √(1 / 2 ^ 4996)
def Spares : Prop := ∀ C A (v : Gains) M, C.attempts ≤ 2 ^ 60 → v.Bounds Call.isOracle A → Sends Call.isOracle A M →
  Thin v (50 * (M + 2)) C.attempts → (booked C).chance A ≤ late ((spare C real free).chance A) - 1 / 2 ^ 200
def Ends : Prop := ∀ C A, (∀ (v : Gains) M, v.Bounds Call.isOracle A → Sends Call.isOracle A M →
    (spare C real free).chance A ≤ toForgery C A + max 0 (v.search 1 (64 * (M + 2)) (1 / 2 ^ 512))) ∧
  (spare C real free).chance A ≤ toLattices C A + 1 / 2 ^ 5000
def Digests : Prop := ∀ C A (v : Gains) M, v.Bounds Call.isOracle A → Sends Call.isOracle A M →
  (game C .message).chance A ≤ (game C .mu).chance A + v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512)
end Moulin.IdealSigner.Strong
