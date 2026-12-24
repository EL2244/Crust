import RimeEarned.Statement.Any
/-! # The wins with no condition on counts

The wins of Statement/Game and Statement/Any count only on runs within Q_a opened attempts and cp copied credits. Here the win has no such condition, and the counts bound
the adversary instead, as the number of signing queries does in the usual game: its callers together send each party at most o requests for Open, with K o ≤ Q_a, and
make at most cp copies. The host keeps o by its ration (section 10 of specs/rime-earned.md). -/
noncomputable section
namespace RimeEarned
open Classical Finset Function Common RimeCapped Row

/-! ## One signer set -/
section
variable {ρ : Row} {U : Type} (pr : Price) (D : Draws ρ) (i : Fin ρ.T)
/-- The game of Statement/Game, with the wins of the base as they stand. -/
def plainPlay (w : Win) (𝒜 : Attacker D U) : Code D Prop := do
  let a ← sample (unif (Rho × Mat))
  (← sample (D.search 64)).elim (pure False) fun (x, checks) => do
    let (o, s, _) ← (𝒜 (a, checks)).serve (party pr D i a x) start
    s.key.elim (pure False) fun t => forged (Code.hash D) (.of a t) o fun _ input => if w = .approval then o.1 ∉ s.approved else input ∉ s.flagged
def plainChance (w : Win) (𝒜 : Attacker D U) : ℝ :=
  Pr (aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) (plainPlay pr D i w 𝒜))
/-- At most o requests for Open and cp copies. -/
def Sparing (𝒜 : Attacker D U) (o cp : ℕ) : Prop := ∀ y, Law.Calls Request.isOpen (𝒜 y) o ∧ Law.Calls Request.isCopy (𝒜 y) cp
end
/-- **The condition in the win is idle.** So each bound on chance holds for plainChance. -/
def Plain : Prop := ∀ (ρ : Row) (pr : Price) (D : Draws ρ) (U : Type) i w (𝒜 : Attacker D U) o cp, Sparing D 𝒜 o cp → ρ.K * o ≤ ρ.Qa →
  plainChance pr D i w 𝒜 ≤ chance pr D i cp w 𝒜
/-- **Theorem 1 for one signer set,** with no condition in the win. -/
def PlainUnforgeable : Prop := ∀ ρ κ, Fit ρ κ → ∀ pr cp, Earned ρ pr cp → ∀ D : Draws ρ, D.Near κ → ∀ (U : Type) i w (𝒜 : Attacker D U) q n o,
  Counted D 𝒜 q n → Sparing D 𝒜 o cp → ρ.K * o ≤ ρ.Qa → let B := front D i (toCounts pr D 𝒜)
    plainChance pr D i w 𝒜 ≤ bound κ D w q (pr.cap * n) (keyTerm D w B) (World.rom.stmsis65 (toTarget D B))

/-! ## Any signer set -/
namespace AnySet
open RimeCapped.Any (Keyed Released)
section
variable {G : Sharing} {U : Type} (pr : Price) (D : Any.Draws G) (late : Bool)
/-- The game of Statement/Any, with the wins of the base as they stand. -/
def plainPlay (w : Win) (𝒜 : Attacker D U) : Any.Code D Prop := do
  let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
  let (o, s, _) ← (𝒜 (a, key.shown, checks)).serve (party pr D late a key checks) start
  s.key.elim (pure False) fun t => ((¬ late → key.Passes checks) ∧ ·) <$>
    forged (Any.Code.hash D) (.of a t) o fun _ input => if w = .approval then o.1 ∉ s.approved else ¬ Released s.flags input
def plainChance (w : Win) (𝒜 : Attacker D U) : ℝ :=
  Pr (aside (V' := Two (Any.Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) (plainPlay pr D late w 𝒜))
/-- At most o requests for Open to each party, and cp copies in all. -/
def Sparing (𝒜 : Attacker D U) (o cp : ℕ) : Prop := ∀ y, (∀ i, Law.Calls (Request.isOpen i) (𝒜 y) o) ∧ Law.Calls Request.isCopy (𝒜 y) cp
end
/-- **The condition in the win is idle,** with the check at key generation or at Open. -/
def Plain : Prop := ∀ (G : Sharing) (pr : Price) (D : Any.Draws G) (U : Type) late w (𝒜 : Attacker D U) o cp, Sparing D 𝒜 o cp → G.ρ.K * o ≤ G.ρ.Qa →
  plainChance pr D late w 𝒜 ≤ chance pr D late cp w 𝒜
/-- **Theorem 1 for any signer set,** with no condition on counts in the win. -/
def PlainUnforgeable : Prop := ∀ G κ ℓ, Any.Fit G κ ℓ → ∀ pr cp, Earned G.ρ pr cp → ∀ D : Any.Draws G, D.Near κ → ∀ (U : Type) w (𝒜 : Attacker D U) q n o,
  Counted D 𝒜 q n → Sparing D 𝒜 o cp → G.ρ.K * o ≤ G.ρ.Qa → let B := Any.front D (toCounts pr D 𝒜)
    plainChance pr D false w 𝒜 ≤ Any.bound (G := G) κ ℓ w q (pr.cap * n) (Any.keyTerm D w B) (World.rom.stmsis65 (Any.toTarget D B))
end AnySet
end RimeEarned
