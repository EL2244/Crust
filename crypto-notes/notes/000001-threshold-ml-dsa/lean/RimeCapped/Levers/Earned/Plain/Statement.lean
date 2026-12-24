import RimeCapped.Levers.Earned.Any.Statement
/-! # Rows 1, 2 and 5 of specs/rime-earned.md, with no condition on counts in the win

The wins of Levers/Earned count only on runs within Q_a opened attempts and cp copied credits. Here the win has no such condition, and the counts bound the adversary instead,
as the number of signing queries does in the usual game: it copies no credit, and its callers together send each party at most o requests for Open, with K o ≤ 2^44. The host keeps o by its
ration (section 10 of the specification). All other limits are those of Levers/Earned/Statement.lean and Levers/Earned/Any/Statement.lean. -/
noncomputable section
namespace RimeCapped.Levers.Earned
open Classical Finset Function Real Common Levers.Row
open RimeEarned (Price)

/-! ## One signer set -/
section
variable {ρ : Row} {U : Type} (pr : Price) (D : Draws ρ) (i : Fin ρ.T)
/-- The game of Levers/Earned/Statement, with the wins of the base as they stand. -/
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
/-- **Theorem 1 in numbers at rows 1 and 2,** at 2^128 calls of the hashes in all and 2^62 other moves. -/
def PlainFigures : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → ∀ nonce finer : ℝ, nonce + finer ≤ 1 / 2 ^ 59 →
  ∀ D : Draws (r.row t), D.Near (r.choice nonce finer) → ∀ (U : Type) i w (𝒜 : Attacker D U) q n o, Counted D 𝒜 q n → Sparing D 𝒜 o 0 → r.K * o ≤ 2 ^ 44 →
    hashes (r.row t) q (4 * n) ≤ 2 ^ 128 → n ≤ 2 ^ 62 → let B := front D i (toCounts r.price D 𝒜)
    plainChance r.price D i w 𝒜 ≤ 1 / 2 ^ 189 + (1 / 2 ^ 124 + 2 ^ (r.shown.factor : ℝ) * (keyTerm D w B ^ r.power +
      flip (r.row t) w * World.rom.stmsis65 (toTarget D B) ^ r.power)) / D.passRate
/-- **At any pass rate.** The search for a piece makes 64 draws at most, so a win has a chance of at most 64 p_pass. With the bound above, the chance lies under 2^-189 + 8 √X for the
sum X over the pass rate, whatever this rate is. This is about 2^-59 with both advantages at 0 and under 2^-43 at 2^-97, near the chance of a search for a challenge in 2^128 calls. It lies below 1, with no estimate of the rate, for advantages up to 2^-10. -/
def AnyRate : Prop := (∀ (ρ : Row) (D : Draws ρ) i w (𝒜 : Adversary D), Levers.chance D i w 𝒜 ≤ 64 * D.passRate) ∧
  ∀ r ∈ rows, ∀ t : Programs r, t.Sound → ∀ nonce finer : ℝ, nonce + finer ≤ 1 / 2 ^ 59 →
  ∀ D : Draws (r.row t), D.Near (r.choice nonce finer) → ∀ (U : Type) i w (𝒜 : Attacker D U) q n o, Counted D 𝒜 q n → Sparing D 𝒜 o 0 → r.K * o ≤ 2 ^ 44 →
    hashes (r.row t) q (4 * n) ≤ 2 ^ 128 → n ≤ 2 ^ 62 → let B := front D i (toCounts r.price D 𝒜)
    plainChance r.price D i w 𝒜 ≤ 1 / 2 ^ 189 + 8 * √(1 / 2 ^ 124 + 2 ^ (r.shown.factor : ℝ) * (keyTerm D w B ^ r.power +
      flip (r.row t) w * World.rom.stmsis65 (toTarget D B) ^ r.power))

/-! ## Any signer set -/
namespace AnySet
open Levers.Any (Keyed Released)
section
variable {G : Sharing} {U : Type} (pr : Price) (D : Any.Draws G)
/-- The game of Levers/Earned/Any/Statement, with the wins of the base as they stand. -/
def plainPlay (w : Win) (𝒜 : Attacker D U) : Any.Code D Prop := do
  let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
  let (o, s, _) ← (𝒜 (a, key.shown, checks)).serve (party pr D a key) start
  s.key.elim (pure False) fun t => (key.Passes checks ∧ ·) <$>
    forged (Any.Code.hash D) (.of a t) o fun _ input => if w = .approval then o.1 ∉ s.approved else ¬ Released s.flags input
def plainChance (w : Win) (𝒜 : Attacker D U) : ℝ :=
  Pr (aside (V' := Two (Any.Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) (plainPlay pr D w 𝒜))
/-- At most o requests for Open to each party, and cp copies in all. -/
def Sparing (𝒜 : Attacker D U) (o cp : ℕ) : Prop := ∀ y, (∀ i, Law.Calls (Request.isOpen i) (𝒜 y) o) ∧ Law.Calls Request.isCopy (𝒜 y) cp
end
/-- **The condition in the win is idle.** -/
def Plain : Prop := ∀ (G : Sharing) (pr : Price) (D : Any.Draws G) (U : Type) w (𝒜 : Attacker D U) o cp, Sparing D 𝒜 o cp → G.ρ.K * o ≤ G.ρ.Qa →
  plainChance pr D w 𝒜 ≤ chance pr D cp w 𝒜
/-- **Theorem 1 in numbers at row 5,** for a win together with passed key checks. -/
def PlainFigures : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → ∀ C (nonce finer : ℝ), nonce + finer ≤ 1 / 2 ^ 59 →
  ∀ D : Any.Draws (r.sharing t C), D.Near (r.choice nonce finer) → ∀ (U : Type) w (𝒜 : Attacker D U) q n o, Counted D 𝒜 q n → Sparing D 𝒜 o 0 → r.K * o ≤ 2 ^ 44 →
    Any.hashes (r.sharing t C) q (4 * n) ≤ 2 ^ 128 → n ≤ 2 ^ 62 → let B := Any.front D (toCounts r.price D 𝒜)
    plainChance r.price D w 𝒜 ≤ 1 / 2 ^ 124 + 2 ^ (shown.factor : ℝ) * (Any.keyTerm D w B ^ power +
      flip (r.row t) w * World.rom.stmsis65 (Any.toTarget D B) ^ power)
end AnySet
end RimeCapped.Levers.Earned
