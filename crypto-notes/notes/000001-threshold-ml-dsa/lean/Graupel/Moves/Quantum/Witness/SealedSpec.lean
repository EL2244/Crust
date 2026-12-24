import Graupel.Moves.Quantum.Witness.Spec
/-! # Across resharing, with calls in superposition: the terms on IND-CCA for the raider after one move

The reduction for a slot also accepts if two secrets are equal. So the claim asks that secrets are spread, beside the spread
of capsules. It bounds the advantages from above alone, since the limit grows with them. The one move has no fall inside, and
no machine falls before the change. The hash kinds is no secure hash. The raider makes one call in superposition, at depth 1, and
this call holds no secret of a capsule. No claim bounds these terms after two or more moves. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Common Graupel.Reshare.Moves.Control

/-- Under each key, the secret of an honest capsule takes any one value with chance at most γ. -/
def Even (kem : Kem) (γ : ℝ) : Prop :=
  ∀ k ∈ kem.keygen.support, ∀ c, odds ((fun u => decide ((kem.encaps k.1 u).2 = c)) <$> sample (unif Key)) ≤ γ
/-- After the move, the advantages of all slots sum to at most 2 ^ 43 γ on the way there and on the way back, for both quantum
forms of the raider. This holds for each KEM with both rates, since the raider calls the PRF on no capsule. -/
def Sealed : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) S c d P₀ r P msg j γ back,
  0 ≤ γ → kem.Spread γ → Even kem γ → let A := raider F S c d (calm P₀ r) P msg
  advSlots σ (Moves.Control.twice r) back F S (classical F A) ≤ 2 ^ 43 * γ ∧ advSlots σ (Moves.Control.twice r) back F S (probing F j A) ≤ 2 ^ 43 * γ
/-- If a bijection gives the secret from the capsule, as in the toy KEM whose capsule is its key, then secrets have the rate of
capsules. -/
def Evenly : Prop := ∀ (kem : Kem) (f : kem.CT → Key) γ, (∀ k u, kem.encaps k u = ((kem.encaps k u).1, f (kem.encaps k u).1)) →
  Function.Bijective f → kem.Spread γ → Even kem γ
/-- So under the hash kinds, and with no picked handle, the limit of the raider with its call in superposition is at most
2 ^ (-130.8) after the move, at one ε, at the counts of Met, and on a line of up to 2 ^ 22 + 1 committees. -/
def Below : Prop := Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) c (d : Change) P₀ r P msg j rel,
  F.hash = kinds → d.handle = none → 0 < r → L.last ≤ 2 ^ 22 → kem.Spread (1 / 2 ^ 256) → Even kem (1 / 2 ^ 256) →
  limit F D table σ (probing F j (raider F S c d (calm P₀ r) P msg)) rel (2 ^ (-130.91 : ℝ)) (2 ^ (-174.8 : ℝ)) (1 / 2 ^ 256) 1 1 4
    (1794 + P.card) (Moves.Control.twice r) 512 ≤ 2 ^ (-130.8 : ℝ)
/-- These premises can be met together. The proof takes the toy KEM. -/
def Rated : Prop := ∃ (kem : Kem) (_ : Seeded kem), Reshare.Control.Opened kem ∧ kem.Fails 0 ∧ kem.Spread (1 / 2 ^ 256) ∧
  Even kem (1 / 2 ^ 256) ∧ ∀ E L, ∃ F : Prims E L kem.CT, F.hash = kinds
def Moved : Prop := Sealed ∧ Evenly ∧ Below ∧ Rated
end Graupel.Reshare.Moves.Steady.Control
