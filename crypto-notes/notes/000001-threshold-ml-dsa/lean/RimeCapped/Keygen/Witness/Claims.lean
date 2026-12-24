import RimeCapped.Statement.Keygen.Figures
/-! # Witnesses for the claims with key generation -/
noncomputable section
namespace RimeCapped.Keygen.Wit
open Classical Finset Function Common

/-- At each of the eight rows the premises on samplers hold together with those of key generation, with samplers that seldom run out. The samplers
are tables and not those of the specification, and no pass rate is shown. -/
def Met : Prop := ∀ r ∈ rows, ∀ (t : Tests r) (nonce finer : ℝ), 0 < nonce → 0 ≤ finer →
  ∃ (D : Draws (r.row t)) (S : Samplers (r.row t)) (W : World (r.row t).T), D.Near (r.choice nonce finer) ∧ Premises S W D ∧
    .ofReal (1 - 1 / 2 ^ 98) ≤ (Option.isSome <$> D.piece) true ∧ 1 ≤ (Option.isSome <$> D.pair) true + .ofReal (1 / 2 ^ 100) ∧
    W.qG = 2 ^ 24 ∧ W.qRun = 2 ^ 24
/-- On grid pieces the two premises exclude each other if the allowance for the sampler of pieces is 0, since a sampler on strings has finite
support. -/
def Clash : Prop := ∀ (ρ : Row) (κ : Choice) S W (D : Draws ρ), ¬ ρ.stock → ρ.σ1 ≠ 0 → ρ.σ2 ≠ 0 → κ.piece = 0 → D.Near κ → ¬ Premises S W D
/-- An identity scheme whose verifier accepts each signature. -/
def loose : Scheme := ⟨Key ⊕ ℕ, Key, Unit, fun k => (.inl k, k), fun _ _ _ _ => some (), fun _ _ _ _ => true⟩
/-- Control: under this scheme, with all parties but i corrupt, an adversary with one move and no call of an oracle has a positive chance of each
win. It guesses 48 bytes of a hash, so this chance is far under the bound. -/
def Won : Prop := ∀ (ρ : Row) (S : Samplers ρ) (D : Draws ρ) (i : Fin ρ.T) K F a b, let W : World ρ.T := ⟨univ.erase i, i, loose, K, F, a, b⟩
  ∃ A : Attacker (signer S W D), Bounded A 0 1 ∧ ∀ w, 0 < (game _ (winAt S W D w i)).chance A
end RimeCapped.Keygen.Wit
