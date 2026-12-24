import RimeEarned.Keygen.Statement
import RimeEarned.Witness.Claims
import RimeCapped.Keygen.Witness.Claims
/-! # Witnesses for earned responses with key generation -/
noncomputable section
namespace RimeEarned.Keys.Wit
open Classical Finset Function Common RimeCapped RimeCapped.Keygen RimeEarned.Wit

/-- At rows 16, 17 and 18 of specs/rime-capped-any.md, read for one set (three, three and five parties on grid pieces, with their sampled key checks and
Q_a = 2^44), all premises of WithKeys hold together at the prices 4, 6 and 12 for 2^24 runs, and two terms of the bound are small: exp(Λ/a) ≤ 4, and the term for
shifts over the top level is at most 2^-124. The bound divides by the pass rate, which is not shown. The tests are the widest sound ones, the samplers are tables that
seldom run out, and the primitives are toys (a verifier that accepts all, F = 0, no corrupt party). -/
def Met : Prop := ∀ x ∈ [(16, 4), (17, 6), (18, 12)], ∃ r ∈ Any.rows, r.number = x.1 ∧ r.Qa = 2 ^ 44 ∧
  let ρ := r.row (Any.Wit.widest r); let κ := r.choice (1 / 2 ^ 60) 0
  RimeCapped.Fit ρ κ ∧ Earned ρ (price x.2) 0 ∧
    (∃ (D : Draws ρ) (S : Samplers ρ) (W : World ρ.T), D.Near κ ∧ Premises S W D ∧ W.qG = 2 ^ 24 ∧ W.qRun = 2 ^ 24 ∧
      .ofReal (1 - 1 / 2 ^ 98) ≤ (Option.isSome <$> D.piece) true ∧ 1 ≤ (Option.isSome <$> D.pair) true + .ofReal (1 / 2 ^ 100)) ∧
    Real.exp (loss ρ κ / κ.a) ≤ 4 ∧ overTerm ρ ≤ 1 / 2 ^ 124
/-- At the row of FreeFits, read for one set, where the other premises of NoCheckWithKeys hold and the same two terms are small, samplers of the same kind meet those
of key generation, with a pass rate near 1. -/
def MetFree : Prop := ∀ C, let ρ := (free C).ρ
  ∃ (D : Draws (RimeEarned.above ρ (cut ρ 130))) (S : Samplers _) (W : World _), D.Near (freeChoice (rate ρ 130)) ∧ Premises S W D ∧ W.qG = 2 ^ 24 ∧
    W.qRun = 2 ^ 24 ∧ 1 - 1 / 2 ^ 98 ≤ D.passRate
/-- Control: under an identity scheme whose verifier accepts each signature, with all parties but i corrupt, an adversary with one move and no call of an oracle has
a positive chance of each win. It names a description and guesses 48 bytes of a hash. It makes no run, Recover or request, so it does not reach the new form. -/
def Won : Prop := ∀ (ρ : Row) pr cp (S : Samplers ρ) (D : Draws ρ) (i : Fin ρ.T) K F a b,
  let W : World ρ.T := ⟨univ.erase i, i, Keygen.Wit.loose, K, F, a, b⟩
  ∃ A : Keygen.Attacker (form pr S W D), Keys.Bounded A 0 1 ∧ (∀ w, 0 < (game _ (wonAt pr S W D cp w i)).chance A) ∧ 0 < (game _ (weakAt pr S W D cp i)).chance A
end RimeEarned.Keys.Wit
