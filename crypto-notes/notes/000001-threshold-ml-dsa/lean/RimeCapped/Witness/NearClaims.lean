import RimeCapped.Witness.ControlClaims
import RimeCapped.Witness.RowsClaims
/-! # Controls in settings that meet the premises of the theorem

Steady contradicts the premise on draws, so the sure forms of Claims and ControlClaims hold on toys alone. The forms here hold beside this premise. They give no rate at which
attempts are kept, flags are set or responses come. -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row}

/-- **Steady lies outside the theorem.** A coin that always accepts misses the premise on draws, at each row and each choice. -/
def Outside : Prop := ∀ (ρ : Row) (D : Draws ρ) n κ, Steady D n → ¬ D.Near κ
/-- Commit and Open cannot fail: each draw of a nonce ends, no stream of pads runs out, and empty books have room for a session. The specified Nonce and Digits give up
with a tiny chance, so they miss this premise. -/
structure Opens (D : Draws ρ) : Prop where
  nonce : ∀ A v, (D.nonce A v).isSome
  pads : D.short = pure false ∧ D.short' = pure false
  room : ρ.K ≤ ρ.Qa ∧ (Books.empty : Books ρ).Holds ρ.ns
/-- **Each run that goes through shows the failure.** Without fresh bytes, two responses that come differ by (c - c') s₁, and on two messages they come on one
challenge with a chance of at most 2^-200. If Commit and Open cannot fail, the caller without (C3) passes Refine on each piece that the search gives and each
kept attempt has the named set, and a caller that guesses the piece has a released win at least as often as the search gives it, and never an approval win. -/
def Whenever : Prop := ∀ (ρ : Row) (D : Draws ρ) i gid msg msg' e j,
  (let run := odds D (without D i .fresh) (sessions D i .fresh gid [msg, msg'] e j)
   run (fun v => pure (∃ z z', v.out = [some z, some z'] ∧
      ¬ ∃ I I' c c', v.state.books.charged = [(I', c'), (I, c)] ∧ z - z' = scale (c - c') (whole v.x).1)) = 0 ∧
    (msg ≠ msg' → ρ.K ≤ 256 → run (fun v => pure (∃ z z' I I' c, v.out = [some z, some z'] ∧ v.state.books.charged = [(I', c), (I, c)])) ≤ 1 / 2 ^ 200)) ∧
  (Opens D → (∀ (I : Places ρ.m) hi lo, ρ.gain lo < ρ.gain hi → 6 * ρ.m * ρ.score hi + (1536 - 6 * ρ.m) * ρ.score lo ≤ ρ.S0 →
      odds D (without D i .lows) (steer D i gid e I hi lo) (fun v => pure (¬ ∃ u, v.state.sessions = [.refined u] ∧ ∀ j, ∀ k ∈ u.kept j, k.I = I)) = 0) ∧
    ∀ x, ((D.search 64).toOuterMeasure {r | ∃ l, r = some (x, l)}).toReal ≤ chance D i .released (approved D i x gid msg) ∧
      chance D i .approval (approved D i x gid msg) = 0)
/-- **These forms are met at each row.** The values 1 and 0 differ in gain and have the score 0. Some samplers meet the premise on draws, Commit and Open cannot
fail, and the search gives the piece 0 with positive chance. All attempts are kept on each named set without (C3), a flag is set without (C7) or with one seed,
and both responses come without fresh bytes, each with positive chance. The path in the proof has the matrix, the piece and the nonces 0 and a constant
hash, so both responses are on one challenge, and no chance is shown to pass what Guarded allows the true code. -/
def RowsPlayed : Prop := ∀ r ∈ rows, let ρ := r.row (widest r)
  (ρ.gain 0 < ρ.gain 1 ∧ ρ.score 0 = 0 ∧ ρ.score 1 = 0) ∧ ∃ D : Draws ρ, D.Near (r.choice (1 / 2 ^ 60) 0) ∧ Opens D ∧
    (D.search 64).toOuterMeasure {r | ∃ l, r = some (0, l)} ≠ 0 ∧ ∀ i gid msg msg' e j,
      (∀ I, 0 < odds D (without D i .lows) (steer D i gid e I 1 0) fun v => pure (∃ u, v.state.sessions = [.refined u] ∧ ∀ j, ∃ k ∈ u.kept j, k.I = I)) ∧
      (∀ k ∈ [Rule.tops, .seeds], 0 < odds D (without D i k) (sessions D i k gid [msg] e j) fun v => pure (v.state.flagged ≠ [])) ∧
      0 < odds D (without D i .fresh) (sessions D i .fresh gid [msg, msg'] e j) fun v => pure (∃ z z', v.out = [some z, some z'])
end RimeCapped.Wit
