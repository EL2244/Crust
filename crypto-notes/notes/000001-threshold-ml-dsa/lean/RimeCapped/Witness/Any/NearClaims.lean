import RimeCapped.Witness.Any.ControlClaims
import RimeCapped.Witness.Any.RowsClaims
/-! # Any T of N, controls in settings that meet the premises of the theorem

Steady contradicts the premise on draws, so the sure forms of Claims and ControlClaims hold on toys alone. The forms here hold beside this premise. They give no rate at which
responses come or flags are set. -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row
variable {G : Sharing}

/-- **Steady lies outside the theorem.** A coin that always accepts misses the premise on draws, at each sharing and each choice. -/
def Outside : Prop := ∀ (G : Sharing) (D : Draws G) n κ, Steady D n → ¬ D.Near κ
/-- Commit and Open cannot fail: each draw of a nonce ends, no stream of pads runs out, and empty books have room for a session. The specified Nonce and Digits give up
with a tiny chance, so they miss this premise. -/
structure Opens (D : Draws G) : Prop where
  nonce : ∀ A v, (D.nonce A v).isSome
  pads : D.short = pure false ∧ D.short' = pure false
  room : 1 ≤ G.ρ.T ∧ G.ρ.K ≤ G.ρ.Qa ∧ (Books.empty : Books G.ρ).Holds G.ρ.ns
/-- **Each response that comes shows what the rule hides.** Without masks it is clear, and without the view in the labels the masks of two sessions cancel.
Without (C9), once all have revealed, Sign passes at all other signers though one holder was told that no attempt is live. If Commit and Open cannot fail, all
surely reveal, and a caller that guesses the hidden piece has a released win at least as often as the guess is right and all checks pass, and never an approval
win. The rules matter only at two or more holders, and (C9) only if an attempt is live. -/
def Whenever : Prop := ∀ (G : Sharing) (D : Draws G) gid msg msg' j (S : Signers G),
  odds D (without D .masks) (sessions D gid j [(S, msg)]) (fun v => pure (∃ z, v.out = [some z] ∧
    ∃ n, S.at n ∉ G.C.1 ∧ v.clear S 0 n j ≠ some (z n))) = 0 ∧
  odds D (without D .labels) (sessions D gid j [(S, msg), (S, msg')]) (fun v => pure (∃ z z', v.out = [some z, some z'] ∧
    ∃ n, S.at n ∉ G.C.1 ∧ ¬ ∃ y ∈ v.clear S 0 n j, ∃ y' ∈ v.clear S #S.honest n j, z n - z' n = y - y')) = 0 ∧
  (∀ n, S.at n ∉ G.C.1 → odds D (without D .tags) (split D gid S msg (S.at n)) (fun v => pure (∃ x ∈ v.out.1, ¬ ((∀ m ≠ n, x m ≠ none) ∧
    ∃ u, v.state.sessions[number S 0 n]? = some (S.at n, .revealed u) ∧ ∀ j, u.live j = none))) = 0) ∧
  (Opens D → (∀ l, odds D (without D .tags) (split D gid S msg l) (fun v => pure (v.out.1 ≠ none)) = 1) ∧
    ∀ x, ∀ l ∈ S.honest, (mean D.key fun k => mean D.checks fun s => ind (k.piece G.C = x ∧ k.Passes s)).toReal ≤
      chance D .released (approved D x gid S msg {l}) ∧ chance D .approval (approved D x gid S msg {l}) = 0)
/-- **These forms are met at the rows.** At each row and corrupt set, some samplers meet the premise on draws, Commit and Open cannot fail, and the guess 0 is
right with positive chance. At the fourteen rows of RowsAdmit, the responses of both callers come, also from the true code, and the flags on the split view are set,
each with positive chance. The path in the proof has the matrix, the key, the nonces, the tags and the masks 0 and a constant hash, so no chance is shown to pass what Guarded allows the true code. -/
def RowsPlayed : Prop := ∀ r ∈ rows, ∀ C, let G := r.sharing (widest r) C
  ∃ D : Draws G, D.Near (r.choice (1 / 2 ^ 60) 0) ∧ Opens D ∧ (0 < mean D.key fun k => mean D.checks fun s => ind (k.piece G.C = 0 ∧ k.Passes s)) ∧
    (r.number ∉ [10, 11, 12, 15, 17] → ∀ gid msg msg' j (S : Signers G),
      0 < odds D (without D .masks) (sessions D gid j [(S, msg)]) (fun v => pure (∃ z, v.out = [some z])) ∧
      0 < odds D (without D .labels) (sessions D gid j [(S, msg), (S, msg')]) (fun v => pure (∃ z z', v.out = [some z, some z'])) ∧
      0 < odds D (answer D) (sessions D gid j [(S, msg), (S, msg')]) (fun v => pure (∃ z z', v.out = [some z, some z'])) ∧
      ∀ l, 0 < odds D (without D .tags) (split D gid S msg l) (fun v => pure (∀ i ∈ S.honest.erase l, ∀ j, ∃ vw y, (i, S, vw, j, y) ∈ v.state.flags)))
end RimeCapped.Any.Wit
