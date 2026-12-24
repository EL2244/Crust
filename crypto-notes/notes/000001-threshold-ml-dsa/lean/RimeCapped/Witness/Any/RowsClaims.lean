import RimeCapped.Statement.Any.Rows
import RimeCapped.Witness.Any.Claims
import RimeCapped.Witness.RowsClaims
/-! # Any T of N, witnesses at the nineteen rows: the claims -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row
open RimeCapped.Wit (flat first)

/-- The row with tests that pass nothing. It serves to read the values that do not depend on the tests. -/
def bare (r : Ints) : Row := r.row ⟨fun _ => False, fun _ _ => False, fun _ _ => False⟩
/-- The widest sound tests: each passes just what the premises allow. They read a real integral and a bound over all real vectors, so they are not the
integer tests of the specification. -/
def widest (r : Ints) : Tests r where
  passes c := c ∈ Ball ∧ Peak 490 c
  admits I c := (c ∈ Ball ∧ Peak 490 c) ∧ (bare r).Admissible I c
  check x s := (bare r).excess x ≤ 0 ∧ ∀ z < r.counts.length, #{i | ∀ y ∈ s i,
    ((y.2 ∈ Ball ∧ Peak 490 y.2) ∧ (bare r).Admissible y.1 y.2) ∧ (bare r).level z < nu (ρ := bare r) y.1 y.2 x} ≤ r.counts.getD z 0
/-- **The premises of Figures hold together at each row** and each corrupt set. The widest tests are sound, some samplers meet the premise on draws within
the allowance of Figures, and all holders pass their checks with positive chance. The caller that guesses the hidden piece 0 lies within the counts and
wins each way with positive chance. The path in the proof has the key 0, whose mass is tiny, so no rate of passing the checks follows. No session is run here. -/
def RowsLive : Prop := ∀ r ∈ rows, ∀ C, let G := r.sharing (widest r) C
  (widest r).Sound ∧ (1 / 2 ^ 60 + 0 : ℝ) ≤ 1 / 2 ^ 59 ∧ ∃ D : Draws G, D.Near (r.choice (1 / 2 ^ 60) 0) ∧
    (0 < mean D.key fun k => mean D.checks fun s => ind (k.Passes s)) ∧
    ∀ msg, Counted D (guess D 0 msg) 4 1 ∧ hashes G 4 1 ≤ 2 ^ 128 ∧ ∀ w, 0 < chance D w (guess D 0 msg)
/-- **The widest tests admit a pair** at all twelve rows on grid pieces and at two rows on stock pieces: the challenge flat on the first m places. The
bound in the proof is too coarse for the five other rows, so nothing is claimed there. One pair gives no rate of admission. -/
def RowsAdmit : Prop := ∀ r ∈ rows, r.number ∉ [10, 11, 12, 15, 17] → ∀ h : r.m ≤ 256, (widest r).admits (first h) flat
/-- **A check that refuses all ends the game.** If some holder lies in some signer set and the check passes nothing, each adversary has the chance 0. In
general the chance is at most that of passing all checks, so Figures says something only where this is over 2^-124. -/
def Refused : Prop := ∀ (G : Sharing) (D : Draws G), (∃ i ∉ G.C.1, ∃ S : Signers G, i ∈ S.1) → (∀ x s, ¬ G.check x s) →
  ∀ w (𝒜 : Adversary D), chance D w 𝒜 = 0
end RimeCapped.Any.Wit
