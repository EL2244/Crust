import Refine.MoulinMajorityFull.Proof.AbsTables
import Refine.MoulinMajorityFull.Proof.AuditMath
/-! # The points of the drawn tables, and the values that code and game read apart

On a few rare values of the oracles the code and the game part. The code ends a draw of c values after 2 c + 1,024
words, where the game reads on to 2^22 + 1,024. The code's SampleInBall reads past 256 bytes of H, where the game
reads no more. The code counts its source as failed on a key of draws with a half of zeros, and the game makes no such
test. Bad marks these values. The local proofs take their absence as a premise, and the claims pay for them as stops
(Proof.ClaimSpec). -/
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)

/-- A point is an input of an oracle that the game draws: of H, ExpandA or the table of tie weights, or of the hash, G or
the PRF. The tie weights are those of the test in key generation that binds the shares of s1 mod q to those mod P
(moved.rs). The code reads them from G under the label "tie". -/
abbrev Point := Ora ⊕ Fun
/-- The type of the value at a point. -/
abbrev Point.Ans : Point → Type | .inl z => z.Ans | .inr f => f.Ans

/-- Some draw of c values below m, with c below 2^21, spends the stream: fewer than c of its first 2 c + 1,024 words lie
below m. -/
def Spends (s : MoulinMajority.Stream) (m : ℕ) : Prop := ∃ c < 2 ^ 21, ((s.kept m 0).filter fun x => x.2 < 2 * c + 1024).length < c
/-- These 256 bytes do not suffice for SampleInBall to place its 49 signs. -/
def Short (o : Out) : Prop := ((List.ofFn o).drop 8 |>.foldl (fun i j => if i < 256 ∧ j.val ≤ i then i + 1 else i) 207) ≠ 256
/-- The first 64 bytes of the stream, which serve as a key of draws, have a half of zeros. -/
def Blank (s : MoulinMajority.Stream) : Prop := (∀ i < 32, nth s i = 0) ∨ ∀ i < 32, nth s (32 + i) = 0
/-- For some number T of attempts from 1 to 32 and K up to 32, one of the draws that pick K of T + K candidates finds no
value among its 1,026 words. A plain batch picks as many candidates as it has attempts, and a packed one picks K = max
4 (T / 4). -/
def AuditSpent (s : MoulinMajority.Stream) : Prop := ∃ T K, 1 ≤ T ∧ T ≤ 32 ∧ K ≤ 32 ∧ ¬ Audit.Served s K (T + K) 0
/-- Code and game read the value at this point apart: H on 48 bytes is short, a stream of G or of the PRF is spent mod P
or mod q, G at "source" is blank, or G at "audit" is spent for the audit. No value of G at "tie" is bad, since the
code reads it as bytes and never by a draw. -/
def Bad (g : Tables) : Point → Prop
  | .inl (.h y) => y.length = 48 ∧ Short (g.ora (.h y))
  | .inr (.g l y) => l ≠ label "tie" ∧ (Spends (g.fn (.g l y)) Moulin.P ∨ Spends (g.fn (.g l y)) q ∨
      (l = label "source" ∧ Blank (g.fn (.g l y))) ∨ (l = label "audit" ∧ AuditSpent (g.fn (.g l y))))
  | .inr (.prf key l y) => Spends (g.fn (.prf key l y)) Moulin.P ∨ Spends (g.fn (.prf key l y)) q
  | _ => False

end Refine.MoulinMajorityFull
