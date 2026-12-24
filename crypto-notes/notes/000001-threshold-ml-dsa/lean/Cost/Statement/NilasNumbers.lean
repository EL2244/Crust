import Cost.Statement.Nilas
/-! # The counted bound for Nilas, in numbers -/
noncomputable section
namespace Cost.Nilas
open Classical Common _root_.Nilas Finset
open ShortLived (rows)

/-- **For a classical adversary.** With `2^128` calls in all, the game's own among them, and up to `2^40` Offers, the programs of `Unforgeable` bound a forgery by the
forgeries of identity keys, MSIS, 1.004 times the lattice terms of each Offer, and `2^-158`, nearly all of which pays for finite precision. -/
def InNumbers : Prop := ∀ r ∈ rows, ∀ T ≤ 128, ∀ L < 2 ^ 16, ∀ n < 2 ^ 32, ∀ U ≤ 2 ^ 40, ∃ F : Family,
  (∀ p < n, (F.euf p).size ≤ 2 ^ 19) ∧ F.msis.size ≤ 2 ^ 19 ∧ (∀ u < U, (F.key u).size ≤ 2 ^ 25 ∧ (F.sis u).size ≤ 2 ^ 25) ∧
  ∀ g qS c m w o q (A : Player L (rowParams r T)), let P := rowParams r T; let x : Caps := ⟨n, qS, U, c, m, w, o⟩
    Capped A x → (∀ i, Law.Calls Move.isOracle (A i) q) → q + own P n qS m (2 * L + 4) ≤ 2 ^ 128 → Costed F g A x ∧
      chance P (stock L) n (rival A) ≤ outside F g A x + 1.004 * ∑ u ∈ range U, max 0 (lattice F g A u) + 1 / 2 ^ 158
end Cost.Nilas
