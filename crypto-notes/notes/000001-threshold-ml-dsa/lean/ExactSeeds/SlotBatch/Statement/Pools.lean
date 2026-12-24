import ExactSeeds.SlotBatch.Statement.Table
import ExactSeeds.Statement.RoundsPools
/-! # Stocks at the pools of the specification -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Design
open Classical Finset Batch
open Common hiding shown
open ExactSeeds.Batch (longLines shortLines)
open scoped BigOperators

/-- **Pools give output.** Let each new part that an attempt names be made. Let each stock of nonce lines have `L_q` of its places, and each
stock of digit lines, which all uses share, `L_p` of its places. Only the stocks in `S` and `S'` have places,
512 to 81,920 for nonces and at most 7,424 for digits, as in batches of at most 64 parts of each kind.
Then all parts and attempts give output, but for `1/30` for each stock of nonce lines and `2⁻¹⁰` for each stock of digit lines. -/
def StockedAtPools : Prop := ∀ (N : ℕ) (D : Design N) (Λ : D.Pattern) (r : BatchReq N) (S : Finset D.base.σ)
    (S' : Finset (D.base.σ × D.base.σ)), Λ.Drops →
  (∀ p ∈ r.attempts, (p.1.1 = 0 → p.1.2 < r.kept) ∧ (p.2.1 = 0 → p.2.2 < r.fresh)) →
  (∀ s, let n := ((coefficients r).filter fun x => Λ.part r x.1 x.2.1 = s).length
    (s ∉ S → n = 0) ∧ (n = 0 ∨ 512 ≤ n) ∧ n ≤ 81920 ∧ longLines n ≤ #{l ∈ range (D.lines r) | Λ.line r .nonce l = s}) →
  (∀ s s', let n := ((seats r fun P => (D.lay P).slots).filter fun x =>
      Λ.part r x.1.1 x.2.1 = s ∧ Λ.test r x.1.1 x.2.1 x.2.2 = s').length
    ((s, s') ∉ S' → n = 0) ∧ n ≤ 7424 ∧
      shortLines n ≤ ∑ u, #{l ∈ range (D.digits r u) | Λ.line r (.digit u) l = s ∧ Λ.digit r u l = s'}) →
  mean (openings D.batch r) (fun o => ind (¬ ∀ P, ∀ i < made r P, o.Gives D.batch 0 r P i)) ≤ #S / 30 + #S' / 1024
end ExactSeeds.SlotBatch.Prep.Design
