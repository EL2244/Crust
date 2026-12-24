import Refine.Glaze.Statement.Parts.Ranges
import Glaze.Statement.CombTable
/-! # The exponential in the clear, as a dealer makes it (section 7 of specs/glaze.md) -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives read intProduct par)

/-- The lowest bit of word t of a stream, from place i on. -/
def fairBit (f : Flow) (i t : ℕ) : Bool := number (read f (i + 8 * t) 8) % 2 = 1
/-- One value of E from a chain of n bits and one more word. With K the count of leading ones and J the word mod 128, it is
K ln 2 plus point J of the comb, in units of ln 2 / (3 2^37) and mod P, or far if all n bits are one. -/
def exponential (f : Flow) (i n far : ℕ) : ℕ :=
  let K := ((List.range n).takeWhile (fairBit f i)).length
  let J := number (read f (i + 8 * n) 8) % 128
  if K = n then far else (K * (3 * 2 ^ 37) + Glaze.combIntegers.getD J 0) % Moulin.P

/-- **The comb is the model's**, comb::exponential computes the value above for chains of under 2^20 bits, and comb::share
gives t shares below P, all but the last drawn by below(P), that sum to the value mod P. -/
def Combs : Prop :=
  nats tables.COMB.val = Glaze.combIntegers ∧ ∀ d f i, Gives d f i →
    (∀ (n : Usize) (far : U64), n.val < 2 ^ 20 → comb.exponential d n far ⦃ e d' =>
      e.val = exponential f i n.val far.val ∧ Gives d' f (i + 8 * (n.val + 1)) ⦄) ∧
    ∀ (v : U64) (t : Usize), 1 ≤ t.val → Runs (comb.share d v t) (draws (below Moulin.P f) (t.val - 1) i) fun r y =>
      (∃ last < Moulin.P, nats r.1.val = y.1 ++ [last]) ∧ (((nats r.1.val).sum : ℕ) : F) = v.val ∧ Gives r.2 f y.2

end Refine.Glaze
