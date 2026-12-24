import Refine.MoulinCore.Statement.Readings.Fips
import Refine.MoulinCore.Statement.Readings.Signing
open Moulin Moulin.Proof.Nonce
/-! # Claims on parameter sets, the choice of the offset and the rejection statistic -/
noncomputable section
namespace Refine.MoulinCore
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Rust Shared.Games Moulin.Proof moulin_core MoulinMajority Refine.Moulin Refine.Moulin.Steer Refine.Moulin.Gate
open Shared.Gauss (Chal conj)

/-- The key of a set, and its number, signers, scales, lifts, widths, caps, window, margin and dithers. -/
def numbers (c : params.Params) : params.KeyDist × List ℤ := (c.key, [(c.id.val : ℤ), c.signers.val] ++ ints c.scales.val ++
  (nats (c.lifts.val ++ c.widths.val ++ c.caps.val ++ c.window.val)).map Nat.cast ++ [c.margin.val] ++
  c.dithers.val.flatMap fun d => [(d.draws.val : ℤ), d.extra.val])
/-- FIPS_SMALL and FIPS_LARGE hold the rows of the model, all six sets hold these numbers, their dithers meet
the premise of sample, and the calls read them. -/
structure Sets : Prop where
  small : params.FIPS_SMALL ⦃ c => ClassReads c .c32 ∧ c.id.val = 1 ∧ c.signers.val = 40 ∧ c.key = .Fips204 ⦄
  large : params.FIPS_LARGE ⦃ c => ClassReads c .c128 ∧ c.id.val = 2 ∧ c.signers.val = 128 ∧ c.key = .Fips204 ⦄
  scale : ∀ c b, params.Params.scale c b ⦃ r => r = at2 c.scales (if b.val < 5 then 0 else 1) ⦄
  lift : ∀ c g, params.Params.lift c g ⦃ r => r = at2 c.lifts (if g.val < 1280 then 0 else 1) ⦄
  rows : [params.FIPS_SMALL, params.FIPS_LARGE, params.WIDE_SMALL, params.WIDE_LARGE, params.FIPS_SMALL_NARROW,
      params.FIPS_LARGE_NARROW].map (fun x => numbers <$> x) = List.map ok [
    (.Fips204, [1, 40, 5, 20, 196608, 49152, 72303, 11447, 181888, 3184000000, 1341888974713, 10705314658420, 122,
      20, 715 * 2 ^ 44, 19, 925 * 2 ^ 41]),
    (.Fips204, [2, 128, 6, 24, 163840, 40960, 121404, 17471, 181888, 3184000000, 1608560234020, 10207528307714, 122,
      20, 658 * 2 ^ 44, 19, 754 * 2 ^ 41]),
    (.Wide, [32, 32, 4, 20, 245760, 49152, 64610, 10230, 205062, 2441406250, 1101273326709, 11154463868027, 122,
      20, 715 * 2 ^ 44, 19, 925 * 2 ^ 41]),
    (.Wide, [128, 128, 5, 30, 196608, 32768, 101400, 18780, 250040, 3600000000, 1516013002906, 10380283139127, 122,
      20, 508 * 2 ^ 44, 19, 830 * 2 ^ 41]),
    (.Fips204, [3, 70, 5, 20, 196608, 49152, 59657, 11640, 181888, 3184000000, 1341888974713, 10705314658420, 122,
      20, 661 * 2 ^ 43, 19, 651 * 2 ^ 41]),
    (.Fips204, [4, 128, 6, 24, 163840, 40960, 103884, 13503, 181888, 3184000000, 1608560234020, 10207528307714, 122,
      20, 527 * 2 ^ 44, 19, 509 * 2 ^ 41])]
  dithers : ∀ x ∈ [params.FIPS_SMALL, params.FIPS_LARGE, params.WIDE_SMALL, params.WIDE_LARGE, params.FIPS_SMALL_NARROW,
    params.FIPS_LARGE_NARROW], x ⦃ c => ∀ d ∈ c.dithers.val, d.draws.val ≤ 20 ∧ (Sampler.weights d.draws.val d.extra.val).sum * 155 < 2 ^ 62 ⦄
  find : ∃ a, params.PARAM_SETS = ok a ∧ a.val.map ok = [params.FIPS_SMALL, params.FIPS_LARGE, params.WIDE_SMALL, params.WIDE_LARGE] ∧
    (∀ n, params.named n ⦃ r => r = a.val.find? (·.id.val = n.val) ⦄) ∧
    ∀ key n, params.for_signers key n ⦃ r => r = a.val.find? fun c => c.key = key ∧ key = .Fips204 ∧ n.val ≤ c.signers.val ⦄
  narrow : ∃ x y, params.FIPS_SMALL_NARROW = ok x ∧ params.FIPS_LARGE_NARROW = ok y ∧
    ∀ n : Usize, params.narrow_for_signers n = ok (if n.val ≤ 70 then some x else if n.val ≤ 128 then some y else none)

/-- The constants of the nonce, the noise, the mask and the wide key. -/
structure Constants : Prop where
  signs : IntsAre dist.M.val M ∧ IntsAre dist.V.val V
  thresholds : dist.THRESHOLDS.val.map (fun x => (x.1.val, x.2.1.val, x.2.2.val)) = List.ofFn fun k : Fin 13 => (min k.val 11, th k, 31 + min k.val 11)
  counts : nats [dist.SIGNS, dist.BITS, dist.COORDINATES, dist.MOST_ATTEMPTS, dist.NUMBERS, dist.NUMBER_BITS, dist.NOISE_BITS,
    dist.NOISE_PERIOD, dist.CANDIDATES, dist.CANDIDATE_BITS, dist.CELLS] = [14, 7, 2816, 32, 12, 46, 124, 31, 2, 44, 120] ∧
    dist.CELL_LOG.val = 37 ∧ dist.BLOCK = ok 11264#usize ∧ dist.ATTEMPTS = ok 4#usize ∧ dist.TOP_BITS = ok 7#usize
  scale : dist.ALPHA.val = 472433829120 ∧ dist.NOISE_SCALE = ok 2834602974720#u64
  wide : ints params.WIDE_S1.val = [1, 2, 4, 8, 15] ∧ ints params.WIDE_S2.val = [1, 1, 2, 2]

/-- pick gives the first of the sixteen best offsets whose challenge passes the filter, with its high bits, commitment hash
and challenge, or none. -/
structure Picks (X : moulin_core.Ext) : Prop where
  table : ∀ m rho A, MatrixIs m rho A → pick.OffsetTable.new m ⦃ t => TableIs t A ⦄
  choice : ∀ t A (r : Row) (margin : I32) mu (x : Slice U16) P, TableIs t A → r.near = 122 → margin.val = 122 → Phased x.val P →
    pick.pick t margin mu x ⦃ o => Option.Rel (PickIs A P) o (steerOf r X.H A (bytes mu.val) P) ⦄
  offset : ∀ (p : pick.Pick) (k : Fin 8192), p.offset.val = k.val → pick.Pick.impl.offset p ⦃ y => IntsAre y.val (shiftInt k) ⦄

/-- The cells that an opened statistic admits, and the public factors of the statistic for a challenge in {-1, 0, 1}. -/
structure Statistic : Prop where
  admitted : ∀ k (r : Row) (v : U64) (x : Fp), RowIs k r → v.val = x.val →
    statistic.admitted k v ⦃ a => ∀ j < 120, (a.val[j]! = true ↔ Admitted r x j) ⦄
  factors : ∀ g k (r : Row) (c cc : Array I64 256#usize) (ch : Chal) (sd : Slice U64) (d : ℕ → Fp), RowIs k r → r.sc1 ≤ 4096 →
    IntsAre c.val ch → (∀ i, |ch i| ≤ 1) → IntsAre cc.val (Shared.Gauss.times ch (conj ch)) →
    (Below Moulin.P sd.val fun n : Fin 2816 => slot d (n / 256) (n % 256)) →
    statistic.factors_on g k c cc sd ⦃ v => Below Moulin.P v.val fun n : Fin 3201 =>
      if 3072 ≤ n.val ∧ n.val < 3200 then factor r ch d n * gramScale g r else factor r ch d n ⦄
  weights : ∀ (g : statistic.Gram) k (r : Row), RowIs k r → 0 < r.sc1 → r.sc1 ≤ 4096 → r.sc2 ≤ 4096 →
    g.weights k ⦃ w => IntsAre w.val (match g with
      | .Scaled => ![(r.sc1 : ℤ) ^ 2, (r.sc2 : ℤ) ^ 2] | .ScaleFree => ![1, ((r.sc2 / r.sc1 : ℕ) : ℤ) ^ 2]) ⦄ ∧
    g.to_scale_free k ⦃ x => x.val = (match g with | .Scaled => ((r.sc1 : Fp) ^ 2)⁻¹ | .ScaleFree => (1 : Fp)).val ⦄
end Refine.MoulinCore
