import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.Class
import Rust.MoulinMajorityFull.Types.Batch
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {m : Prog}

def newRoom (K : ℕ) : ℕ := 45056 * (K / 4) + 22528 * (K / 4) + 4000 * K

structure CircuitAt (m : Prog) (x : batch.Circuit) (K : ℕ) (e : ℕ → Fp) (made : ℕ → Ys → ℕ → Fp)
    (p : ℕ → Ys → ℕ → Fp) : Prop where
  blocks : x.blocks.val.length = K / 4
  block : ∀ b (hb : b < x.blocks.val.length), BlockAt m x.blocks.val[b] (after (247808 * b) e) ∧
    (wv x.blocks.val[b].product).listed = 0 ∧ m.Has (wv x.blocks.val[b].product) 11264 (made b)
  coins : x.coins.val.length = K
  coin : ∀ i (hi : i < x.coins.val.length), ∃ B Q, CoinBits m x.coins.val[i] B
    (fun j => bit (e (61952 * K + 764 * i + j))) ∧ CoinPairs m x.coins.val[i] Q (p i) ∧ segsOf x.coins.val[i].comparisons = []

structure ShownIs (m : Prog) (ys : Ys) (s : batch.Revealed) (i : ℕ) (o : Outputs Fp) : Prop where
  number : s.number.val = i
  nx : ∀ g < 2816, ((o.revealed i).getD 0) g = ys (s.nx.val + g)
  u : (wv s.u.values).len = 256 ∧ ∀ j < 256, m.val ys ((wv s.u.values).get m.lists j) = o.shared (.cross i) j
  coin : (wv s.coin.values).len = 121 ∧ ∀ j < 121, m.val ys ((wv s.coin.values).get m.lists j) = o.shared (.noise i) j

end Refine.MoulinMajorityFull.Batch
