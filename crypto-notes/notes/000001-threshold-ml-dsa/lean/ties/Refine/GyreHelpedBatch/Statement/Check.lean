import Refine.GyreHelpedBatch.Statement.Values
/-! # The arithmetic of the batch check

The calls of `check.rs` compute the values that the model's `fold` and `check` name. No test or refusal of a batch is claimed here:
the degree test, the last test, the stop at a node, the coins and the caps stand in `Statement/Engine`. The definitions below repeat
the local definitions of `fold` and `check` (`Copies`): a fold of `K` chunks on vectors of `len` entries has its base nodes from `lo` to `K`, with `lo = 0` for the
last fold, whose random chunk stands at node 0. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable (K lo len : ℕ)
/-- The entries of a chunk. -/
def entries : ℕ := if lo = 0 then 1 else (len + K - 1) / K
/-- Entry `p` of the interpolation of the chunks of `w` at `x`. -/
def atNode (w : ℕ → Ext Fq) (mask x : Ext Fq) (p : ℕ) : Ext Fq := interp lo (K + 1 - lo) (fun c => chunk K len w mask c p) x
/-- The nodes at which the inner product is shown. -/
def shownNodes : List ℕ := (List.range' lo (2 * K + 1 - 2 * lo)).filter (· ≠ K)
/-- The inner products at these nodes. -/
def inners (u v : ℕ → Ext Fq) (a b : Ext Fq) : List (Ext Fq) := (shownNodes K lo).map fun c : ℕ =>
  ∑ p ∈ range (entries K lo len), (atNode K lo len u a (.of (c : Fq)) p).mul (atNode K lo len v b (.of (c : Fq)) p)
/-- The vector at the coin `r`. -/
def atCoin (w : ℕ → Ext Fq) (mask r : Ext Fq) : List (Ext Fq) := (List.range (entries K lo len)).map (atNode K lo len w mask r)
/-- The claim at the coin `r`, from the kept inner products `H` in the order of the shown nodes and the old claim `z`. -/
def claimAt (H : List (Ext Fq)) (z r : Ext Fq) : Ext Fq :=
  let Hs (c : ℕ) : Ext Fq := H.getD (if c < K then c - lo else c - lo - 1) 0
  interp lo (2 * K + 1 - 2 * lo) (fun c => if c = K then z - ∑ c' ∈ Ico 1 K, Hs c' else Hs c) r
/-- The weights of the base nodes at the coin `r`. -/
def baseWeights (r : Ext Fq) : List (Ext Fq) := (List.range' lo (K + 1 - lo)).map fun j => nodeWeight lo (K + 1 - lo) j r
/-- The value `x` holds the fold: its shape, its nodes, and the weights from the base nodes to the others. -/
structure IsFold (x : check.Fold) : Prop where
  range : 1 ≤ K ∧ K ≤ 16 ∧ lo ≤ 1 ∧ len ≤ 2 ^ 28
  shape : nats [x.chunks, x.n] = [K, entries K lo len] ∧ (x.masked = true ↔ lo = 0)
  base : nats x.base.val = List.range' lo (K + 1 - lo)
  extra : nats x.extra.val = List.range' (K + 1) (K - lo)
  ext : Rows x.ext.val ((List.range' (K + 1) (K - lo)).map fun e : ℕ => (List.range' lo (K + 1 - lo)).map fun b : ℕ =>
    nodeWeight lo (K + 1 - lo) b (.of (e : Fq)) 0)

/-- The value `x` holds the shows of a batch, each with the point that it left. -/
structure IsLog (x : check.Log) (l : List (Show Fq × Fq)) : Prop where
  xs : Holds x.xs.val (l.flatMap fun s => s.1.pairs.map (·.1))
  ys : Holds x.ys.val (l.flatMap fun s => s.1.pairs.map (·.2))
  starts : nats x.starts.val = (List.range l.length).map fun t => ((l.take t).map (·.1.pairs.length)).sum
  lin : Holds x.lin.val (l.map (·.1.lin))
  res : Holds x.res.val (l.map (·.2))
/-- The pairs of a log, and the two vectors and the right side of the first claim at the coin `γ`. -/
def pairsOf (l : List (Show Fq × Fq)) : ℕ := (l.map (·.1.pairs.length)).sum
def lefts (l : List (Show Fq × Fq)) (γ : Ext Fq) : List (Ext Fq) :=
  (l.mapIdx fun t s => s.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten
def rights (l : List (Show Fq × Fq)) : List (Ext Fq) := (l.map fun s => s.1.pairs.map fun p => Ext.of p.2).flatten
def total (l : List (Show Fq × Fq)) (γ : Ext Fq) : Ext Fq := (l.mapIdx fun t s => (γ.pow (t + 1)).scale (s.2 - s.1.lin)).sum

/-- **Counts.** The folds of a log of at most `2^28` pairs, and the random sharings and covers that its check takes. -/
def Counts : Prop := ∀ pairs : Usize, pairs.val ≤ 2 ^ 28 → check.schedule pairs ⦃ r => nats r.val = schedule pairs ⦄ ∧
  ∀ k : Usize, 1 ≤ k.val → k.val ≤ 128 → engine.coin_sharings k ⦃ r => r.val = coinShares k ⦄ ∧
    engine.check_counts k pairs ⦃ a b => (a.val, b.val) = checkCounts k pairs ⦄
/-- **Logs.** A log takes each show with its point, and making room changes nothing. -/
def Logs : Prop := check.Log.Insts.CoreDefaultDefault.default ⦃ x => IsLog x [] ⦄ ∧ ∀ x l, IsLog x l → l.length < 2 ^ 25 →
  pairsOf l < 2 ^ 57 → x.pairs ⦃ n => n.val = pairsOf l ⦄ ∧
  (∀ v : Slice shows.Show, v.val.length < 2 ^ 25 → (∀ s ∈ v.val, Small s.pairs.val) → x.reserve v ⦃ x' => x' = x ⦄) ∧
  ∀ s y (r : U32) (p : Fq), IsShow s y → Small y.pairs → r.val = p.val → x.record s r ⦃ x' => IsLog x' (l ++ [(y, p)]) ⦄
/-- **Folds** on held vectors: the fold, the test that the coin is no node, the weights, the products, and the vectors and the
claim at the coin. -/
def Folds : Prop := ∀ K lo len,
  (∀ (k n : Usize) (masked : Bool), k.val = K → n.val = len → 1 ≤ K → K ≤ 16 → len ≤ 2 ^ 28 → lo = (if masked then 0 else 1) →
    check.Fold.new k n masked ⦃ x => IsFold K lo len x ⦄) ∧
  ∀ x, IsFold K lo len x → ∀ r ρ, IsCoin r ρ →
    check.on_node x r ⦃ b => b = true ↔ IsNode lo (2 * K + 1 - 2 * lo) ρ ⦄ ∧
    (do let b ← engine.fold_base x; check.lagrange_at b.slice r) ⦃ w => Coins w.val (baseWeights K lo ρ) ⦄ ∧
    (∀ (H : Slice _) H' z z', Coins H.val H' → H'.length = (shownNodes K lo).length → IsCoin z z' →
      check.claim_at_coin x H z r ⦃ c => IsCoin c (claimAt K lo H' z' ρ) ⦄) ∧
    ∀ (u : Slice _) u' a a', Coins u.val u' → u'.length = len → IsCoin a a' →
      (∀ w : Slice _, Coins w.val (baseWeights K lo ρ) → check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry x u w a ⦃ o =>
        Coins o.val (atCoin K lo len (u'.getD · 0) a' ρ) ⦄) ∧
      ∀ (v : Slice _) v' b b', Coins v.val v' → v'.length = len → IsCoin b b' →
        check.products extension.Ext16.Insts.Gyre_helpedCheckEntry extension.Ext16.Insts.Gyre_helpedCheckEntry x u v (a, b) ⦃ o =>
          Coins o.val (inners K lo len (u'.getD · 0) (v'.getD · 0) a' b') ⦄
/-- **The first fold**, read from a log of at most `2^24` shows and `2^28` pairs. -/
def Joins : Prop := ∀ x l, IsLog x l → l.length ≤ 2 ^ 24 → pairsOf l ≤ 2 ^ 28 → ∀ c γ, IsCoin c γ →
  check.first_total x c ⦃ z => IsCoin z (total l γ) ⦄ ∧ check.first_left x c ⦃ u => Coins u.val (lefts l γ) ⦄ ∧
  ∀ K f, IsFold K 1 (pairsOf l) f →
    check.first_products f x c ⦃ o => Coins o.val (inners K 1 (pairsOf l) ((lefts l γ).getD · 0) ((rights l).getD · 0) 0 0) ⦄ ∧
    ∀ (w : Slice _) ρ, Coins w.val (baseWeights K 1 ρ) →
      check.first_at_coin f x c w ⦃ o => Coins o.val (atCoin K 1 (pairsOf l) ((lefts l γ).getD · 0) 0 ρ) ⦄ ∧
      check.at_coin U32.Insts.Gyre_helpedCheckEntry f x.ys.slice w 0#u32 ⦃ o =>
        Coins o.val (atCoin K 1 (pairsOf l) ((rights l).getD · 0) 0 ρ) ⦄
def Checks : Prop := Wide → Counts ∧ Logs ∧ Folds ∧ Joins

/-- **The definitions above are the model's.** A fold shows the inner products less masks and goes on with the vectors and the claim
at the coin. The crate logs a kept show without its mask and with the kept point, where the model logs it masked and with the opened
lanes, and both give one first claim. -/
def Copies : Prop :=
  (∀ (ab : List (Ext Fq × Ext Fq)) l k, (prodShow ab l k).value = (ab.map fun p => p.1.mul p.2).sum k - l) ∧
  (∀ {α : Type} (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) τ' f K lo a b i len u v z
      (k : ℕ → Ext Fq → (ℕ → Ext Fq) → (ℕ → Ext Fq) → Ext Fq → Plan g.κ Fq α), lo ≤ 1 → 1 ≤ K →
    fold g pub τ' f K lo a b i len u v z k =
      .show ((shownNodes K lo).flatMap fun c : ℕ => ofFn fun e : Fin 16 => prodShow ((List.range (entries K lo len)).map fun p =>
          (atNode K lo len u a (.of (c : Fq)) p, atNode K lo len v b (.of (c : Fq)) p))
          (τ' (i + 16 * (if c < K then c - lo else c - lo - 1) + e)) e)
        fun o => .echo <| coinPlan g τ' (i + 16 * (shownNodes K lo).length) (.coin (f + 1)) fun r =>
          if IsNode lo (2 * K + 1 - 2 * lo) r then .stop else
            k (i + 16 * (shownNodes K lo).length + coinShares g.κ) r (atNode K lo len u a r) (atNode K lo len v b r)
              (claimAt K lo ((List.range (2 * K - 2 * lo)).map fun t (e : Fin 16) =>
                kept pub (τ' (i + 16 * t + e)) (o.getD (16 * t + e) 0)) z r)) ∧
  ∀ {κ : ℕ} (pub : (Fin κ → Fq) →ₗ[Fq] Fq) (log : List ((Show Fq × (Fin κ → Fq)) × Fq)) γ,
    let l : List (Show Fq × Fq) := log.map fun x => (⟨x.1.1.pairs, x.1.1.lin + x.2⟩, kept pub x.2 x.1.2)
    let m := log.map (·.1)
    lefts l γ = (m.mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten ∧
    rights l = (m.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten ∧
    total l γ = (m.mapIdx fun t x => (γ.pow (t + 1)).scale (pub x.2 - x.1.lin)).sum
end Refine.GyreHelpedBatch
