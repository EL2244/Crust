import Refine.GyreHelpedBatch.Proof.EnginePlan
/-! # The relation between the crate's helper and the specification's, step by step -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable (O : Oracles) {g : Geometry} {α P : Type} (w : Part g α) (I : shows.Program P) (Y : P → α → Prop)
abbrev Part.pub : (Fin g.κ → Fq) →ₗ[Fq] Fq := At g.κ (helperPt w.me)
def Part.planOf (τ τ' : ℕ → Fq) : Plan g.κ Fq α := batch g w.pub w.z.randoms w.z.covers τ τ' (w.c τ)
def Part.ending (τ τ' : ℕ → Fq) (a : α) (log : List (Show Fq × (Fin g.κ → Fq))) : Plan g.κ Fq α :=
  check g w.pub w.z.randoms τ τ' log (.pass a)
def Part.last (τ τ' : ℕ → Fq) (a : α) (i : ℕ) (F G H : Ext Fq) : Plan g.κ Fq α := lastOpen g w.z.randoms τ τ' i F G H (.pass a)
def Part.first : Deal.Count := ⟨w.z.randoms, w.z.covers⟩
def second (κ : ℕ) (l : List (Show Fq × Fq)) : Deal.Count := ⟨(checkCounts κ (pairsOf l)).1, (checkCounts κ (pairsOf l)).2⟩
theorem node_eq (y : Helper g) : y.node O w = (w.planOf (y.held O w 0).1 (y.held O w 1).1).run y.view := rfl

/-- Two states with the same takes. -/
structure Same (y y' : Helper g) : Prop where
  rid : y'.rid = y.rid
  got : y'.got = y.got
  counts : y'.counts = y.counts
  takes : takesIn y'.view = takesIn y.view
variable {O w}
theorem Same.held {y y' : Helper g} (h : Same y y') (k : ℕ) : y'.held O w k = y.held O w k := by
  simp only [Helper.held, Helper.streams, h.rid, h.got, h.counts, h.takes]
theorem Same.node {y y' : Helper g} (h : Same y y') {l} (e : y'.view = y.view ++ l) : y'.node O w = (y.node O w).run l := by
  rw [node_eq, node_eq, h.held, h.held, e, run_append]
variable (O w)

variable (x : engine.Helper P) (y : Helper g)
/-- Before the program runs. -/
structure Early : Prop where
  core : Core O w x
  log : IsLog x.log []
  chunk : Coins x.chunk.val [0, 0]
  program : Implements w.pub I w.z Y x.program w.c
/-- From the first take to the second. -/
structure Ran (τ cv : ℕ → Fq) (l : List (Show Fq × Fq)) : Prop where
  core : Core O w x
  named : Named y x
  stage : y.stage = .running
  cap : w.z.randoms + w.z.covers ≤ 2 ^ 24
  takes : takesIn y.view = 1
  echoes : echoesIn y.view = 0
  got : y.got.length = 1
  held : y.held O w 0 = (τ, cv)
  tested : Holds x.tested.val ((List.range w.z.randoms).map τ)
  log : IsLog x.log l
  small : ∀ s ∈ l, Small s.1.pairs
  chunk : Coins x.chunk.val [0, 0]
/-- While the program runs. -/
structure Running (τ cv : ℕ → Fq) (l : List (Show Fq × Fq)) (lg) (cur : Circ g.κ Fq α) : Prop extends Ran O w x y τ cv l where
  step : x.step = .Run
  counts : y.counts = [w.first]
  randoms : Holds x.randoms.val ((List.range w.z.randoms).map τ)
  covers : Holds x.covers.val ((List.range w.z.covers).map cv)
  logged : Logged w.pub l lg
  pairs : y.pairs = pairsOf l
  used : coversUsed y.view = l.length
  few : l.length ≤ w.z.covers
  tail : ∀ i ∈ y.view.getLast?, i = .taken ∨ ∃ o, i = .shown o
  plan : ∀ τ', (w.planOf τ τ').run y.view = cur.plan (w.ending τ τ') lg
/-- A round of shows is out. -/
structure Pending (τ : ℕ → Fq) (i j : ℕ) (xs : List (Show Fq)) (k : List (Fin g.κ → Fq) → Circ g.κ Fq α) : Prop where
  asks : Asks τ i x.pending.val xs
  masks : Holds x.pending_masks.val (masks τ i x.pending.val)
  random : x.at_random.val = i + keptIn x.pending.val
  cover : x.at_cover.val = j + xs.length
  within : j + xs.length ≤ w.z.covers
  next : ∀ o (outs : Slice shows.Out), o.length = xs.length → Answers w.pub τ i x.pending.val o outs.val →
    I.take x.program outs ⦃ p => Runs w.pub I w.z Y τ (k o) p x.fresh (i + keptIn x.pending.val) (j + xs.length) ⦄
/-- The log of a check. -/
structure Ended (l : List (Show Fq × Fq)) (a : α) : Prop where
  log : IsLog x.log l
  shows : l.length ≤ 2 ^ 24
  pairs : pairsOf l ≤ 2 ^ 28
  plan : nats x.plan.val = scheduleTo 8 (pairsOf l)
  result : Y x.program a
/-- From the second take on. -/
structure Checking (τ τ' cv : ℕ → Fq) (l : List (Show Fq × Fq)) (a : α) : Prop extends Ended Y x l a where
  core : Core O w x
  named : Named y x
  stage : y.stage = .running
  takes : takesIn y.view = 2
  held : y.held O w 1 = (τ', cv)
  randoms : Holds x.randoms.val ((List.range (second g.κ l).random).map τ')
  covers : Holds x.covers.val ((List.range (second g.κ l).cover).map cv)
  tested : Holds x.tested.val ((List.range w.z.randoms).map τ)
/-- The claim `c` fits the schedule and the counts, and the helper holds its vectors. -/
structure Holding (κ : ℕ) (l : List (Show Fq × Fq)) (c : Claim) : Prop where
  fuel : c.len ≤ 16 ^ (c.fuel + 1)
  len : c.len ≤ 2 ^ 28
  sched : (scheduleTo 8 (pairsOf l)).drop c.f = scheduleTo (c.fuel + 1) c.len
  random : c.i + (scheduleTo (c.fuel + 1) c.len).length * coinShares κ + 16 * keptBy (scheduleTo (c.fuel + 1) c.len) + 48 = (second κ l).random
  cover : c.j + 16 * keptBy (scheduleTo (c.fuel + 1) c.len) = (second κ l).cover
  first : c.f = 0 → c.len = pairsOf l
  read : c.f = 0 → 16 < c.len → ∃ γ, IsCoin x.gamma γ ∧ c.u = ((lefts l γ).getD · 0) ∧ c.v = ((rights l).getD · 0)
  vecs : ¬ (c.f = 0 ∧ 16 < c.len) → Coins x.u.val ((List.range c.len).map c.u) ∧ Coins x.v.val ((List.range c.len).map c.v)
  z : IsCoin x.z c.z
/-- Within a fold. -/
structure Folding (τ τ' cv : ℕ → Fq) (l : List (Show Fq × Fq)) (a : α) (c : Claim) : Prop
    extends Checking O w Y x y τ τ' cv l a, Holding x g.κ l c where
  chunk : Coins x.chunk.val [c.a τ', c.b τ']
  at_cover : x.at_cover.val = c.j + 16 * shownOf c.len
/-- The key's name and the shape. -/
def Keeps : Prop := bytes x.kid.val = w.kid ∧ nats x.shape.val = [g.M, g.h, g.κ]

/-- The relation, by the crate's step. -/
def Inv : Prop := match x.step with
  | .Start => Early O w I Y x ∧ y = .new g
  | .Deal => Early O w I Y x ∧ y = { Helper.new g with stage := .nonces }
  | .First => Early O w I Y x ∧ Named y x ∧ y.stage = .running ∧ w.z.randoms + w.z.covers ≤ 2 ^ 24 ∧ y.view = [.dealt] ∧
      y.counts = [w.first] ∧ y.got = [] ∧ y.pairs = 0 ∧ IsOwn x.own w.first (y.streams O w 0) w.me
  | .Run => ∃ τ cv l log xs k i, Running O w x y τ cv l log (.ask xs k) ∧ Pending w I Y x τ i l.length xs k
  | .Echo => ∃ τ cv l a, Ran O w x y τ cv l ∧ Ended Y x l a ∧ y.counts = [w.first, second g.κ l] ∧
      IsOwn x.own (second g.κ l) (y.streams O w 1) w.me ∧
      ∀ τ', (w.planOf τ τ').run y.view = .echo (.take (.echo (opening w.pub τ' w.z.randoms τ l (.pass a))))
  | .Dealt => ∃ τ τ' cv l a, Checking O w Y x y τ τ' cv l a ∧ Coins x.chunk.val [0, 0] ∧ echoesIn y.view = 1 ∧
      coversUsed y.view = 0 ∧ x.at_cover.val = 0 ∧ x.at_random.val = 0 ∧ y.node O w = .echo (opening w.pub τ' w.z.randoms τ l (.pass a))
  | .Coin f => if f.val = 0 then ∃ τ τ' cv l a, Checking O w Y x y τ τ' cv l a ∧ Coins x.chunk.val [0, 0] ∧ echoesIn y.view = 2 ∧
        coversUsed y.view = 0 ∧ x.at_cover.val = 0 ∧ x.at_random.val = coinShares g.κ ∧
        Holds x.sent.val ((List.range (coinShares g.κ)).map fun t => τ' (0 + t)) ∧ y.node O w = opening w.pub τ' w.z.randoms τ l (.pass a)
      else ∃ τ τ' cv l a c hl, Folding O w Y x y τ τ' cv l a c ∧ f.val = c.f + 1 ∧ echoesIn y.view = 3 + c.f ∧
        coversUsed y.view = c.j + 16 * shownOf c.len ∧ x.at_random.val = c.start + 16 * shownOf c.len + coinShares g.κ ∧
        Holds x.h_masks.val hl ∧ hl.length = 16 * shownOf c.len ∧
        Holds x.sent.val ((List.range (coinShares g.κ)).map fun t => τ' (c.start + 16 * shownOf c.len + t)) ∧
        y.node O w = c.opens w.pub τ' (w.last τ τ' a) (coinsOf (shownOf c.len) hl)
  | .Folded f => ∃ τ τ' cv l a c, Folding O w Y x y τ τ' cv l a c ∧ f.val = c.f ∧ echoesIn y.view = 2 + c.f ∧
      coversUsed y.view = c.j ∧ x.at_random.val = c.start + 16 * shownOf c.len ∧
      Holds x.h_masks.val ((List.range (16 * shownOf c.len)).map fun t => τ' (c.start + t)) ∧ y.node O w = c.plan w.pub τ' (w.last τ τ' a)
  | .FoldEcho f => ∃ τ τ' cv l a c hl, Folding O w Y x y τ τ' cv l a c ∧ f.val = c.f ∧ echoesIn y.view = 2 + c.f ∧
      coversUsed y.view = c.j + 16 * shownOf c.len ∧ x.at_random.val = c.start + 16 * shownOf c.len ∧
      Holds x.h_masks.val hl ∧ hl.length = 16 * shownOf c.len ∧
      y.node O w = .echo (c.opens w.pub τ' (w.last τ τ' a) (coinsOf (shownOf c.len) hl))
  | .Sealed => ∃ τ τ' cv l a F G H ρ, Checking O w Y x y τ τ' cv l a ∧ Coins x.u.val [F] ∧ Coins x.v.val [G] ∧ IsCoin x.z H ∧
      x.at_random.val + 16 = (second g.κ l).random ∧ IsCoin x.last_coin ρ ∧ lastCoin y.view = ofFn ρ ∧
      y.node O w = w.last τ τ' a x.at_random.val F G H
  | .Final => Core O w x ∧ Named y x ∧ y.stage = .running ∧ ∃ a vs, Y x.program a ∧ Holds x.sent.val vs ∧ vs.length = 64 ∧
      y.node O w = .list (vs.map (·, g.D₀)) fun ps =>
        if ∀ s : Fin g.κ, (laneExt ps 0 s).mul (laneExt ps 16 s) = laneExt ps 32 s then .echo (.pass a) else .stop
  | .Last => Core O w x ∧ Named y x ∧ y.stage = .running ∧ ∃ a, Y x.program a ∧ y.node O w = .echo (.pass a)
  | .Passed => Keeps w x ∧ Named y x ∧ y.stage = .passed ∧ ∃ a, Y x.program a ∧ y.node O w = .pass a
  | .Failed => Keeps w x ∧ y.stage = .failed

/-- A step's result against the specification's. -/
def Agrees (r : core.result.Result (alloc.vec.Vec U8) Abort) : Except Abort (Bytes × Helper g) → Prop
  | .ok p => ∃ v, r = .Ok v ∧ Sent v p.1 ∧ Inv O w I Y x p.2 ∧ x.step ≠ .Failed
  | .error e => r = .Err e ∧ Keeps w x
variable {O w x}
theorem Core.keeps (h : Core O w x) : Keeps w x := ⟨h.kid, h.shape⟩
end Refine.GyreHelpedBatch
