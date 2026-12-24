import Refine.GyreHelpedBatch.Statement.Values
/-! # Forms, their test and masks

A dealer gives each helper its points of a share and of one level of each value, as the model's `Deal` says for the list of
levels `[l]`. The crate has one level, draws each use from a stream of its own, and adds pads in a call of their own. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable (O : Oracles)
/-- The byte that names a use of the model (`Deal.Use.tag`) in the crate: share, level, pad, mask, pad of a mask. -/
def useByte : ℕ → ℕ | 3 => 0 | 4 => 2 | 5 => 3 | 6 => 4 | _ => 1
/-- The stream from party `a` to party `b` in a run, under their run key. A place is a use with a number. -/
def formStream (key run : Bytes) (a b : ℕ) : ℕ → Fq := fun x =>
  O.values (label "forms") [key, run, [.ofNat 256 (useByte x.unpair.1)], le 4 a, le 4 b] x.unpair.2
/-- The use of the model that the crate names. -/
def formUse (l : ℕ) : levels.Use → Deal.Use
  | .Share => .share | .Level => .level l | .Pad => .formPad | .Mask => .mask | .MaskPad => .maskPad
/-- The share and the level of each of `n` values, in turn. -/
def inTurn (l n : ℕ) (f : ℕ → Deal.Form → Fq) : List Fq := (List.range n).flatMap fun c => (Deal.forms [l]).map (f c)
/-- What party `p` deals, read through `key` and `blind`: its key if it is a holder, then its blind if it is a helper. Helpers are
the parties below `M`, and holder `i` is party `i` (`shared`) or `M + i`. -/
def dealtBy {N M : ℕ} (shared : Bool) (key : Fin N → Fin 284 → Fin 11 → Fq) (blind : Fin M → Ext Fq) (p : ℕ) : List Fq :=
  (if h : (shared ∨ M ≤ p) ∧ p - (if shared then 0 else M) < N then (ofFn (key ⟨_, h.2⟩)).flatMap ofFn else []) ++
    if h : p < M then ofFn (blind ⟨p, h⟩) else []
/-- The first sixteen columns fit degree `h`, and the next sixteen degree `l + h - 1`. -/
def FormFits {M : ℕ} (h l : ℕ) (L : Fin M → List Fq) : Prop :=
  ∀ e < 16, FitsOn univ h (fun a => (L a).getD e 0) ∧ FitsOn univ (l + h - 1) fun a => (L a).getD (16 + e) 0

/-- **Dealing in forms**, among at most 128 helpers with `h < M` seeds from `start` on, at a level of 1 to 128 lanes. -/
def DealsForms : Prop := ∀ (X : Streams) O, Draws X O → ∀ (run : Array U8 64#usize) (a : Usize), a.val < 2 ^ 32 →
  (∀ (m h holder : Usize) helps, m.val ≤ 128 → h.val < m.val → holder.val < 2 ^ 32 →
    levels.seeded m h a helps holder ⦃ r => nats r.val = (cycle m (if helps then a + 1 else holder) h).map (·.val) ⦄) ∧
  (∀ (m l : Usize) h start (seeds : alloc.vec.Vec Usize) (keys : Slice _) key (values : Slice U32) v, m.val ≤ 128 → h < m.val →
    1 ≤ l.val → l.val ≤ 128 → nats seeds.val = (cycle m start h).map (·.val) → Strings keys.val (ofFn (n := m) key) →
    Holds values.val v → v.length < 2 ^ 30 →
    (do let f ← levels.Form.new m l seeds; levels.deal f keys run a values) ⦃ d =>
      Rows d.points.val (ofFn fun b : Fin m => if b ∈ Deal.formSeeds m h start then [] else inTurn l v.length fun c f =>
        (Deal.formPoly (Deal.formSeeds m h start) (v.getD · 0) (fun j => formStream O (key j) (bytes run.val) a j) c f).eval
          (helperPt b)) ⦄) ∧
  ∀ (key : Array U8 32#usize) (b : Usize), b.val < 2 ^ 32 →
    let st := formStream O (bytes key.val) (bytes run.val) a b
    (∀ what l, levels.stream key run what a b ⦃ s => Yields X s fun i => st (Deal.place (formUse l what) i) ⦄) ∧
    (∀ what l (values : Slice U32) v plus, Holds values.val v → levels.pad key run what (a, b) values plus ⦃ r =>
      Holds r.val (v.mapIdx fun i y => if plus then y + st (Deal.place (formUse l what) i) else y - st (Deal.place (formUse l what) i)) ⦄) ∧
    ∀ (n : Usize) l, n.val < 2 ^ 30 →
      levels.from_streams key run (a, b) n ⦃ r => Holds r.val (inTurn l n fun c f => st (Deal.place f.use c)) ⦄
/-- **The test of form.** From its points of all dealings, share and level in turn, a helper gives the model's two combinations.
On the lists of all helpers the test refuses a column that misses its degree, and then decides the lane test. -/
def TestsForms : Prop :=
  (∀ N M l (shared : Bool) (F : Key.Forms Fq N M 284 11) c γ (points : Slice _) (keyed : Slice Usize) (blinds : Slice Bool),
    N ≤ 1024 → M ≤ 128 → (shared → M = N) → IsCoin c γ →
    let n := if shared then N else M + N
    Rows points.val ((List.range n).map fun p =>
      ((dealtBy shared F.key F.blind p).zip (dealtBy shared (F.keyAt l) (F.blindAt l) p)).flatMap fun x => [x.1, x.2]) →
    nats keyed.val = (List.range n).map (fun p => if shared ∨ M ≤ p then 3124 else 0) →
    blinds.val = (List.range n).map (fun p => decide (p < M)) →
    levels.combination c points keyed blinds ⦃ s v => IsCoin s (F.shareComb γ) ∧ IsCoin v (F.levelComb l γ) ⦄) ∧
  ∀ geo M h (l : Usize) (lists : Slice _) (L : Fin M → List Fq), IsGeometry geo ⟨M, h, 1⟩ → 1 ≤ l.val → l.val ≤ 128 →
    Rows lists.val (ofFn L) → (∀ a, (L a).length = 32) →
    (do let p ← levels.level_places l; let w ← levels.to_places geo.m p.slice; levels.test geo lists l w.slice) ⦃ r =>
      r = if ¬ FormFits h l L then .Err .Degree else if Key.LaneTest [l] (polysOf M 32 L) then .Ok () else .Err .Lane ⦄
/-- **Masks.** The `T` holders from `a` on take their points from streams, and the tables weigh these points at 0 and at the
other holders. -/
def Masks : Prop := ∀ n t a : Usize, 1 ≤ t.val → t.val ≤ n.val → n.val ≤ 1024 → a.val < 2 ^ 32 →
  levels.mask_seeds n t a ⦃ s => nats s.val = (cycle n a t).map (·.val) ∧
    (∀ (j : Fin n) (j' : Usize), j'.val = j → levels.is_seeded s.slice j' ⦃ b => b = true ↔ j ∈ Deal.maskSeeds n t a ⦄) ∧
    levels.mask_tables n s.slice ⦃ z rows => Holds z.val ((cycle n a t).map fun b => helperWeight (Deal.maskSeeds n t a) b 0) ∧
      Rows rows.val (ofFn fun j : Fin n => if j ∈ Deal.maskSeeds n t a then [] else
        (cycle n a t).map fun b => helperWeight (Deal.maskSeeds n t a) b (helperPt j)) ⦄ ⦄
def Levels : Prop := Wide → DealsForms ∧ TestsForms ∧ Masks
end Refine.GyreHelpedBatch
