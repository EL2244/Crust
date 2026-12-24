import Glaze.Game.Quantum.Statement.Sessions
import Quantum.Extract.Statement.Front

/-! # Glaze's argument against calls in superposition: the board is realized

The games are those of `Glaze/Game/Statement/Extract`. The adversary may call all oracles in superposition. The simulator here differs from the classical
one in four points.

* The oracles that give digests are one compressed database (`Quantum/Extract`). The values behind a cheater's root are read by measuring it, node by node.
* A salted leaf that has opened is looked up in a list. Other values under its salt come from cells of their own.
* The root of an honest pool is written with all nodes on the way to the first leaf of an attempt, at most 17, each under a child that was drawn just before.
* The tries of an honest proof of work come from a private oracle under the name of the block.

So a slot makes one query of the database, one call of a private oracle or one call of the game below, or it adds a listed value. The simulated adversary is a
quantum adversary with the same slots and layers, which also holds the database. `Argues` ends at the board. `Statement/Whole` joins the layers.

**What stays ideal.** All that `Statement/Extract` lists stays ideal, but for the classical calls. Salts and the coins of a block are exact draws. The specification
reads them from seeds of 32 bytes, and no term pays for these seeds. The nine oracles are independent and typed, and one query gives a whole challenge.

**Cost.** Gates, time and memory are not counted, so all figures count queries alone. The database has an entry for each query, and the reduction measures it at most
`2²⁸` times for a use (`Measures`). Don and others put its time at `O(s l + s²)` for `s` queries and `l` measurements. At `2⁹⁶` queries, `2⁹⁶` classical calls and `2⁷⁷`
uses, `s` is near `2⁹⁷` and `l` is `2¹⁰⁵`. That gives `2²⁰²` and `2¹⁹⁴` steps, on entries of some kilobytes. At the largest counts of `ArgumentSizes` it gives `2²¹⁴` and `2²⁰²`.
The figure for `s` uses `digestReads`, which holds where the private oracles answer in their support. On all branches the reduction makes at most `2²⁷` classical
queries for a move (`Statement/Stores`), which gives `2²⁰⁴` and `2^198.6` at the first counts. `d` counts layers of oracle calls alone, and no claim bounds the depth of the measurements. A slot also
looks up the written points in superposition. The private oracles have infinite domains, and not all of their laws are uniform. So the simulator is cheap only with cheap quantum memory at quantum addresses, and with
private functions that are safe against quantum calls.

**Where the bound has content.** At the argument's level of 192 bits, salts have 24 bytes and digests have 48.
* Salts cost `4 d q/2¹⁹²`, which reaches 1 at `d q = 2¹⁹⁰` (`Void`).
* Digests cost about `1440 s³/2³⁸⁴` for `s` calls of either kind, at each depth. This passes 1 near `s = 2^124.5` (`Void`). It does so for a classical adversary too, so
  the classical lemma P is not a case of this one.
* The `l = 2²⁸ m` measurements for `m` uses cost `576 s² l/2³⁸⁴` in the four rounds and `64 s² l/2³⁸⁴` for extraction, also at each depth. At the largest counts of
  `ArgumentSizes` these are `2^-59.6` and `2^-62.7`, and the cubic term is `2^-70.1`.
* The four challenges of a proof each cost about `2 π² d q ε` for their error `ε`. The last has `ε = 2^-198`, which gives `2^-1.7` at `2¹²⁸` queries in `2⁶⁴` layers. So longer
  salts and digests alone do not mend the bound there. The set for 228 bits (`Glaze/Game/Quantum/At228`) has content at these counts.
* At `2⁹⁶` queries in `2⁶⁴` layers the terms come to `2^-29.2` beside a cross term (`ArgumentSizes`). At `2¹²⁴` queries in `2⁶⁴` layers they pass 1 (`EarlyVoid`). -/
noncomputable section
namespace Glaze.Game.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly Polynomial Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Plan)
open Finset hiding image
variable {Γ : Setting} {α : Type}

/-! ## The database and the private oracles -/
/-- Pool, party and a block below `2¹⁶`. -/
abbrev Short (Γ : Setting) := B32 × Party Γ.ρ × Fin (2 ^ 16)
/-- The points of leaves, leaves of attempts, nodes, blocks and nodes of a pool's tree. A leaf with no salt lies under a salt that has opened. -/
abbrev Cell (Γ : Setting) := (Short Γ × Fin 8192 × (Rows × (Fin 20 → Score)) × Option B24) ⊕ (Short Γ × Fin Γ.ρ.K × Opened × Option B24) ⊕
  (Seed × Seed) ⊕ (Short Γ × Seed × Game.Test) ⊕ (Dig × Dig)
instance : Fintype (Cell Γ) :=
  have : Finite (Short Γ × Fin 8192 × (Rows × (Fin 20 → Score)) × Option B24) := inferInstance
  have : Finite (Short Γ × Fin Γ.ρ.K × Opened × Option B24) := inferInstance
  have : Finite (Short Γ × Seed × Game.Test) := inferInstance
  .ofFinite _
/-- Some order on the cells. It reads no secret, and it decides only between cells with equal marks, where any computable order would serve. -/
instance : LinearOrder (Cell Γ) := .lift' (Fintype.equivFin _) (Equiv.injective _)
/-- What an extraction asks for: a digest under its name. -/
inductive Tag (Γ : Setting)
  | leaf (b : Short Γ) (p : Fin 8192) (d : Seed) | entries (b : Short Γ) (k : Fin Γ.ρ.K) (d : Seed) | node (d : Seed) | block (b : Short Γ) (d : Seed)
  | tree (d : Dig)
/-- Each cell holds 64 bytes, of which all oracles but that of a pool's tree give the first 48. -/
def mark : Cell Γ → Dig → Tag Γ
  | .inl x, y => .leaf x.1 x.2.1 (narrow y) | .inr (.inl x), y => .entries x.1 x.2.1 (narrow y) | .inr (.inr (.inl _)), y => .node (narrow y)
  | .inr (.inr (.inr (.inl x))), y => .block x.1 (narrow y) | .inr (.inr (.inr (.inr _))), y => .tree y
/-- The private oracles: challenges and points outside the cells, and the tries of honest work. -/
abbrev Apart (Γ : Setting) := Ora₃ Γ ⊕ Name Γ × ℕ
abbrev Apart.Ans : Apart Γ → Type := Two Ora₃.Ans fun _ => Fin 4096 × Finset (Fin 8192)
def Apart.law : (z : Apart Γ) → PMF (Apart.Ans z)
  | .inl z => z.law | .inr _ => given (Common.unif (Fin 4096 × Finset (Fin 8192))) fun x => #x.2 = 27
/-- Code over the database and the private oracles, a query of a cell, a call of a private oracle, and the name of a block below `2¹⁶`. -/
abbrev Deep (Γ : Setting) := Extract.Code (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ))
def stored (c : Cell Γ) : Deep Γ Dig := call (R := Call.Reply Dig Apart.Ans) (.hash c)
def apart (z : Apart Γ) : Deep Γ (Apart.Ans z) := call (R := Call.Reply Dig Apart.Ans) (.other z)
def short (b : Name Γ) : Option (Short Γ) := if h : b.2.2 < 2 ^ 16 then some (b.1, b.2.1, ⟨b.2.2, h⟩) else none

/-! ## The simulator of the argument -/
/-- What the simulator keeps: the opened leaves, the written nodes by their height, the start of each honest work, the honest pools, and the values that it read behind
each root. -/
structure Bench (Γ : Setting) where
  (leaf : Name Γ × Fin 8192 → Option (B24 × (Rows × (Fin 20 → Score)) × Seed) := fun _ => none)
  (entries : Name Γ × ℕ → Option (B24 × Opened × Seed) := fun _ => none) (path : ℕ → Dig × Dig → Option Dig := fun _ _ => none)
  (toil : Name Γ → Option (Start Γ × Quotients × Values × ℕ) := fun _ => none)
  (faked : B32 × Party Γ.ρ → Option Faked := fun _ => none) (found : Root Γ → Option (ℕ → Option Leaf) := fun _ => none)
/-- A salted leaf with the value `x`, where `o` is what has opened at its place. -/
def salted {X : Type} (o : Option (B24 × X × Seed)) (x : X) (salt : B24) (cell : Option B24 → Cell Γ) : Deep Γ Seed :=
  (o.filter (·.1 = salt)).elim (narrow <$> stored (cell (some salt))) fun y => if y.2.1 = x then pure y.2.2 else narrow <$> stored (cell none)
namespace Bench
variable (g : Bench Γ)
/-- **The answer to a call of an oracle of the argument.** -/
def read : (z : Ora₃ Γ) → Deep Γ z.Ans
  | .leaf b p x salt => (short b).elim (apart (.inl (.leaf b p x salt))) fun a => salted (g.leaf (b, p)) x salt fun s => .inl (a, p, x, s)
  | .entries b k x salt => if h : k < Γ.ρ.K then (short b).elim (apart (.inl (.entries b k x salt))) fun a =>
      salted (g.entries (b, k)) x salt fun s => .inr (.inl (a, ⟨k, h⟩, x, s)) else apart (.inl (.entries b k x salt))
  | .node l r => narrow <$> stored (.inr (.inr (.inl (l, r))))
  | .block b root t => (short b).elim (apart (.inl (.block b root t))) fun a => narrow <$> stored (.inr (.inr (.inr (.inl (a, root, t)))))
  | .tree l r => ((List.range 18).findSome? (g.path · (l, r))).elim (stored (.inr (.inr (.inr (.inr (l, r)))))) pure
  | .finish t q v n => ((g.toil t.1).filter fun w => (w.1, w.2.1, w.2.2.1) = (t, q, v) ∧ w.2.2.2 ≤ n ∧ n < w.2.2.2 + 2 ^ 20).elim
      (apart (.inl (.finish t q v n))) fun w => apart (.inr (t.1, n - w.2.2.2))
  | .degree b root => apart (.inl (.degree b root))
  | .mix t => apart (.inl (.mix t))
  | .points t q => apart (.inl (.points t q))
def reads (p : Code₃ Γ α) : Deep Γ α := p.via g.read
/-- Runs a program that reads and writes. A write opens a leaf. If `toils` holds, the first try of a work notes its start. -/
def pen (toils : Bool) (p : Pen Γ α) : Deep Γ (α × Bench Γ) := p.serve (fun
  | .inl (.finish t q v n), g => let g := if toils ∧ g.toil t.1 = none then { g with toil := update g.toil t.1 (some (t, q, v, n)) } else g
      (·, g) <$> g.read (.finish t q v n)
  | .inl z, g => (·, g) <$> g.read z
  | .inr ⟨.leaf b p x salt, d⟩, g => pure ((), { g with leaf := update g.leaf (b, p) (some (salt, x, d)) })
  | .inr ⟨.entries b k x salt, d⟩, g => pure ((), { g with entries := update g.entries (b, k) (some (salt, x, d)) })
  | .inr _, g => pure ((), g)) g
end Bench
/-- The tree of depth `d` over `x` with the given top. The nodes on the way to leaf `p` are drawn, and listed with height and children. -/
def plant : (d : ℕ) → (ℕ → Dig) → (p : ℕ) → (top : Dig) → Code₃ Γ (HashTree Dig × List (ℕ × (Dig × Dig) × Dig))
  | 0, x, _, _ => pure (.leaf (x 0), [])
  | d + 1, x, p, top => do
    let grow := HashTree.grow (fun l r => ora₃ (.tree l r)) d; let u ← sample (Common.unif Dig)
    let (l, r, w) ← if p < 2 ^ d then do let y ← plant d x p u; pure (y.1, ← grow fun i => x (2 ^ d + i), y.2)
      else do let y ← plant d (fun i => x (2 ^ d + i)) (p - 2 ^ d) u; pure (← grow x, y.1, y.2)
    pure (.fork top l r, (d + 1, (l.top, r.top), top) :: w)
/-- The nodes below `x` in a tree of depth `d`, where `kids` reads the children from a cell. -/
def unfold {δ : Type} (tag : δ → Tag Γ) (kids : Cell Γ → Option (δ × δ)) : ℕ → δ → Plan (Cell Γ) (Tag Γ) (ℕ → Option δ)
  | 0, x => pure fun _ => some x
  | d + 1, x => do
    let some y := (← call (R := fun _ => Option (Cell Γ)) (tag x)).bind kids | pure fun _ => none
    let l ← unfold tag kids d y.1; let r ← unfold tag kids d y.2
    pure fun p => if p < 2 ^ d then l p else r (p - 2 ^ d)
/-- The leaf at place `p` below the root of a pool. -/
def descend : ℕ → ℕ → Dig → Plan (Cell Γ) (Tag Γ) (Option Dig)
  | 0, _, x => pure (some x)
  | d + 1, p, x => do
    let some (.inr (.inr (.inr (.inr y)))) ← call (R := fun _ => Option (Cell Γ)) (Tag.tree x) | pure none
    if p < 2 ^ d then descend d p y.1 else descend d (p - 2 ^ d) y.2
/-- What stands behind a block: root and test with the values of its leaves, and the leaves of its attempts. -/
abbrev Behind (Γ : Setting) := Option ((Seed × Game.Test) × (Fin 8192 → Option (Rows × (Fin 20 → Score)))) × (Fin Γ.ρ.K → Option Opened)
/-- **The measurements for block `b`** below the root `r` of a pool of `B` blocks. -/
def measure (r : Root Γ) (B : ℕ) (b : Fin (2 ^ 16)) : Plan (Cell Γ) (Tag Γ) (Behind Γ) := do
  let a : Short Γ := (r.1, r.2.1, b); let ask (t : Tag Γ) := call (R := fun _ => Option (Cell Γ)) t
  let block ← (do
    let some d ← descend (depth Γ B) b r.2.2 | pure none
    let some (.inr (.inr (.inr (.inl y)))) ← ask (.block a (narrow d)) | pure none
    let ds ← unfold .node (fun | .inr (.inr (.inl z)) => some z | _ => none) 13 y.2.1
    let xs ← each 8192 fun p => (ds p).elim (pure none) fun d => (fun | some (.inl x) => some x.2.2.1 | _ => none) <$> ask (.leaf a p d)
    pure (some (y.2, xs)))
  let leaves ← each Γ.ρ.K fun k => do
    let some d ← descend (depth Γ B) (B + (b * Γ.ρ.K + k)) r.2.2 | pure none
    if d = widen (narrow d) then (fun | some (.inr (.inl x)) => some x.2.2.1 | _ => none) <$> ask (.entries a k (narrow d)) else pure none
  pure (block, leaves)
/-- The columns of a block, if 83 leaves or more pass the test and the rows there fit polynomials of degree 82. -/
def columns (t : Game.Test) (xs : Fin 8192 → Option (Rows × (Fin 20 → Score))) (γ : Fin 20 → Rows) : Option (Fin 224 → Fin 22 → Score) := do
  let passing (p) := (xs p).filter fun v => ∀ j, (poly (t j)).eval (pointAt p) = v.2 j + ∑ k, ∑ r, γ j k r * v.1 k r
  let R ← anyOf fun R : Fin 4 → Fin 22 → Score[X] => 83 ≤ #{p | passing p ≠ none} ∧ (∀ k r, (R k r).degree ≤ 82) ∧
    ∀ p, ∀ v ∈ passing p, ∀ k r, (R k r).eval (pointAt p) = v.1 k r
  pure fun g r => (R (Fin.ofNat _ (g / 56)) r).eval ((g.val % 56 + 1 : ℕ) : Score)
/-- **Extraction.** The values behind the root `r` of a pool of `B` blocks. -/
def pull (r : Root Γ) (B : ℕ) : Deep Γ (ℕ → Option Leaf) := do
  let x ← each B fun b => do
    let y ← (measure r B (.ofNat _ b)).code
    (·, y.2) <$> y.1.elim (pure none) fun z => columns z.1.2 z.2 <$> apart (.inl (.degree (r.1, r.2.1, b) z.1.1))
  pure fun n => if h : n / Γ.ρ.K < B ∧ n % Γ.ρ.K < Γ.ρ.K then do
    let col ← (x ⟨_, h.1⟩).1; let leaf ← (x ⟨_, h.1⟩).2 ⟨_, h.2⟩; pure (leafOf fun c => held col c + offset leaf 0 c) else none
namespace Bench
variable (g : Bench Γ) (C : Finset (Party Γ.ρ))
/-- Makes the trees of an honest pool below the given root, as `fakePool` does but for the written nodes. -/
def made (r : Root Γ) (B : ℕ) : Deep Γ (Bench Γ) := do
  let blocks ← each B fun b => do
    let x ← sample (Common.unif (Fin 8192 → Seed)); let t ← sample (Common.unif Game.Test); (x, ·) <$> g.reads (front (r.1, r.2.1, b) x fun _ => t)
  let leaves ← sample (Common.unif (Fin (B * Γ.ρ.K) → Seed))
  let (tree, w) ← g.reads (plant (depth Γ B) (poolLeaves B _ (fun b => (blocks b).2.digest) leaves) B r.2.2)
  pure { g with
    path := w.foldl (fun T x => update T x.1 (update (T x.1) x.2.1 (some x.2.2))) g.path
    faked := update g.faked (r.1, r.2.1) (some ⟨B, fun b => if h : b < B then some (blocks ⟨b, h⟩) else none,
      fun n => if h : n < B * Γ.ρ.K then leaves ⟨n, h⟩ else 0, tree⟩) }
/-- The values behind a cheater's root are read once. Nothing is read behind a root at an honest place. -/
def look (r : Root Γ) (B : ℕ) : Deep Γ ((ℕ → Option Leaf) × Bench Γ) := (g.found r).elim
  ((fun e => (e, { g with found := update g.found r (some e) })) <$> if r.2.1 ∈ C then pull r B else pure fun _ => none) fun e => pure (e, g)
def opening (id : B32) (i : Party Γ.ρ) (s : Shown) : Deep Γ (Option Opening × Bench Γ) :=
  (g.faked (id, i)).elim (pure (none, g)) fun m => g.pen true (m.prove id i s)
end Bench

/-! ## Lemma P -/
/-- The board beside the simulator, as `boarding`. -/
def benching (C : Finset (Party Γ.ρ)) (n : Noted Γ) : (x : Use Γ) → Bench Γ × Ideal Γ → Deep Γ (x.Ans × Bench Γ × Ideal Γ) :=
  let board (c) (x : Ask₂ Γ) (z : Ideal Γ) : Deep Γ (x.Ans × Ideal Γ) := sample (ideal₂ (· ∈ C) c x z)
  fun
  | .commit id i B e, (g, z) => do
    let (root, z) ← board (some i) (.commit id fun m => if m < B * Γ.ρ.K then some (e m) else none) z
    pure (root, ← g.made (id, i, root) B, z)
  | .accept r B, (g, z) => do let (e, g) ← g.look C r B; pure ((), g, (← board none (.bind r e) z).2)
  | .prove id i s r, (g, z) => do
    let (ok, z) ← board (some i) (.prove (id, i, (g.faked (id, i)).elim 0 (·.tree.top)) s r) z
    let (o, g) ← if ok then g.opening id i s.shown else pure (none, g)
    pure (o, g, z)
  | .verify r s o, (g, z) => do
    if ← g.reads (o.check r ((n.size r.1).getD 0) s.shown) then
      let (_, z) ← board none (.prove r s (radiusFor ((g.found r).getD fun _ => none) s)) z
      (fun y => (y.1, g, y.2)) <$> board none (.verify r s) z
    else pure (false, g, z)
/-- A world for the environment: it answers oracle calls by `Bench.read` and uses by `run`, and `last` reads the result. -/
def world₄ {σ β : Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) (run : Noted Γ → (x : Use Γ) → Bench Γ × σ → Deep Γ (x.Ans × Bench Γ × σ)) (s : σ)
    (last : Prop → Bench Γ × σ → β) : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) β :=
  ⟨_, ({}, {}, s), serving C cap (fun z s => (·, s) <$> s.1.read z) run, fun a s => pure (last a s.2)⟩
section Terms
variable (q d h m cap : ℕ)
/-- Classical reads of digests, on answers in the support, and of each challenge, extractions, and the share of values by which an entry can change a tree. -/
def digestReads : ℕ := argumentCalls h m cap
def challengeReads : ℕ := h + 2 ^ 14 * m
def extractions : ℕ := 2 ^ 28 * m
def shifting : ℝ := (5 * (q + digestReads h m cap) + 2 * extractions m + 4) / 2 ^ 384
/-- The price of one challenge with the error `ε`, with that of a tree that changes. -/
def roundLoss (ε : ℝ) : ℝ := (√2 * (Real.pi * √(d * q * ε) + 6 * (q + digestReads h m cap) * √(shifting q h m cap)) +
  √(5 * challengeReads h m * ε)) ^ 2
/-- The two terms in root form: salts, written nodes, honest work and extraction, and then the four challenges with equal or early labels. A use writes nodes at up to 17
heights and draws up to 18 labels, and the start of an honest work has more than `2⁶⁰⁰⁰` values. The errors are those of the degree test, the combinations, the points and
the positions with the work, in this order. -/
def proofRoot : ℝ := let s : ℝ := q + digestReads h m cap
  2 * √(d * q / 2 ^ 192) + 17 * √(s * m / 2 ^ 384) + √((q + challengeReads h m) * m / 2 ^ 6000) + 8 * s * √(extractions m / 2 ^ 384)
def proofPlain : ℝ := let s : ℝ := q + digestReads h m cap
  digestReads h m cap / 2 ^ 192 + 17 * (s * m / 2 ^ 384) + (q + challengeReads h m) * m / 2 ^ 6000 + roundLoss q d h m cap (2⁻¹ ^ 206) +
    roundLoss q d h m cap (2⁻¹ ^ 219) + roundLoss q d h m cap (2⁻¹ ^ 217) + roundLoss q d h m cap (2⁻¹ ^ 198) + (18 * m) ^ 2 / 2 ^ 512
end Terms
/-- An environment with registers, which calls the oracles of the argument in superposition. -/
abbrev User (Γ : Setting) := Attacker Unit (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop
/-- **Lemma P against quantum calls.** The environment has `q` slots in `d` layers, `h` classical calls and `m` uses. -/
def LemmaP : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (cap q d h m : ℕ) (𝒟 : User Γ), Γ.ρ ∈ rows → 𝒟.Caps Sum.isLeft 1 q d h →
  Law.Calls (!·.isLeft) (𝒟.tree ()).skel m →
  Near ((Env.random Ora₃.law).Pr (Prod.fst <$> (𝒟.shadow ()).serve (serving C cap (fun z s => (·, s) <$> ora₃ z) arguing) ({}, fun _ => none)))
    ((Env.random Apart.law).Pr (Extract.simulated mark ((world₄ C cap (benching C) {} fun a _ => a).player 𝒟 ()) 𝒟.start))
    (proofRoot q d h m cap) (proofPlain q d h m cap)

/-! ## The reduction to the board -/
section Reduction
variable {Z : Type} (V : Z → Type)
/-- The calls below: the game over the board, the adversary's own oracles, and the private oracles of the simulator. -/
abbrev Under₂ : Move (scheme₂ Γ) ⊕ Z ⊕ Apart Γ → Type := Two Move.Reply (Two V Apart.Ans)
abbrev OnBench (Γ : Setting) := Extract.Code (Cell Γ) (Tag Γ) Dig (Under₂ (Γ := Γ) V)
variable {V}
/-- Code of the simulator, and code over the board, as code of the reduction. -/
def bench (p : Deep Γ α) : OnBench V Γ α := p.via fun
  | .hash c => call (R := Call.Reply Dig (Under₂ V)) (.hash c) | .extract t => call (R := Call.Reply Dig (Under₂ V)) (.extract t)
  | .other z => call (R := Call.Reply Dig (Under₂ V)) (.other (.inr (.inr z)))
def boarded (p : OnBoard Γ α) : OnBench V Γ α := p.via fun x => call (R := Call.Reply Dig (Under₂ V)) (.other (.inl x))
variable (C : Finset (Party Γ.ρ))
/-- As `Game.before` and `Game.after`, with the simulator of this file. The two tests of size hold in each run of the game. -/
def ahead (i : Party Γ.ρ) (s : State₂ Γ) (os : Party Γ.ρ → Option Opening) (g : Bench Γ) : In₂ Γ → OnBench V Γ (In₂ Γ × Bench Γ)
  | .pool2 id lines => (.pool2 id lines, ·) <$> (s.2 id).elim (pure g) fun p => if p.step = 1 ∧ lines i = p.own ∧ p.size < 2 ^ 16 then
      (List.finRange Γ.ρ.N).foldlM (fun g l => if l ∈ p.set then do
        let (e, g) ← bench (g.look C (id, l, (lines l).1) (p.size / Γ.ρ.K))
        let _ ← boarded (move₂ (.ideal none (.bind (id, l, (lines l).1) e))); pure g
      else pure g) g
    else pure g
  | .answer id b replies => (fun r => (.answer id b r, g)) <$> (List.finRange Γ.ρ.N).foldlM (fun replies' l => do
      let some (ℓ, o) := (do pure (← if l ∈ (← s.2 id).set.erase i then received i s id b replies l else none, ← os l))
        | pure (update replies' l none)
      let some (p, c) ← boarded (claimOf s id b l ℓ) | pure (update replies' l none)
      let r := (id, l, (p.lines l).1)
      if ← bench (g.reads (o.check r (p.size / Γ.ρ.K) c.shown)) then
        let _ ← boarded (move₂ (.ideal none (.prove r c (radiusFor ((g.found r).getD fun _ => none) c)))); pure replies'
      else pure (update replies' l none)) replies
  | x => pure (x, g)
/-- After the reply to a step: the trees of a new pool, or the opening of a proof. -/
def behind (i : Party Γ.ρ) (s : State₂ Γ) (g : Bench Γ) : In₂ Γ → Said₂ Γ → OnBench V Γ (Option Opening × Bench Γ)
  | .pool1 id _ B, .line own => (none, ·) <$> if B * Γ.ρ.K < 2 ^ 16 then bench (g.made (id, i, own.1) B) else pure g
  | .prove id b _ _, .proved _ ℓ => do (← boarded (claimOf s id b i ℓ)).elim (pure (none, g)) fun c => bench (g.opening id i c.2.shown)
  | _, _ => pure (none, g)
/-- How the reduction answers the moves of the adversary, as `extractor` does, and passes the calls of its own oracles on. -/
def measurer (Qa Qs Qr : ℕ) (k : Public) : (x : Move (scheme₃ Γ) ⊕ Z) → Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Bench Γ →
    OnBench V Γ (Two Move.Reply V x × Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Bench Γ)
  | .inr z, g => (·, g) <$> call (R := Call.Reply Dig (Under₂ V)) (.other (.inr (.inl z)))
  | .inl (.oracle (.inl x)), g => (·, g) <$> boarded (move₂ (.oracle (.inl x)))
  | .inl (.oracle (.inr (.inl z))), g => (·, g) <$> boarded (move₂ (.oracle (.inr z)))
  | .inl (.oracle (.inr (.inr z))), g => (·, g) <$> bench (g.2.2.read z)
  | .inl (.corrupt _), g => pure (none, g)
  | .inl (.ideal c x), g => (·, g) <$> boarded (move₂ (.ideal c x.1))
  | .inl (.step i run (.inl t)), (w, st, g) => do
    let some y ← boarded (move₂ (.step i run (.inl t))) | pure (none, w, st, g)
    let s := st i; let l ← boarded ((control k i run (.inl t) s.1.2.1).via (echo s.2 y.1))
    pure (some ((y.1, none), y.2), w, update st i ((s.1.1, l.2, s.1.2.2), s.2), g)
  | .inl (.step i run (.inr (x, os))), (w, st, g) => if i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows w i run (.inr x) then do
      let s := st i
      let (x, g) ← ahead C i s os g (if Empty₃ (Γ := Γ) (.inr (x, os)) then .pool1 0 ∅ 0 else x)
      let y := (← boarded (move₂ (.step i run (.inr x)))).elim (.inner .refused) (·.1)
      let l ← boarded (x.inner.elim (pure s.1.2.1) fun x => (·.2) <$> (control k i run (.inr x) s.1.2.1).via (echo s.2 y))
      let s : State₂ Γ := ((s.1.1, l, s.1.2.2), ← boarded (follow k s.2 x y))
      let (o, g) ← behind i s g x y
      pure (some ((y, o), []), w.add (.step i run (.inr x) y []), update st i s, g)
    else pure (none, w, st, g)
/-- An adversary of a scheme with registers and with oracles `Z` of its own, and the adversary that the game sees. -/
abbrev Quantal {O : Type} {RO : O → Type} (S : Scheme (types Γ) O RO) (V : Z → Type) :=
  Attacker ((types Γ).Pub × (Party Γ.ρ → Option S.State)) (Move S ⊕ Z) (Two Move.Reply V) (Forgery (types Γ))
def Quantal.plays {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (𝒜 : Quantal S V) (ν : (z : Z) → PMF (V z)) : Adversary S (Forgery (types Γ)) :=
  fun x => aside ν (𝒜.shadow x)
/-- `q` slots with one call each in `d` layers, `h` classical calls of oracles, and `M` other moves on each branch. -/
def Quantal.Counts {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (𝒜 : Quantal S V) (q d h M : ℕ) : Prop :=
  let o := Sum.elim Move.isOracle fun _ : Z => true
  𝒜.Caps o 1 q d h ∧ ∀ x, Law.Calls (!o ·) (𝒜.tree x).skel M
/-- The adversary with the reduction, which queries and measures the database. -/
abbrev probing (Qa Qs Qr : ℕ) (𝒜 : Quantal (scheme₃ Γ) V) (x : (types Γ).Pub × (Party Γ.ρ → Option (scheme₂ Γ).State)) :=
  (𝒜.tree (x.1, fun i => (x.2 i).map (·, 0, fun _ => none))).serve (measurer C Qa Qs Qr x.1.1) (fun a _ => pure a)
    (⟨x.1, []⟩, fun _ => ((x.1.1, {}, { key := ⟨0, 0⟩, pair := 0 }), fun _ => none), {})
/-- **The adversary of the game over the board**: the adversary, the reduction and the database. -/
def measuring (Qa Qs Qr : ℕ) (𝒜 : Quantal (scheme₃ Γ) V) : Quantal (scheme₂ Γ) (Two V (Apart.Ans (Γ := Γ))) :=
  ⟨Extract.regs 𝒜.S (Cell Γ) Dig, Extract.empty 𝒜.start, fun x => Extract.compress mark (probing C Qa Qs Qr 𝒜 x) ∅⟩
/-- The laws of two families of oracles. -/
def both {Z' : Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (z : Z ⊕ Z') → PMF (Two V V' z)
  | .inl z => ν z | .inr z => ν' z
end Reduction
/-- **The argument realizes the board.** The fields `q` and `qM` of the numbers are not read. A step uses the argument at most 32 times, and
the reduction makes at most `2²¹` classical calls in it, nearly all for the tries of honest work. -/
def Argues : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] ν
  (𝒜 : Quantal (scheme₃ Γ) V) (q d h M : ℕ), Γ.ρ ∈ rows → Γ.R.Tame → 𝒜.Counts q d h M →
  let ℬ := measuring C n.Qa n.Qs Qr 𝒜; let m := 2 ^ 5 * M; let cap := Γ.ρ.N * n.Qa
  Near (advantage₃ C n Qr (𝒜.plays ν)) (advantage₂ C n Qr (ℬ.plays (both ν Apart.law))) (proofRoot q d h m cap) (proofPlain q d h m cap) ∧
    ℬ.Counts q d (h + 2 ^ 21 * M) m
/-- **The measurements of the reduction.** On each branch it measures the database at most as often as the terms of `Argues` allow. -/
def Measures : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (Z : Type) (V : Z → Type) (𝒜 : Quantal (scheme₃ Γ) V) (q d h M : ℕ),
  Γ.ρ ∈ rows → 𝒜.Counts q d h M → ∀ x, (probing C Qa Qs Qr 𝒜 x).Caps (· matches .extract _)
    (Extract.Slot (Sum.elim Move.isOracle fun _ => true) 1) q d (extractions (2 ^ 5 * M))
/-- **The terms in numbers** for `2⁹⁶` queries in `2⁶⁴` layers, `2¹⁰¹` classical calls, `2⁸⁵` uses and `2⁸⁵` committed attempts. Salts lead. The last figure is the bound
when the chance beside the board is zero. Otherwise the bound adds that chance and a cross term, twice the root term times the root of the chance, near `2⁻¹⁴ √advantage₂`. -/
def ArgumentSizes : Prop := ∀ q ≤ 2 ^ 96, ∀ d ≤ 2 ^ 64, ∀ h ≤ 2 ^ 101, ∀ m ≤ 2 ^ 85, ∀ cap ≤ 2 ^ 85,
  let x := proofRoot q d h m cap; let e := proofPlain q d h m cap
  x ^ 2 ≤ 1 / 2 ^ (29.9 : ℝ) ∧ e ≤ 1 / 2 ^ 33 ∧ (√e + x) ^ 2 ≤ 1 / 2 ^ (29.2 : ℝ)
/-- **Where the bound is void.** The term for salts passes 1 from `d q = 2¹⁹⁰`. At each depth, and for classical calls alone too, the four terms for digests pass 1
from `2¹²⁵` calls, and one of them does from `2¹²⁶`. -/
def Void : Prop := ∀ q d h m cap : ℕ, (2 ^ 190 ≤ d * q → 1 ≤ proofRoot q d h m cap) ∧ (2 ^ 125 ≤ q + h → 1 ≤ proofPlain q d h m cap) ∧
  (2 ^ 126 ≤ q + h → 1 ≤ roundLoss q d h m cap 0)

end Glaze.Game.Quantum
