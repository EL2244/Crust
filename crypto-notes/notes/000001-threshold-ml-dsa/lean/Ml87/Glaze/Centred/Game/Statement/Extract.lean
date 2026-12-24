import Ml87.Glaze.Centred.Game.Statement.Argument
import Ml87.Glaze.Centred.Game.Statement.Realize
import Common.Hops.Game
-- A copy of `Glaze.Centred.Game.Statement.Extract` at the constants of ML-DSA-87.
/-! # Glaze with its pool and its argument: the board is realized

The parties run the steps of `Statement/Pool` and answer each call of the board by the argument (`argue`). A reply to Prove carries an
opening, and Answer takes the openings of the other members.

* `LemmaP` is lemma P of the proof as one game. An environment uses the argument (`arguing`), or the board beside a simulator (`boarding`).
  The simulator reads the values behind a root from the table of its oracle when a party accepts the root. It makes honest roots, leaves and
  proofs from the statement alone, and writes the oracle only at leaves that open and at the top of a pool's tree.
* `extracting` turns an adversary of the whole protocol into one of Glaze over the board, and runs it once (`Argues`).
* `Whole` joins the three layers. `Statement/Complete` says that honest openings check.

A root that the network puts at the place of an honest party gets no soundness: an honest opening can be hung under it, and the board
takes all statements there. `Realizes` pays for a pool that becomes ready on such a list. In the protocol a statement also holds the
content, which hashes the toss seed and so each root, and `LemmaP` does not use this.

What stays ideal in the whole protocol: the coins (the engine's functionality, so the terms of the engine in the theorem of proofs/glaze.md are in
no bound here), the dealer, the uniform matrix, typed random oracles with classical calls, exact private draws with no seeds, whole steps,
and the figures of `Setting.Fits`. The time of the reductions is not counted: a simulated proof does the work of an honest one, and an
extraction interpolates 88 rows for each block. An honest run of the whole protocol is no claim of this file. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Polynomial Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

/-! ## The simulator of the argument -/
abbrev Table₃ (Γ : Setting) := (z : Ora₃ Γ) → Option z.Ans
/-- A program that reads the oracles of the argument and may write them. -/
abbrev Pen (Γ : Setting) := Prog (Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) (Two Ora₃.Ans fun _ => Unit)
def reading {α : Type} (p : Code₃ Γ α) : Pen Γ α := p.via fun z => call (R := Two Ora₃.Ans fun _ => Unit) (.inl z)
def writing (z : Ora₃ Γ) (v : z.Ans) : Pen Γ Unit := call (R := Two Ora₃.Ans fun _ => Unit) (.inr ⟨z, v⟩)
/-- Runs such a program on a table. A point with no value gets a fresh one. -/
def Pen.on {Q α : Type} {R : Q → Type} (p : Pen Γ α) (T : Table₃ Γ) : Prog Q R (α × Table₃ Γ) := p.serve (fun
  | .inl z, T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)
  | .inr z, T => pure ((), update T z.1 (some z.2))) T
/-- Some value with the property, if there is one. In each use in this file the values are read off the table, or found by interpolation or a short search. -/
def anyOf {α : Type} (P : α → Prop) : Option α := if h : ∃ a, P a then some h.choose else none
/-- The leaf at place `p` below `x`, by the children that `pre` gives. -/
def HashTree.walk {δ : Type} (pre : δ → Option (δ × δ)) : ℕ → ℕ → δ → Option δ
  | 0, _, x => some x
  | d + 1, p, x => do let y ← pre x; if p < 2 ^ d then walk pre d p y.1 else walk pre d (p - 2 ^ d) y.2
namespace Table₃
variable (T : Table₃ Γ)
/-- The leaf at place `p` of the tree of a pool. -/
def poolLeaf (root : Dig) (B : Shape) (p : ℕ) : Option Dig := HashTree.walk (fun x => anyOf fun y => T (.tree y.1 y.2) = some x) (depth B) p root
/-- Root and test behind the digest of block `b`. -/
def behind (r : Root Γ) (B : Shape) (b : ℕ) : Option (Seed × Test) := do
  let d ← T.poolLeaf r.2.2 B b; anyOf fun y => T (.block (r.1, r.2.1, b) y.1 y.2) = some (narrow d)
/-- The values of the rows at position `p` of a block, if its leaf has a preimage on which the test holds. -/
def passing (b : Name Γ) (y : Seed × Test) (γ : Fin 20 → Rows) (p : Fin 8192) : Option Rows := do
  let x ← HashTree.walk (fun x => anyOf fun z => T (.node z.1 z.2) = some x) 13 p y.1
  let v ← anyOf fun v : (Rows × (Fin 20 → Score)) × B24 => T (.leaf b p v.1 v.2) = some x
  if ∀ j, (poly (y.2 j)).eval (pointAt p) = v.1.2 j + ∑ k, ∑ r, γ j k r * v.1.1 k r then some v.1.1 else none
/-- The columns of a block, if 83 positions or more pass and the rows there fit polynomials of degree 82. -/
def columns (b : Name Γ) (y : Seed × Test) (γ : Fin 20 → Rows) : Option (Fin 224 → Fin 22 → Score) := do
  let R ← anyOf fun R : Fin 4 → Fin 22 → Score[X] => 83 ≤ #{p | T.passing b y γ p ≠ none} ∧ (∀ k r, (R k r).degree ≤ 82) ∧
    ∀ p, ∀ v ∈ T.passing b y γ p, ∀ k r, (R k r).eval (pointAt p) = v k r
  pure fun g r => (R (Fin.ofNat _ (g / 56)) r).eval ((g.val % 56 + 1 : ℕ) : Score)
/-- **Extraction.** The values behind the root `r` of a pool of the shape `B`. It reads the challenge of each degree test. -/
def extract (r : Root Γ) (B : Shape) : Code₃ Γ (ℕ → Option Leaf) := do
  let cols ← each B.blocks fun b => (T.behind r B b).elim (pure none) fun y =>
    T.columns (r.1, r.2.1, b) y <$> ora₃ (.degree (r.1, r.2.1, b) y.1)
  pure fun n => do
    let col ← if h : n / B.K < B.blocks then cols ⟨_, h⟩ else none
    let d ← T.poolLeaf r.2.2 B (B.blocks + n)
    let x ← anyOf fun x : Opened × B24 => (T (.entries (r.1, r.2.1, n / B.K) (n % B.K) x.1 x.2)).map widen = some d
    pure (leafOf fun c => held col c + offset x.1 0 c)
end Table₃
/-- What the simulator keeps of an honest pool: uniform digests in place of all salted leaves, and the trees over them. -/
structure Faked where (B : Shape) (block : ℕ → Option ((Fin 8192 → Seed) × Front)) (leaf : ℕ → Seed) (tree : HashTree Dig)
/-- Makes the trees of an honest pool below the given root. -/
def fakePool (r : Root Γ) (B : Shape) : Pen Γ Faked := do
  let blocks ← each B.blocks fun b => do
    let x ← sample (Common.unif (Fin 8192 → Seed)); let t ← sample (Common.unif Test)
    (x, ·) <$> reading (front (r.1, r.2.1, b) x fun _ => t)
  let leaves ← sample (Common.unif (Fin B.size → Seed))
  let all := poolLeaves B.blocks _ (fun b => (blocks b).2.digest) leaves; let d := depth B - 1
  let grow (x) := reading (HashTree.grow (fun l r => ora₃ (.tree l r)) d x)
  let left ← grow all; let right ← grow fun p => all (2 ^ d + p)
  writing (.tree left.top right.top) r.2.2
  pure ⟨B, fun b => if h : b < B.blocks then some (blocks ⟨b, h⟩) else none, fun n => if h : n < B.size then leaves ⟨n, h⟩ else 0,
    .fork r.2.2 left right⟩
/-- **Simulation.** An opening with a proof of `s`, from the statement alone. -/
def Faked.prove (m : Faked) (id : B32) (i : Party Γ.ρ) (s : Shown) : Pen Γ (Option Opening) :=
  let b : Name Γ := (id, i, s.1 / m.B.K)
  (m.block b.2.2).elim (pure none) fun (leaves, f) => do
    let (x, salt) ← sample (Common.unif (Opened × B24)); writing (.entries b (s.1 % m.B.K) x salt) (m.leaf s.1)
    let later ← sample (Common.unif Later); let t : Start Γ := (b, s, f.digest, x, f.tree.top, f.test, later)
    let γ ← reading (ora₃ (.mix t)); let q ← sample (Common.unif Quotients); let e ← reading (ora₃ (.points t q))
    -- `Solved` in `Statement/Complete` gives the program for this draw.
    let v : Values := (← sample (given (Common.unif _) (Identities t γ q e)), ← sample (Common.unif _))
    let (nonce, places) ← reading (work t q v (2 ^ 20) (← sample (Common.unif (Fin (2 ^ 63)))))
    let γ' ← reading (ora₃ (.degree b f.tree.top))
    let shown ← each 8192 fun p => if p ∈ places then do
        let (top, salt) ← sample (Common.unif ((Fin 4 → Fin 16 → Score) × B24))
        writing (.leaf b p (leafValues γ' f.test e v p top) salt) (leaves p); pure (some (top, salt, f.tree.path 13 p))
      else pure none
    pure (some ⟨x, salt, m.tree.path (depth m.B) (m.B.blocks + s.1), widen f.digest, m.tree.path (depth m.B) b.2.2,
      f.tree.top, f.test, later, q, v, nonce, shown⟩)
/-- A radius at which the extracted values meet the relation. It lies among 6,561 values. -/
def radiusFor (e : ℕ → Option Leaf) (s : FullClaim Γ) : ℤ := (anyOf fun r => ∃ x ∈ e s.n, x.Proves s r).getD 0

/-! ## Lemma P as a game -/
/-- How honest parties use the argument. -/
inductive Use (Γ : Setting)
  | commit (id : B32) (i : Party Γ.ρ) (B : Shape) (e : ℕ → Leaf) | accept (r : Root Γ) (B : Shape)
  | prove (id : B32) (i : Party Γ.ρ) (s : FullClaim Γ) (radius : ℤ) | verify (r : Root Γ) (s : FullClaim Γ) (o : Opening)
abbrev Use.Ans : Use Γ → Type | commit .. => Dig | accept .. => Unit | prove .. => Option Opening | verify .. => Bool
def Use.refuse : (x : Use Γ) → x.Ans | commit .. => 0 | accept .. => () | prove .. => none | verify .. => false
/-- What both worlds note: the size of each pool, the attempts committed so far, who committed, the accepted roots and the proved blocks. -/
structure Noted (Γ : Setting) where
  (size : B32 → Option Shape := fun _ => none) (count : ℕ := 0) (committed : Set (B32 × Party Γ.ρ) := ∅) (accepted : Set (Root Γ) := ∅)
  (proved : Set (Name Γ) := ∅)
/-- The rules of use, where `C` holds the corrupt parties. An honest party commits once in a pool, to one `κ`, within `cap` attempts in all. A pool has one
size, under `2¹⁶` attempts in blocks of five or more, and an honest party commits to one block or more. A block is proved once. A root is
accepted before it is used. The rounded matrix of a statement is tame, and an honest challenge has coefficients in `{-1, 0, 1}`. -/
def Noted.Allows (z : Noted Γ) (C : Finset (Party Γ.ρ)) (cap : ℕ) : Use Γ → Prop
  | .commit id i B e => i ∉ C ∧ (id, i) ∉ z.committed ∧ 0 < B.blocks ∧ 5 ≤ B.K ∧ B.size < 2 ^ 16 ∧ z.count + B.size ≤ cap ∧ (∀ B' ∈ z.size id, B' = B) ∧
      ∀ n < B.size, (e n).1.κ = (e 0).1.κ
  | .accept r B => 5 ≤ B.K ∧ B.size < 2 ^ 16 ∧ ∀ B' ∈ z.size r.1, B' = B
  | .prove id i s _ => (id, i) ∈ z.committed ∧ (id, i, s.n / ((z.size id).getD 0).K) ∉ z.proved ∧ Tame s.w.rounded ∧ ∀ k, |s.c k| ≤ 1
  | .verify r s _ => r ∈ z.accepted ∧ Tame s.w.rounded
def Noted.after (z : Noted Γ) : Use Γ → Noted Γ
  | .commit id i B _ => { z with size := update z.size id (some B), count := z.count + B.size, committed := insert (id, i) z.committed }
  | .accept r B => { z with size := update z.size r.1 (some B), accepted := insert r z.accepted }
  | .prove id i s _ => { z with proved := insert (id, i, s.n / ((z.size id).getD 0).K) z.proved }
  | .verify .. => z
abbrev Uses (Γ : Setting) : Ora₃ Γ ⊕ Use Γ → Type := Two Ora₃.Ans Use.Ans
/-- Answers oracle calls by `read`, and each allowed use by `run`. -/
def serving {σ Q : Type} {R : Q → Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) (read : (z : Ora₃ Γ) → σ → Prog Q R (z.Ans × σ))
    (run : Noted Γ → (x : Use Γ) → σ → Prog Q R (x.Ans × σ)) : (x : Ora₃ Γ ⊕ Use Γ) → Noted Γ × σ → Prog Q R (Uses Γ x × Noted Γ × σ)
  | .inl z, s => (fun r => (r.1, s.1, r.2)) <$> read z s.2
  | .inr x, s => if s.1.Allows C cap x then (fun r => (r.1, s.1.after x, r.2)) <$> run s.1 x s.2 else pure (x.refuse, s)
/-- The argument. -/
def arguing (n : Noted Γ) : (x : Use Γ) → (B32 × Party Γ.ρ → Option Made) → Code₃ Γ (x.Ans × (B32 × Party Γ.ρ → Option Made))
  | .commit id i B e, s => (fun m => (m.tree.top, update s (id, i) (some m))) <$> commitPool id i B e
  | .accept .., s => pure ((), s)
  | .prove id i c r, s => (·, s) <$> (s (id, i)).elim (pure none) fun m => m.prove id i c r
  | .verify r c o, s => (fun ok => (decide ok, s)) <$> o.check r ((n.size r.1).getD 0) c.shown
/-- The state of the simulator: the table, the honest pools, and the values that it read behind each root. -/
structure Desk (Γ : Setting) where
  (table : Table₃ Γ := fun _ => none) (faked : B32 × Party Γ.ρ → Option Faked := fun _ => none)
  (found : Root Γ → Option (ℕ → Option Leaf) := fun _ => none)
namespace Desk
variable {Q α : Type} {R : Q → Type} (g : Desk Γ)
def pen (p : Pen Γ α) : Prog Q R (α × Desk Γ) := (fun r => (r.1, { g with table := r.2 })) <$> p.on g.table
def made (r : Root Γ) (B : Shape) : Prog Q R (Desk Γ) :=
  (fun x => { x.2 with faked := update g.faked (r.1, r.2.1) (some x.1) }) <$> g.pen (fakePool r B)
/-- The values behind a root are read once. -/
def look (r : Root Γ) (B : Shape) : Prog Q R ((ℕ → Option Leaf) × Desk Γ) := (g.found r).elim
  ((fun x => (x.1, { x.2 with found := update g.found r (some x.1) })) <$> g.pen (reading (g.table.extract r B))) fun e => pure (e, g)
def opening (id : B32) (i : Party Γ.ρ) (s : Shown) : Prog Q R (Option Opening × Desk Γ) :=
  (g.faked (id, i)).elim (pure (none, g)) fun m => g.pen (m.prove id i s)
end Desk
/-- The board beside the simulator. A proof is accepted if it checks and the board holds its statement. Under a foreign root at an
honest place the board takes each statement. -/
def boarding (C : Finset (Party Γ.ρ)) (n : Noted Γ) : (x : Use Γ) → Desk Γ × Ideal Γ → Closed (x.Ans × Desk Γ × Ideal Γ) :=
  let board (c) (x : Ask₂ Γ) (z : Ideal Γ) : Closed (x.Ans × Ideal Γ) := sample (ideal₂ (· ∈ C) c x z)
  fun
  | .commit id i B e, (g, z) => do
    let (root, z) ← board (some i) (.commit id fun m => if m < B.size then some (e m) else none) z
    pure (root, ← g.made (id, i, root) B, z)
  | .accept r B, (g, z) => do let (e, g) ← g.look r B; pure ((), g, (← board none (.bind r e) z).2)
  | .prove id i s r, (g, z) => do
    let (ok, z) ← board (some i) (.prove (id, i, (g.faked (id, i)).elim 0 (·.tree.top)) s r) z
    let (o, g) ← if ok then g.opening id i s.shown else pure (none, g)
    pure (o, g, z)
  | .verify r s o, (g, z) => do
    let (ok, g) ← g.pen (reading (o.check r ((n.size r.1).getD 0) s.shown))
    if ok then
      let (_, z) ← board none (.prove r s (radiusFor ((g.found r).getD fun _ => none) s)) z
      (fun y => (y.1, g, y.2)) <$> board none (.verify r s) z
    else pure (false, g, z)
/-- `ε_P` for `Q` calls of the oracles of the argument. -/
def argumentLoss (Q : ℕ) : ℝ := Q / 2 ^ (191.9 : ℝ) + 2 * Q ^ 2 / 2 ^ 384
/-- The calls that count, for `q` calls of the adversary, `m` uses and `cap` committed attempts. A block takes 16,385 calls and holds five
attempts or more. The tries of the honest work do not count, nor do
the reads of degree tests at extraction, which follow calls of `block` that are in the table. -/
def argumentCalls (q m cap : ℕ) : ℕ := q + 2 ^ 9 * m + 2 ^ 13 * cap
/-- **Lemma P.** Each event is at most `ε_P` more likely beside the argument than beside the board with the simulator. -/
def LemmaP : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (cap q m : ℕ) (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop), Γ.ρ ∈ rows → Γ.Δ.OnRows →
  Law.Calls Sum.isLeft D q → Law.Calls Sum.isRight D m →
  (Env.random Ora₃.law).Pr (Prod.fst <$> D.serve (serving C cap (fun z s => (·, s) <$> ora₃ z) arguing) ({}, fun _ => none)) ≤
    (Env.random (R := Nothing) fun e => e.elim).Pr (Prod.fst <$> D.serve
      (serving C cap (fun z s => (fun r => (r.1, r.2, s.2)) <$> s.1.pen (reading (ora₃ z))) (boarding C)) ({}, {}, {})) +
    argumentLoss (argumentCalls q m cap)

/-! ## The whole protocol -/
abbrev Typed₃ (Γ : Setting) : (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ → Type := Two (Typed Γ) Ora₃.Ans
abbrev world₃ (Γ : Setting) : World :=
  .romWith (V := Typed₃ Γ) fun | .inl (.inl z) => z.law | .inl (.inr z) => z.law | .inr z => z.law
abbrev Hashes₃ (Γ : Setting) : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ → Type := Two (fun _ => Out) (Typed₃ Γ)
/-- The calls of the coins. -/
abbrev Ask₃ (Γ : Setting) := {x : Ask₂ Γ // x matches .make .. | .take ..}
abbrev Calls₃ (Γ : Setting) := Prog ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ask₃ Γ) (Two (Hashes₃ Γ) fun x => x.1.Ans)
def proving {α : Type} (p : Code₃ Γ α) : Calls₃ Γ α := p.via fun z => call (R := Two (Hashes₃ Γ) fun x : Ask₃ Γ => x.1.Ans) (.inl (.inr (.inr z)))
/-- What a party keeps for the argument: the size of each pool and what it committed. -/
abbrev Kept := (B32 → Shape) × (B32 → Option Made)
/-- How party `i` answers the calls of a step over the board. `os` holds the openings that came, and the state the opening that it sends. -/
def argue (i : Party Γ.ρ) (os : Party Γ.ρ → Option Opening) : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Kept × Option Opening →
    Calls₃ Γ (Two (Hashes₂ Γ) Ask₂.Ans y × Kept × Option Opening)
  | .inl (.inl x), s => (·, s) <$> call (R := Two (Hashes₃ Γ) fun x : Ask₃ Γ => x.1.Ans) (.inl (.inl x))
  | .inl (.inr z), s => (·, s) <$> call (R := Two (Hashes₃ Γ) fun x : Ask₃ Γ => x.1.Ans) (.inl (.inr (.inl z)))
  | .inr (.take id S B), s => (fun r => (r, (if r = none then s.1.1 else update s.1.1 id B.shape, s.1.2), s.2)) <$>
      call (R := Two (Hashes₃ Γ) fun x : Ask₃ Γ => x.1.Ans) (.inr ⟨.take id S B, rfl⟩)
  | .inr (.commit id e), s => (fun m => (m.tree.top, (s.1.1, update s.1.2 id (some m)), s.2)) <$>
      proving (commitPool id i (s.1.1 id) fun n => (e n).getD (⟨0, 0, 0, 0⟩, 0))
  | .inr (.prove r c radius), s => (fun o => (o.isSome, s.1, o)) <$> (s.1.2 r.1).elim (pure none) fun m => proving (m.prove r.1 i c radius)
  | .inr (.verify r c), s => (os r.2.1).elim (pure (false, s)) fun o => (fun ok => (decide ok, s)) <$> proving (o.check r (s.1.1 r.1) c.shown)
  | .inr (.make ..), s | .inr (.bind ..), s | .inr (.accept _), s => pure ((), s)
/-- A request for a pool with no block, which a party refuses (V1). -/
def Empty₃ (x : Command (types Γ) ⊕ In₂ Γ × (Party Γ.ρ → Option Opening)) : Prop := x matches .inr (.pool1 _ _ ⟨0, _, _, _⟩, _)
/-- Glaze over ideal coins. -/
abbrev scheme₃ (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ) where
  In := In₂ Γ × (Party Γ.ρ → Option Opening)
  Out := Said₂ Γ × Option Opening
  State := State₂ Γ × Kept
  Shared := Ideal Γ
  Ask := Ask₃ Γ
  Ans x := x.1.Ans
  setup := do
    let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let K ← sample (Common.unif _)
    let k : Public := (a, image a.2 d.secret)
    pure ((k, d.estimate ∅), fun i => ((dealt k d K i, fun _ => none), 0, fun _ => none), {})
  card _ i := i
  given pub h := h = holding pub.1
  coins := pure ()
  step i run x _ s := if Empty₃ x then pure (((.inner .refused, none), []), s) else
    (fun r => (((r.1.1, r.2.2), []), r.1.2, r.2.1)) <$>
      (step₂ i run (x.map id (·.1)) s.1).serve (argue i (x.elim (fun _ _ => none) (·.2))) (s.2, none)
  ideal bad c x z := sample (ideal₂ bad c x.1 z)
  verify _ key M σ := accepts (world₃ Γ).hash 75 key M σ
/-- The log without the openings. -/
def plainLog (w : Log (scheme₃ Γ)) : Log (scheme₂ Γ) :=
  ⟨w.pub, w.events.map fun | .step i run x y n => .step i run (x.map id (·.1)) y.1 n | .corrupt i => .corrupt i⟩
/-- The caps of `model₂`. -/
def model₃ (Γ : Setting) (Qa Qs Qr : ℕ) : Model (scheme₃ Γ) :=
  { Model.static fun c => c.T - 1 with allows w i run x := (model₂ Γ Qa Qs Qr).allows (plainLog w) i run (x.map id (·.1)) }

/-! ## The reduction to the board -/
abbrev OnBoard (Γ : Setting) := Prog (Move (scheme₂ Γ)) Move.Reply
def move₂ (x : Move (scheme₂ Γ)) : OnBoard Γ x.Reply := call x
/-- The step over the check inside a step over the board, if there is one. -/
def In₂.inner : In₂ Γ → Option (In Γ)
  | pool1 id S B => some (.join id S B) | pool7 id _ => some (.ready id) | commit id b => some (.commit id b)
  | reveal id b cms sums => some (.reveal id b cms sums) | score id b seeds => some (.score id b seeds)
  | prove id b k os => some (.prove id b k os) | answer id b _ => some (.answer id b) | _ => none
/-- Answers the operations of a step from what the party said, so that `control` gives the party's public state. -/
def echo (rounds : Rounds Γ) (y : Said₂ Γ) : (x : Op Γ) → OnBoard Γ x.Ans
  | .hash x => move₂ (.oracle (.inl x))
  | .ora z => move₂ (.oracle (.inr (.inl z)))
  | .join .. => pure (y matches .line _)
  | .tag id => pure (if y = .inner .done then (rounds id).map (·.seed) else none)
  | .commit .. => pure (match y with | .inner (.commit cm padded) => (cm, padded) | _ => 0)
  | .«open» .. => pure 0
  | .score _ _ B n _ => pure (match y with | .inner (.scores o) => o (n % B.K) | _ => 0)
  | .prove .. => pure (y matches .proved ..)
  | .check .. => pure false
  | .respond .. => pure 0
/-- The public part of a pool at a party, after a step with input `x` and reply `y`. A share of the link is kept as a share of `μ`. -/
def follow (k : Public) (rounds : Rounds Γ) : In₂ Γ → Said₂ Γ → OnBoard Γ (Rounds Γ) :=
  let change (id : B32) (f : Round Γ → Round Γ) := update rounds id ((rounds id).map f)
  fun
  | .pool1 id S B, .line own => pure (update rounds id (some { set := S, order := B, coins := 0, step := 1, own }))
  | .pool2 id lines, .secret _ => pure (change id fun p => { p with step := 2, lines })
  | .pool3 id secrets, .links _ => (rounds id).elim (pure rounds) fun p => do
    let tr := take 64 (← move₂ (.oracle (.inl k.pk.encode)))
    let seed ← move₂ (.oracle (.inr (.inr (.toss tr p.order.sn id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, secrets l))))))
    let lam ← move₂ (.oracle (.inr (.inr (.link seed))))
    pure (change id fun p => { p with seed, lam })
  | .pool4 id links, .secret _ => pure (change id fun p => { p with links })
  | .prove id b n _, .proved _ ℓ => pure (change id fun p => { p with coins := update p.coins (p.order.number b n) (0, ℓ, 0) })
  | _, _ => pure rounds
/-- The statement of member `l` in the view of a party whose block `b` is proved. -/
def claimOf (s : State₂ Γ) (id : B32) (b : ℕ) (l : Party Γ.ρ) (ℓ : Four) : OnBoard Γ (Option (Round Γ × FullClaim Γ)) :=
  match s.2 id, (s.1.2.1.pools id).map fun h : Held Γ => h.stage b with
  | some p, some (Stage.proved ct k c os) => (fun w => some (p, ⟨p.order.number b k, ct, c, w, p.lam, os l, ℓ, p.order.row⟩)) <$>
      move₂ (.oracle (.inr (.inr (.tossOut p.seed l (p.order.number b k)))))
  | _, _ => pure none
/-- Before a step: binds the values behind the roots of a list that the party accepts, and checks the openings for Answer. A checked
statement is proved on the board, and a reply whose opening fails is marked as spoilt. -/
def before (i : Party Γ.ρ) (s : State₂ Γ) (os : Party Γ.ρ → Option Opening) (g : Desk Γ) : In₂ Γ → OnBoard Γ (In₂ Γ × Desk Γ)
  | .pool2 id lines => (.pool2 id lines, ·) <$> (s.2 id).elim (pure g) fun p => if p.step = 1 ∧ lines i = p.own then
      (List.finRange Γ.ρ.N).foldlM (fun g l => if l ∈ p.set then do
        let (e, g) ← g.look (id, l, (lines l).1) p.order.shape; let _ ← move₂ (.ideal none (.bind (id, l, (lines l).1) e)); pure g
      else pure g) g
    else pure g
  | .answer id b replies => (fun r => (.answer id b r.1, r.2)) <$> (List.finRange Γ.ρ.N).foldlM (fun (replies', g) l => do
      let some (ℓ, o) := (do pure (← if l ∈ (← s.2 id).set.erase i then received i s id b replies l else none, ← os l))
        | pure (update replies' l none, g)
      let some (p, c) ← claimOf s id b l ℓ | pure (update replies' l none, g)
      let r := (id, l, (p.lines l).1); let (ok, g) ← g.pen (reading (o.check r p.order.shape c.shown))
      if ok then
        let _ ← move₂ (.ideal none (.prove r c (radiusFor ((g.found r).getD fun _ => none) c))); pure (replies', g)
      else pure (update replies' l none, g)) (replies, g)
  | x => pure (x, g)
/-- After a step: makes the trees below an honest root, and the opening for an honest proof. -/
def after (i : Party Γ.ρ) (s : State₂ Γ) (g : Desk Γ) : In₂ Γ → Said₂ Γ → OnBoard Γ (Option Opening × Desk Γ)
  | .pool1 id _ B, .line own => (none, ·) <$> g.made (id, i, own.1) B.shape
  | .prove id b _ _, .proved _ ℓ => do (← claimOf s id b i ℓ).elim (pure (none, g)) fun c => g.opening id i c.2.shown
  | _, _ => pure (none, g)
variable (C : Finset (Party Γ.ρ))
/-- How the reduction answers the moves of the adversary. It keeps the log and the public state of each honest party. -/
def extractor (Qa Qs Qr : ℕ) (k : Public) : (x : Move (scheme₃ Γ)) → Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Desk Γ →
    OnBoard Γ (x.Reply × Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Desk Γ)
  | .oracle (.inl x), g => (·, g) <$> move₂ (.oracle (.inl x))
  | .oracle (.inr (.inl z)), g => (·, g) <$> move₂ (.oracle (.inr z))
  | .oracle (.inr (.inr z)), g => (fun r => (r.1, g.1, g.2.1, r.2)) <$> g.2.2.pen (reading (ora₃ z))
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => (·, g) <$> move₂ (.ideal c x.1)
  | .step i run (.inl t), (w, st, g) => do
    let some y ← move₂ (.step i run (.inl t)) | pure (none, w, st, g)
    let s := st i; let l ← (control k i run (.inl t) s.1.2.1).via (echo s.2 y.1)
    pure (some ((y.1, none), y.2), w, update st i ((s.1.1, l.2, s.1.2.2), s.2), g)
  | .step i run (.inr (x, os)), (w, st, g) => if i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows w i run (.inr x) then do
      let s := st i
      let (x, g) ← before i s os g (if Empty₃ (Γ := Γ) (.inr (x, os)) then .pool1 0 ∅ 0 else x)
      let y := (← move₂ (.step i run (.inr x))).elim (.inner .refused) (·.1)
      let l ← x.inner.elim (pure s.1.2.1) fun x => (·.2) <$> (control k i run (.inr x) s.1.2.1).via (echo s.2 y)
      let s : State₂ Γ := ((s.1.1, l, s.1.2.2), ← follow k s.2 x y)
      let (o, g) ← after i s g x y
      pure (some ((y, o), []), w.add (.step i run (.inr x) y []), update st i s, g)
    else pure (none, w, st, g)
/-- The adversary of the game over the board. -/
def extracting {α : Type} (Qa Qs Qr : ℕ) (A : Adversary (scheme₃ Γ) α) : Adversary (scheme₂ Γ) α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => (st i).map (·, 0, fun _ => none))).serve (extractor C Qa Qs Qr pub.1)
    (⟨pub, []⟩, fun _ => ((pub.1, {}, { key := ⟨0, 0⟩, pair := 0 }), fun _ => none), {})

/-! ## The claims -/
variable (n : Numbers) (Qr : ℕ) (A : Adversary (scheme₃ Γ) (Forgery (types Γ)))
/-- The chance of a forgery against Glaze over ideal coins. -/
def advantage₃ : ℝ := let M := model₃ Γ n.Qa n.Qs Qr; M.adv (world₃ Γ).env C (M.unapproved 0) A
def Counted₃ : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM
/-- The counts of the adversary over the board. -/
def Numbers.extracted : Numbers := { n with q := n.q + 2 ^ 16 * n.qM, qM := 2 ^ 5 * n.qM }
/-- `ε_P`, where a step uses the argument at most 32 times and each party commits to at most `Qa` attempts. -/
def proofLoss (N : ℕ) : ℝ := argumentLoss (argumentCalls n.q (2 ^ 5 * n.qM) (N * n.Qa))
/-- Each rounded matrix that a toss can give is tame. -/
def Rotation.Tame (R : Rotation) : Prop := ∀ w ∈ R.twist.support, Game.Tame w.rounded
/-- **The argument realizes the board.** -/
def Argues : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr A, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R.Tame → Counted₃ n A →
  advantage₃ C n Qr A ≤ advantage₂ C n Qr (extracting C n.Qa n.Qs Qr A) + proofLoss n Γ.ρ.N ∧ Counted₂ n.extracted (extracting C n.Qa n.Qs Qr A)
/-- A claim on the three layers joined, for the key-only forger `B` that runs all simulators. -/
def Whole (claim : ∀ (Γ : Setting) (_ : Numbers) (_ : PieceSet Γ.ρ) (_B : Deal Γ.ρ → Public → P (Bytes × Sig))
    (_Bound : ℝ → Prop), Prop) : Prop :=
  ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A, Γ.Fits n → Γ.R.Tame → C ⊆ U.1 → Counted₃ n A →
    let n' := n.extracted
    claim Γ n' U (forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))) fun x =>
      advantage₃ C n Qr A ≤ proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + n'.realized.bound Γ.ρ.m x
/-- **Forgery against Glaze over ideal coins reduces to key-only forgery.** -/
def WholeToKeyOnly : Prop := Whole fun _ _ U B Bound => Bound (keyOnly (shownDeal U) B)
/-- **At `T = N` it reduces to MLWE at the widths of the key and to SelfTargetMSIS**, as in `ToLattices`. -/
def WholeToLattices : Prop := Whole fun Γ _ U B Bound => Γ.ρ.T = Γ.ρ.N → let known := (shownDeal U).map (·.1)
  Bound (World.rom.mlwe (gauss₂ Γ.ρ.width.1 Γ.ρ.width.2) (fun a t => do
    let o ← sample known; accepting B o a (t + image a.2 o.secret)) + World.rom.stmsis87 (solving known B))
/-- **At `T < N` it reduces to grid MLWE and SelfTargetMSIS**, as in `ToGrid`. -/
def WholeToGrid : Prop := Whole fun Γ _ U B Bound => Γ.ρ.T < Γ.ρ.N → let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
  Bound (gridStep Γ.ρ (gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
    World.rom.stmsis87 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B)))
/-- The hash calls of the forger. -/
def WholeForgerCounts : Prop := Whole fun _ n _ B _ =>
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)

end Glaze.Game
