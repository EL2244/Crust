import Ml87.Glaze.Joined.Statement.Argument
-- A copy of `Glaze.Joined.Statement.Ahead` at the constants of ML-DSA-87.
/-! # The joined form: commit ahead, prove later

Lemma A3 of proofs/glaze-joined.md as one game. An environment uses the argument (`arguing`), or the board with real trials beside a simulator (`boarding`). The simulator reads the values behind a list from the
table of its oracle when a party accepts the list. It makes honest trees, leaves and proofs from the statement and the kept trial alone. It writes the oracle at leaves that open, at nodes, at digests of key blocks and at the
matrix of a kept trial.

A string that the network puts at the place of an honest party gets no soundness, and the board takes all statements there. The time of the simulator is not counted: a simulated proof does the work of an honest one, and an
extraction interpolates 44 or 66 lines for each block. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {κ : Kind}

/-! ## Extraction -/
abbrev Table₃ (Γ : Setting) := (z : Ora₃ Γ) → Option z.Ans
namespace Table₃
variable (T : Table₃ Γ)
/-- Root and test behind the digest of a block. -/
def behind (κ : Kind) (b : Name Γ) (d : Seed) : Option (Seed × Degree κ) := anyOf fun y => T (.digest κ b y.1 y.2) = some d
/-- The values in the leaf at position `p` below a root, and the values of the lines there if the test holds on them. -/
def leafAt (κ : Kind) (b : Name Γ) (root : Seed) (p : Fin 16384) : Option (Cellar κ) := do
  let x ← HashTree.walk (fun x => anyOf fun z => T (.fork z.1 z.2) = some x) 14 p root
  anyOf fun v => T (.leaf κ b p v) = some x
def passing (b : Name Γ) (y : Seed × Degree κ) (γ : Fin 17 → Lines κ) (p : Fin 16384) : Option (Lines κ) := do
  let v ← T.leafAt κ b y.1 p
  if ∀ j, (poly (y.2 j)).eval (pointAt p) = v.2 j + ∑ k, ∑ r, γ j k r * v.1 k r then some v.1 else none
/-- The columns of a block, if more than `d₀` positions pass and the lines there fit polynomials of degree `d₀`. -/
def columns (b : Name Γ) (y : Seed × Degree κ) (γ : Fin 17 → Lines κ) : Option (Cols κ) := do
  let R ← anyOf fun R : Fin κ.layers → Fin 22 → Score[X] => κ.span ≤ #{p | T.passing b y γ p ≠ none} ∧ (∀ k r, (R k r).degree < κ.span) ∧
    ∀ p, ∀ v ∈ T.passing b y γ p, ∀ k r, (R k r).eval (pointAt p) = v k r
  pure fun g r => (R (Fin.ofNat _ (g / κ.width)) r).eval ((g.val % κ.width + 1 : ℕ) : Score)
/-- The committed matrix behind a digest. It reads the challenge of the degree test. -/
def matrix (κ : Kind) (b : Name Γ) (d : Seed) : Code₃ Γ (Option (Spot κ → Score)) :=
  (T.behind κ b d).elim (pure none) fun y => (fun γ => (T.columns b y γ).map held) <$> ora₃ (.degree κ b y.1)
/-- The opened leaf of attempt `n` below the root of a block's tree. -/
def opened (b : Name Γ) (K : ℕ) (root : Seed) (n : ℕ) : Option Opened := do
  let d ← if n / K = b.2.2 then HashTree.walk (fun x => anyOf fun y => T (.tree b y.1 y.2) = some x) (Nat.clog 2 K) (n % K) root else none
  (·.2) <$> anyOf fun x : B32 × Opened => T (.entries b n x.1 x.2) = some d
/-- The values behind a node. -/
def sheet (b : Name Γ) (K : ℕ) (node : Seed) : Code₃ Γ (Option Sheet) :=
  (anyOf fun y : Seed × Seed => T (.node b y.1 y.2) = some node).elim (pure none) fun y => (·.map fun w =>
    ⟨fun j => w (spot j), fun j => w (spot (128 + j)), fun n => (T.opened b K y.2 n).bind fun x => leafOf fun c => w c + if h : IsLeaf c then x ⟨c, h⟩ else 0⟩) <$>
    T.matrix .block b y.1
/-- **Extraction.** The values behind the nodes and the digest that member `l` listed. -/
def extract (id : Sid) (l : Party Γ.ρ) (K : ℕ) (x : Listed) : Code₃ Γ ((ℕ → Option Sheet) × Option ((Fin 128 → ℤ) × Four)) := do
  let y ← each x.nodes.length fun b => T.sheet (id, l, b) K x.nodes[b]
  pure (padWith none y, (← T.matrix .key (id, l, 0) x.key).map keyOf)
end Table₃
/-- A radius at which the extracted values meet the relation. It lies among 8,192 values. -/
def radiusFor (y : Option Sheet) (s : FullClaim Γ) : ℤ := (anyOf fun r => ∃ y' ∈ y, ∃ x, y'.Proves x s r).getD 0

/-! ## Simulation -/
/-- A program that reads the oracles of the argument and may write them. -/
abbrev Pen (Γ : Setting) := Prog (Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) (Two Ora₃.Ans fun _ => Unit)
def reading {α : Type} (p : Code₃ Γ α) : Pen Γ α := p.via fun z => call (R := Two Ora₃.Ans fun _ => Unit) (.inl z)
def writing (z : Ora₃ Γ) (v : z.Ans) : Pen Γ Unit := call (R := Two Ora₃.Ans fun _ => Unit) (.inr ⟨z, v⟩)
/-- Runs such a program on a table. A point with no value gets a fresh one. -/
def Pen.on {Q α : Type} {R : Q → Type} (p : Pen Γ α) (T : Table₃ Γ) : Prog Q R (α × Table₃ Γ) := p.serve (fun
  | .inl z, T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)
  | .inr z, T => pure ((), update T z.1 (some z.2))) T
/-- Uniform digests in place of the leaves of a tree, with the tree and a uniform test. -/
structure Blank (κ : Kind) where (leaves : Fin 16384 → Seed) (front : Front κ)
def blank (κ : Kind) (b : Name Γ) : Pen Γ (Blank κ) := do
  let x ← sample (Common.unif (Fin 16384 → Seed)); let t ← sample (Common.unif (Degree κ))
  (⟨x, ·⟩) <$> reading (front b x fun _ => t)
/-- What the simulator keeps of an honest pool: for each block also uniform digests in place of the leaves of its attempts, and the tree over them. -/
structure Faked where (K : ℕ) (listed : List Seed × Seed) (page : ℕ → Option (Blank .block × (ℕ → Seed) × HashTree Seed)) (key : Blank .key)
/-- Makes the trees of an honest pool below the given nodes and digest. -/
def fakePool (id : Sid) (i : Party Γ.ρ) (K : ℕ) (x : List Seed × Seed) : Pen Γ Faked := do
  let pages ← each x.1.length fun b => do
    let y ← blank .block (id, i, b); let d ← reading (ora₃ (.digest .block (id, i, b) y.front.tree.top y.front.test))
    let leaves ← sample (Common.unif (Fin K → Seed)); let tree ← reading (growing (id, i, b) K leaves)
    writing (.node (id, i, b) d tree.top) x.1[b]; pure (y, padWith 0 leaves, tree)
  let y ← blank .key (id, i, 0); writing (.digest .key (id, i, 0) y.front.tree.top y.front.test) x.2
  pure ⟨K, x, padWith none fun b => some (pages b), y⟩
/-- A proof from the combinations on, from what was said alone. -/
def Blank.prove (y : Blank κ) (b : Name Γ) (s : κ.Says) : Pen Γ (Proof κ) := do
  let t : Start Γ κ := ⟨b, y.front.tree.top, y.front.test, s⟩
  let γ ← reading (ora₃ (.mix κ t)); let q ← sample (Common.unif Quotients)
  let (n, e) ← reading (grind (fun n => ora₃ (.points κ t q n)) (2 ^ 24) 0)
  let u ← sample (Common.unif (Values κ)); let v : Values κ := (fun i => solved Γ s γ q (e i) (u.1 i), u.2)
  let (n', places) ← reading (grind (fun n' => ora₃ (.finish κ t q n v n')) (2 ^ 24) 0)
  let γ' ← reading (ora₃ (.degree κ b t.root))
  let shown ← each 16384 fun p => if p ∈ places then do
      let top ← sample (Common.unif (Fin κ.layers → Fin 17 → Score))
      writing (.leaf κ b p (leafValues γ' t.test e v p top)) (y.leaves p); pure (some (top, y.front.tree.path 14 p))
    else pure none
  pure ⟨t.root, t.test, q, n, v, n', shown⟩
/-- **Simulation.** An opening with a proof of `s`, from the statement and the kept trial. -/
def Faked.prove (m : Faked) (id : Sid) (i : Party Γ.ρ) (s : Shown) (τ : Trial) : Pen Γ (Option Opening) :=
  let b : Name Γ := (id, i, s.n / m.K)
  (m.page b.2.2).elim (pure none) fun (y, leaves, tree) => do
    let (salt, x) ← sample (Common.unif (B32 × Opened)); writing (.entries b s.n salt x) (leaves (s.n % m.K))
    let d ← sample (Common.unif (Fin 70 → Score)); writing (.matrix ⟨b, y.front.tree.top, y.front.test, .early s x salt d⟩) τ.2.1
    let (later, bits) ← sample (Common.unif (Later × (Fin 215 → Bool)))
    let π ← y.prove b ⟨s, x, salt, d, τ.2.1, τ.2.2, later, bits⟩
    pure (some ⟨x, salt, d, τ.2.2, later, bits, π, tree.path (Nat.clog 2 m.K) (s.n % m.K)⟩)

/-! ## The lemma as a game -/
/-- How honest parties use the argument. `K` is the count of attempts in a block, and `B` the count of blocks. -/
inductive Use (Γ : Setting)
  | commit (id : Sid) (i : Party Γ.ρ) (K B : ℕ) (k : (Fin 128 → ℤ) × Four) (e : ℕ → Option Leaf) | accept (id : Sid) (l : Party Γ.ρ) (K : ℕ) (x : Listed)
  | prove (id : Sid) (i : Party Γ.ρ) (s : FullClaim Γ) (radius : ℤ) | verify (r : Node Γ) (s : FullClaim Γ) (o : Opening)
  | proveKey (id : Sid) (i : Party Γ.ρ) (s : KeyClaim) | verifyKey (r : KeyRoot Γ) (s : KeyClaim) (π : Proof .key)
abbrev Use.Ans : Use Γ → Type
  | commit .. => List Seed × Seed | accept .. => Unit | prove .. => Option (Trial × Opening) | proveKey .. => Option (Proof .key) | verify .. | verifyKey .. => Bool
def Use.refuse : (x : Use Γ) → x.Ans | commit .. => ([], 0) | accept .. => () | prove .. | proveKey .. => none | verify .. | verifyKey .. => false
/-- What both worlds note: the length of blocks in each pool, the counts of committed blocks and of accepted strings, who committed, the accepted lists and the proved blocks. -/
structure Noted (Γ : Setting) where
  (size : Sid → Option ℕ := fun _ => none) (count seen : ℕ := 0) (committed : Set (Sid × Party Γ.ρ) := ∅) (accepted : Set (Sid × Party Γ.ρ × Listed) := ∅)
  (proved : Set (Kind × Name Γ) := ∅)
/-- The rules of use, where `C` holds the corrupt parties. An honest party commits once in a pool, to a `κ` in range, within `cap` blocks in all. A pool has one length of blocks. A block and a key block are proved
once. A list is accepted before it is used, within `2⁷ cap` strings in all. The rounded matrix of a statement is tame, and an honest challenge has coefficients in `{-1, 0, 1}`. -/
def Noted.Allows (z : Noted Γ) (C : Finset (Party Γ.ρ)) (cap : ℕ) : Use Γ → Prop
  | .commit id i K B k _ => i ∉ C ∧ (id, i) ∉ z.committed ∧ 0 < K ∧ K ≤ 2 ^ 9 ∧ z.count + B + 1 ≤ cap ∧ (∀ K' ∈ z.size id, K' = K) ∧ Short k.1
  | .accept id _ K x => 0 < K ∧ K ≤ 2 ^ 9 ∧ z.seen + x.nodes.length + 1 ≤ 2 ^ 7 * cap ∧ ∀ K' ∈ z.size id, K' = K
  | .prove id i s _ => (id, i) ∈ z.committed ∧ (.block, id, i, s.n / (z.size id).getD 0) ∉ z.proved ∧ Tame s.w.1.rounded ∧ ∀ k, |s.pick.2 k| ≤ 1
  | .verify r s _ => (∃ x, (r.1, r.2.1, x) ∈ z.accepted ∧ x.nodes[r.2.2.1]? = some r.2.2.2) ∧ Tame s.w.1.rounded
  | .proveKey id i _ => (id, i) ∈ z.committed ∧ (.key, id, i, 0) ∉ z.proved
  | .verifyKey r .. => ∃ x, (r.1, r.2.1, x) ∈ z.accepted ∧ x.key = r.2.2
def Noted.after (z : Noted Γ) : Use Γ → Noted Γ
  | .commit id i K B .. => { z with size := update z.size id (some K), count := z.count + B + 1, committed := insert (id, i) z.committed }
  | .accept id l K x => { z with size := update z.size id (some K), seen := z.seen + x.nodes.length + 1, accepted := insert (id, l, x) z.accepted }
  | .prove id i s _ => { z with proved := insert (.block, id, i, s.n / (z.size id).getD 0) z.proved }
  | .proveKey id i _ => { z with proved := insert (.key, id, i, 0) z.proved }
  | .verify .. | .verifyKey .. => z
abbrev Uses (Γ : Setting) : Ora₃ Γ ⊕ Use Γ → Type := Two Ora₃.Ans Use.Ans
/-- Answers oracle calls by `read`, and each allowed use by `run`. -/
def serving {σ Q : Type} {R : Q → Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) (read : (z : Ora₃ Γ) → σ → Prog Q R (z.Ans × σ))
    (run : Noted Γ → (x : Use Γ) → σ → Prog Q R (x.Ans × σ)) : (x : Ora₃ Γ ⊕ Use Γ) → Noted Γ × σ → Prog Q R (Uses Γ x × Noted Γ × σ)
  | .inl z, s => (fun r => (r.1, s.1, r.2)) <$> read z s.2
  | .inr x, s => if s.1.Allows C cap x then (fun r => (r.1, s.1.after x, r.2)) <$> run s.1 x s.2 else pure (x.refuse, s)
/-- The argument. -/
def arguing (n : Noted Γ) : (x : Use Γ) → (Sid × Party Γ.ρ → Option Made) → Code₃ Γ (x.Ans × (Sid × Party Γ.ρ → Option Made))
  | .commit id i K B k e, s => (fun m => (m.listed, update s (id, i) (some m))) <$> commitPool id i K B k e
  | .accept .., s => pure ((), s)
  | .prove id i c r, s => (·, s) <$> (s (id, i)).elim (pure none) fun m => m.prove id i c r
  | .verify r c o, s => (fun ok => (decide ok, s)) <$> o.check r ((n.size r.1).getD 0) c.shown
  | .proveKey id i c, s => (·, s) <$> (s (id, i)).elim (pure none) fun m => m.proveKey id i c
  | .verifyKey r c π, s => (fun ok => (decide ok, s)) <$> π.checkKey r c
/-- The state of the simulator: the table, the honest pools, and the values that it first read behind each node. -/
structure Desk (Γ : Setting) where
  (table : Table₃ Γ := fun _ => none) (faked : Sid × Party Γ.ρ → Option Faked := fun _ => none) (found : Node Γ → Option (Option Sheet) := fun _ => none)
namespace Desk
variable {Q α : Type} {R : Q → Type} (g : Desk Γ)
def pen (p : Pen Γ α) : Prog Q R (α × Desk Γ) := (fun r => (r.1, { g with table := r.2 })) <$> p.on g.table
def made (id : Sid) (i : Party Γ.ρ) (K : ℕ) (x : List Seed × Seed) : Prog Q R (Desk Γ) :=
  (fun y => { y.2 with faked := update g.faked (id, i) (some y.1) }) <$> g.pen (fakePool id i K x)
def look (id : Sid) (l : Party Γ.ρ) (K : ℕ) (x : Listed) : Prog Q R (((ℕ → Option Sheet) × Option ((Fin 128 → ℤ) × Four)) × Desk Γ) :=
  (fun y => (y.1, { y.2 with found := fun r =>
    if r.1 = id ∧ r.2.1 = l ∧ x.nodes[r.2.2.1]? = some r.2.2.2 then (g.found r).or (some (y.1.1 r.2.2.1)) else g.found r })) <$> g.pen (reading (g.table.extract id l K x))
def opening (id : Sid) (i : Party Γ.ρ) (s : Shown) (τ : Trial) : Prog Q R (Option Opening × Desk Γ) := (g.faked (id, i)).elim (pure (none, g)) fun m => g.pen (m.prove id i s τ)
def tying (id : Sid) (i : Party Γ.ρ) (s : KeyClaim) : Prog Q R (Option (Proof .key) × Desk Γ) :=
  (g.faked (id, i)).elim (pure (none, g)) fun m => g.pen (some <$> m.key.prove (id, i, 0) s)
/-- The node and the digest under which party `i` proves. -/
def node (id : Sid) (i : Party Γ.ρ) (n : ℕ) : Node Γ := (g.faked (id, i)).elim (id, i, 0, 0) fun m => (id, i, n / m.K, m.listed.1.getD (n / m.K) 0)
def key (id : Sid) (i : Party Γ.ρ) : KeyRoot Γ := (id, i, (g.faked (id, i)).elim 0 (·.listed.2))
end Desk
/-- The board beside the simulator. A proof is accepted if it checks and the board holds its statement. -/
def boarding (C : Finset (Party Γ.ρ)) (n : Noted Γ) : (x : Use Γ) → Desk Γ × Board Γ → Closed (x.Ans × Desk Γ × Board Γ) :=
  let post (c) (x : Post Γ) (z : Board Γ) : Closed (x.Ans × Board Γ) := sample (board realTest (· ∈ C) c x z)
  fun
  | .commit id i K B k e, (g, z) => do let (x, z) ← post (some i) (.commit id B k.1 k.2 e) z; pure (x, ← g.made id i K x, z)
  | .accept id l K x, (g, z) => do
    let (y, g) ← g.look id l K x; let (_, z) ← post none (.bind id l x y.1 y.2) z
    pure ((), g, (← post none (.accept id l x) z).2)
  | .prove id i s r, (g, z) => do
    let (τ, z) ← post (some i) (.prove (g.node id i s.n) s r none) z
    τ.elim (pure (none, g, z)) fun τ => (fun o => (o.1.map (τ, ·), o.2, z)) <$> g.opening id i s.shown τ
  | .verify r s o, (g, z) => do
    let (ok, g) ← g.pen (reading (o.check r ((n.size r.1).getD 0) s.shown))
    if ok then
      let (_, z) ← post none (.prove r s (radiusFor (g.found r).join s) none) z
      (fun y => (y.1, g, y.2)) <$> post none (.verify r s) z
    else pure (false, g, z)
  | .proveKey id i s, (g, z) => do
    let (ok, z) ← post (some i) (.proveKey (g.key id i) s) z
    if ok then (fun o => (o.1, o.2, z)) <$> g.tying id i s else pure (none, g, z)
  | .verifyKey r s π, (g, z) => do
    let (ok, g) ← g.pen (reading (π.checkKey r s))
    if ok then
      let (_, z) ← post none (.proveKey r s) z
      (fun y => (y.1, g, y.2)) <$> post none (.verifyKey r s) z
    else pure (false, g, z)
/-- `ε_P` for `Q` calls of the oracles of the argument, with the term of `ε_z` for calls on the inputs of trials. -/
def argumentLoss (Q : ℕ) : ℝ := Q / 2 ^ (192.6 : ℝ) + 2 * Q ^ 2 / 2 ^ 384 + Q / 2 ^ 1000
/-- The calls that count, for `q` calls of the environment, `m` uses and `cap` committed blocks. A block takes under `2¹⁶` calls with the strings that are accepted for it, and a proof has at most `2¹²` trials. The
tries of the honest work do not count. -/
def argumentCalls (q m cap : ℕ) : ℕ := q + 2 ^ 13 * m + 2 ^ 16 * cap
/-- **Lemma A3.** Each event is at most `ε_P` more likely beside the argument than beside the board with the simulator. -/
def LemmaA3 : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (cap q m : ℕ) (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop), Γ.OnLines →
  Law.Calls Sum.isLeft D q → Law.Calls Sum.isRight D m →
  (Env.random Ora₃.law).Pr (Prod.fst <$> D.serve (serving C cap (fun z s => (·, s) <$> ora₃ z) arguing) ({}, fun _ => none)) ≤
    (Env.random (R := Nothing) fun e => e.elim).Pr (Prod.fst <$> D.serve
      (serving C cap (fun z s => (fun r => (r.1, r.2, s.2)) <$> s.1.pen (reading (ora₃ z))) (boarding C)) ({}, {}, {})) +
    argumentLoss (argumentCalls q m cap)

end Glaze.Game.Joined
