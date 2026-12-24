import Ml87.Glaze.Groups.Statement.Relation
-- A copy of `Ml87.Glaze.Joined.Statement.Argument` for keys on small groups.
/-! # The joined form: the argument

Section 5 of specs/glaze-joined.md: SmallWood with one polynomial for all laws, and the commitment made before the statement.

* A block commits to *columns*, each a polynomial of degree 21: the blind one, one for each row of the witness, and four for each of five masks of degree 58.
* The coefficients stand in two layers of 35 columns, or three of 33 in a key block. Each of the 22 *lines* of a layer takes 21 random values more. These lines and 17 masks are evaluated at 16,384 points,
  with one leaf of a tree for each point and no salt.
* The node of a block hashes its digest and the root of a tree over the salted leaves of its attempts.

**Differences from the specification.** The coins of a block and the salts are exact draws, with no seeds. A transcript holds root and test in place of their digest, the statement in place of its binding, and the matrix of the
test beside the values that give it, and the work reads the transcript in place of its digest. An opening has one path for each position. At the cap of `2²⁴` tries the prover takes the next counter, so its proof fails
but for the chance of the work, and the block goes on to Answer or the pool to Check. The specification refuses there, spends the block and ends the session. Counters and the entries of `z` have no length. The honest prover takes any witness at its radius. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Polynomial Function Classical Matrix
open Finset hiding image
variable {Γ : Setting} {κ : Kind}

/-! ## Layouts and polynomials -/
/-- The layers, the columns of a layer, all columns, and the coefficients of a line (`d₀ + 1`). -/
abbrev Kind.layers : Kind → ℕ | block => 2 | key => 3
abbrev Kind.width : Kind → ℕ | block => 35 | key => 33
abbrev Kind.cols (κ : Kind) : ℕ := κ.layers * κ.width
abbrev Kind.span (κ : Kind) : ℕ := κ.width + 21
instance : NeZero κ.layers := ⟨by cases κ <;> decide⟩
instance : NeZero κ.cols := ⟨by cases κ <;> decide⟩
/-- The column of a row, and column `c` of mask `j`. Column 0 is the blind one, and the columns from `rows + 21` on are zero. -/
def rowCol (r : Fin κ.rows) : Fin κ.cols := Fin.ofNat _ (1 + r)
def maskCol (j : Fin 5) (c : ℕ) : Fin κ.cols := Fin.ofNat _ (1 + κ.rows + 4 * j + c)
/-- The sum of a polynomial over `Ω = {1, …, 17}`, and the Lagrange polynomials of `Ω`. -/
def overΩ (p : Score[X]) : Score := ∑ t ∈ range 17, p.eval ((t + 1 : ℕ) : Score)
def basis (c : Fin 17) : Score[X] := through (Pi.single c 1)
/-- The point of position `p`, on a coset of the subgroup of order `2¹⁴`. -/
def pointAt (p : Fin 16384) : Score := 7 ^ 1000003 * (148483674554 ^ 8) ^ (p.val % 32 * 512 + p.val / 32)
section Values
variable {S : Type} [CommRing S] [Algebra Score S]
/-- Mask `j` from its columns, as a value at `e` or as a polynomial in `e = X`. -/
def maskOf (e : S) (v : Fin κ.cols → S) (j : Fin 5) : S := ∑ c ∈ range 4, v (maskCol j c) * e ^ (if c < 3 then 17 * c else 37)
/-- A law spread over the columns of the witness: each term takes the weight `L` of its column, and reads the rows `p`. -/
def spread (g : Form κ) (L : Fin 17 → S) (p : Fin κ.rows → S) : S :=
  ∑ m ∈ g.support.erase 0, g.coeff m • (L (if h : m.support.Nonempty then h.choose.2 else 0) * m.prod fun c k => p c.1 ^ k)
end Values
/-- One coefficient for each law, and the combined law. -/
abbrev Mix (κ : Kind) := κ.Law → Score
def mixed (Γ : Setting) (s : κ.Says) (γ : Mix κ) : Form κ := ∑ l, γ l • laws Γ s l
/-- The public polynomial of row `r`. -/
def added (s : κ.Says) (r : Fin κ.rows) : Score[X] := through fun t : Fin 22 => if h : t.val < 17 then offset s (r, ⟨t, h⟩) else 0
/-- The coefficients 1 to 58 of the five polynomials `Q`, and `Q` itself, whose sum over `Ω` is the right side of the combined law `g`. -/
abbrev Quotients := Fin 5 → Fin 58 → Score
def whole (g : Form κ) (q : Fin 58 → Score) : Score[X] := poly q * X + C ((-g.coeff 0 - overΩ (poly q * X)) / 17)
/-- The values of all columns at the point `e`: those that were sent, zero at the last columns, and the first column of each mask solved from `Q`. -/
def solved (Γ : Setting) (s : κ.Says) (γ : Fin 5 → Mix κ) (q : Quotients) (e : Score) (v : Fin κ.cols → Score) (g : Fin κ.cols) : Score :=
  if κ.rows + 21 ≤ g.val then 0 else v g + ∑ j, if g = maskCol j 0 then
    (whole (mixed Γ s (γ j)) (q j)).eval e - spread (mixed Γ s (γ j)) (fun c => (basis c).eval e) (fun r => v (rowCol r) + (added s r).eval e) - maskOf e v j else 0

/-! ## Oracles and messages -/
/-- Pool, party and block. A key block has the number 0, and its kind is its mark. -/
abbrev Name (Γ : Setting) := Sid × Party Γ.ρ × ℕ
/-- One value for each line, the values in a leaf of the tree, and the 17 polynomials of the degree test. -/
abbrev Lines (κ : Kind) := Fin κ.layers → Fin 22 → Score
abbrev Cellar (κ : Kind) := Lines κ × (Fin 17 → Score)
abbrev Degree (κ : Kind) := Fin 17 → Fin κ.span → Score
/-- The start of a transcript. -/
structure Start (Γ : Setting) (κ : Kind) where (name : Name Γ) (root : Seed) (test : Degree κ) (said : κ.Says)
/-- The values of the columns at the five points, and the masked values. -/
abbrev Values (κ : Kind) := (Fin 5 → Fin κ.cols → Score) × (Fin 5 → Fin κ.layers → Fin 21 → Score)
/-- `matrix` reads a transcript up to the masked `y`, with the later fields zero. -/
inductive Ora₃ (Γ : Setting)
  | leaf (κ : Kind) (b : Name Γ) (p : Fin 16384) (x : Cellar κ) | fork (l r : Seed) | degree (κ : Kind) (b : Name Γ) (root : Seed)
  | digest (κ : Kind) (b : Name Γ) (root : Seed) (t : Degree κ) | entries (b : Name Γ) (n : ℕ) (salt : B32) (x : Opened) | tree (b : Name Γ) (l r : Seed)
  | node (b : Name Γ) (digest root : Seed) | matrix (t : Start Γ .block) | mix (κ : Kind) (t : Start Γ κ) | points (κ : Kind) (t : Start Γ κ) (q : Quotients) (n : ℕ)
  | finish (κ : Kind) (t : Start Γ κ) (q : Quotients) (n : ℕ) (v : Values κ) (n' : ℕ)
abbrev Ora₃.Ans : Ora₃ Γ → Type
  | leaf .. | fork .. | digest .. | entries .. | tree .. | node .. => Seed | degree κ .. => Fin 17 → Lines κ | matrix _ => Wide | mix κ _ => Fin 5 → Mix κ
  | points .. => Fin 256 × (Fin 5 → Score) | finish .. => Fin 16384 × Finset (Fin 16384)
/-- Eight bits of work with five distinct points from `2²⁰` on. Fourteen bits of work with 21 distinct positions. -/
def Ora₃.law : (z : Ora₃ Γ) → PMF z.Ans
  | leaf .. | fork .. | digest .. | entries .. | tree .. | node .. => Common.unif Seed | degree κ .. => Common.unif (Fin 17 → Lines κ) | matrix _ => testMatrix
  | mix κ _ => Common.unif (Fin 5 → Mix κ) | points .. => given (Common.unif (Fin 256 × (Fin 5 → Score))) fun e => Injective e.2 ∧ ∀ i, 2 ^ 20 ≤ (e.2 i).val
  | finish .. => given (Common.unif (Fin 16384 × Finset (Fin 16384))) fun x => #x.2 = 21
abbrev Code₃ (Γ : Setting) := Prog (Ora₃ Γ) Ora₃.Ans
def ora₃ (z : Ora₃ Γ) : Code₃ Γ z.Ans := call z
/-- What a position shows: the first 17 lines of each layer, and the path. -/
abbrev Column (κ : Kind) := (Fin κ.layers → Fin 17 → Score) × List Seed
/-- A proof from the combinations on, with root and test. It is the whole proof on a key block. -/
structure Proof (κ : Kind) where (root : Seed) (test : Degree κ) (q : Quotients) (n : ℕ) (v : Values κ) (n' : ℕ) (shown : Fin 16384 → Option (Column κ))
/-- What a reply to Prove holds beside the share of the link. -/
structure Opening where
  (leaf : Opened) (salt : B32) (y : Fin 70 → Score) (z : Fin 70 → ℤ) (later : Later) (bits : Fin 215 → Bool) (proof : Proof .block) (path : List Seed)
/-- What is said up to the masked `y`. -/
def Spoken.early (s : Shown) (leaf : Opened) (salt : B32) (y : Fin 70 → Score) : Spoken := ⟨s, leaf, salt, y, 0, 0, 0, fun _ => false⟩

/-! ## The verifier -/
/-- A line from its entries, read in the columns of layer `k`, and its 21 further values. -/
def lineOf (k : Fin κ.layers) (col : Fin κ.cols → Score) (more : Fin 21 → Score) : Score[X] :=
  through fun t : Fin κ.span => if t.val < κ.width then col (Fin.ofNat _ (κ.width * k + t)) else more (Fin.ofNat _ (t - κ.width))
/-- The values of a leaf at position `p`. The last five lines of each layer solve the equations of the five points, and the masks follow from the test. -/
def leafValues (γ : Fin 17 → Lines κ) (t : Degree κ) (e : Fin 5 → Score) (v : Values κ) (p : Fin 16384) (top : Fin κ.layers → Fin 17 → Score) : Cellar κ :=
  let rest (k) := (Matrix.of fun i (j : Fin 5) => e i ^ (17 + j.val))⁻¹ *ᵥ fun i => (lineOf k (v.1 i) (v.2 i k)).eval (pointAt p) - ∑ r, e i ^ r.val * top k r
  let x : Lines κ := fun k r => if h : r.val < 17 then top k ⟨r, h⟩ else rest k (Fin.ofNat _ (r - 17))
  (x, fun j => (poly (t j)).eval (pointAt p) - ∑ k, ∑ r, γ j k r * x k r)
/-- Checks a proof under the name `b`, and gives the digest of the block. -/
def Proof.check (π : Proof κ) (b : Name Γ) (s : κ.Says) : Code₃ Γ (Option Seed) := do
  let d ← ora₃ (.digest κ b π.root π.test); let γ' ← ora₃ (.degree κ b π.root)
  let t : Start Γ κ := ⟨b, π.root, π.test, s⟩
  let γ ← ora₃ (.mix κ t); let e ← ora₃ (.points κ t π.q π.n)
  let v : Values κ := (fun i => solved Γ s γ π.q (e.2 i) (π.v.1 i), π.v.2)
  let w ← ora₃ (.finish κ t π.q π.n v π.n')
  let roots ← each 16384 fun p => (if p ∈ w.2 then π.shown p else none).elim (pure none) fun y => do
    HashTree.climb (fun l r => ora₃ (.fork l r)) 14 p (← ora₃ (.leaf κ b p (leafValues γ' π.test e.2 v p y.1))) y.2
  pure (if e.1 = 0 ∧ w.1 = 0 ∧ ∀ p ∈ w.2, roots p = some π.root then some d else none)
/-- Checks an opening against the node `r` of a block of `K` attempts. -/
def Opening.check (o : Opening) (r : Node Γ) (K : ℕ) (s : Shown) : Code₃ Γ Prop := do
  let b : Name Γ := (r.1, r.2.1, r.2.2.1)
  let G ← ora₃ (.matrix ⟨b, o.proof.root, o.proof.test, .early s o.leaf o.salt o.y⟩)
  let d ← o.proof.check b ⟨s, o.leaf, o.salt, o.y, G, o.z, o.later, o.bits⟩
  let root ← HashTree.climb (fun l r => ora₃ (.tree b l r)) (Nat.clog 2 K) (s.n % K) (← ora₃ (.entries b s.n o.salt o.leaf)) o.path
  let node ← (d.bind fun d => root.map (d, ·)).elim (pure none) fun x => some <$> ora₃ (.node b x.1 x.2)
  pure (s.n / K = b.2.2 ∧ (∀ k, |s.pick.2 k| ≤ 1) ∧ Bounded o.z ∧ node = some r.2.2.2)
/-- Checks a proof against the digest of a key block. -/
def Proof.checkKey (π : Proof .key) (r : KeyRoot Γ) (s : KeyClaim) : Code₃ Γ Prop := (· = some r.2.2) <$> π.check (r.1, r.2.1, 0) s

/-! ## The prover -/
abbrev Cols (κ : Kind) := Fin κ.cols → Fin 22 → Score
/-- The secrets of a block. -/
structure Sealed (κ : Kind) where (col : Cols κ) (more : Fin 21 → Lines κ) (mask : Degree κ)
/-- The committed matrix: the values of the columns of the rows on `Ω`. -/
def held (col : Cols κ) (c : Spot κ) : Score := (poly (col (rowCol c.1))).eval ((c.2.val + 1 : ℕ) : Score)
/-- The committed matrix meets `P`. The last column of each mask starts with 14 zeros, each mask sums to zero over `Ω`, and the last columns are zero. -/
def Fair (P : (Spot κ → Score) → Prop) (col : Cols κ) : Prop := P (held col) ∧
  (∀ j : Fin 5, (∀ r : Fin 22, r.val < 14 → col (maskCol j 3) r = 0) ∧ overΩ (maskOf X (fun g => poly (col g)) j) = 0) ∧ ∀ g, κ.rows + 21 ≤ g.val → col g = 0
def sealing (P : (Spot κ → Score) → Prop) : PMF (Sealed κ) := do pure ⟨← given (Common.unif _) (Fair P), ← Common.unif _, ← Common.unif _⟩
/-- A block holds `κ̂`, `ν` and bits under its bits, and a key block holds its entries. All other places are uniform. -/
def Masked (hat : Fin 128 → Score) (ν : Four) (w : Spot .block → Score) : Prop := Carries hat ν w ∧ ∀ i : Fin 215, w (spot (603 + i)) = 0 ∨ w (spot (603 + i)) = 1
def Keyed (x : (Fin 128 → ℤ) × Four) (w : Spot .key → Score) : Prop := ∀ n < 1290, w (spot n) = keyEntry x n
def Sealed.line (x : Sealed κ) (k : Fin κ.layers) (r : Fin 22) : Score[X] := lineOf k (x.col · r) (x.more · k r)
/-- The values in the leaf at position `p`. -/
def Sealed.at (x : Sealed κ) (p : Fin 16384) : Cellar κ := (fun k r => (x.line k r).eval (pointAt p), fun j => (poly (x.mask j)).eval (pointAt p))
/-- What is public of a block once it is proved: its tree and its test. -/
structure Front (κ : Kind) where (tree : HashTree Seed) (test : Degree κ)
/-- The tree over the digests of the leaves, where `test` forms the test from its challenge. -/
def front (b : Name Γ) (leaves : Fin 16384 → Seed) (test : (Fin 17 → Lines κ) → Degree κ) : Code₃ Γ (Front κ) := do
  let tree ← HashTree.grow (fun l r => ora₃ (.fork l r)) 14 fun p => leaves (Fin.ofNat _ p)
  pure ⟨tree, test (← ora₃ (.degree κ b tree.top))⟩
def Sealed.test (x : Sealed κ) (γ : Fin 17 → Lines κ) : Degree κ := fun j => coeffs _ (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.line k r)
def Sealed.commit (x : Sealed κ) (b : Name Γ) : Code₃ Γ (Front κ) := do front b (← each 16384 fun p => ora₃ (.leaf κ b p (x.at p))) x.test
/-- The work: the first counter from `n` on whose bits are zero, or the one after the given number of tries, with its challenge. -/
def grind {M : Type → Type 1} [Monad M] {W : ℕ} {β : Type} (ask : ℕ → M (Fin (W + 1) × β)) : (tries n : ℕ) → M (ℕ × β)
  | 0, n => (n, ·.2) <$> ask n
  | tries + 1, n => do let w ← ask n; if w.1 = 0 then pure (n, w.2) else grind ask tries (n + 1)
/-- The proof for what was said, on the committed matrix plus the public one. -/
def Sealed.prove (x : Sealed κ) (f : Front κ) (b : Name Γ) (s : κ.Says) : Code₃ Γ (Proof κ) := do
  let t : Start Γ κ := ⟨b, f.tree.top, f.test, s⟩
  let col (g) := poly (x.col g)
  let γ ← ora₃ (.mix κ t)
  let q : Quotients := fun j => coeffs 58 (maskOf X col j + spread (mixed Γ s (γ j)) basis fun r => col (rowCol r) + added s r).divX
  let (n, e) ← grind (fun n => ora₃ (.points κ t q n)) (2 ^ 24) 0
  let v : Values κ := (fun i g => (col g).eval (e i), fun i k u => ∑ r, e i ^ r.val * x.more u k r)
  let (n', places) ← grind (fun n' => ora₃ (.finish κ t q n v n')) (2 ^ 24) 0
  pure ⟨f.tree.top, f.test, q, n, v, n', fun p => if p ∈ places then some (fun k r => (x.at p).1 k (r.castLE (by norm_num)), f.tree.path 14 p) else none⟩
/-- What a party keeps of one block: secrets, tree and test, the opened leaves with their salts, the tree over them and the node. -/
structure Page where (sealed : Sealed .block) (front : Front .block) (leaf : ℕ → Opened × B32) (tree : HashTree Seed) (node : Seed)
/-- What a party keeps of a pool for its proofs. -/
structure Made where (K : ℕ) (key : (Fin 128 → ℤ) × Four) (sheet : Sheet) (page : ℕ → Option Page) (sealed : Sealed .key) (front : Front .key) (listed : List Seed × Seed)
/-- The node over the digest of a block and the tree of its leaves, which is padded with zero digests. -/
def growing (b : Name Γ) (K : ℕ) (leaves : Fin K → Seed) : Code₃ Γ (HashTree Seed) := HashTree.grow (fun l r => ora₃ (.tree b l r)) (Nat.clog 2 K) (padWith 0 leaves)
def commitBlock (b : Name Γ) (K : ℕ) (y : Sheet) : Code₃ Γ Page := do
  let x ← sample (sealing (Masked y.hat y.ν)); let f ← x.commit b; let d ← ora₃ (.digest .block b f.tree.top f.test)
  let leaves ← each K fun k => do
    let o : Opened := fun c => (y.leaf (b.2.2 * K + k)).elim 0 (·.entries c) - held x.col c
    let salt ← sample (Common.unif B32); ((o, salt), ·) <$> ora₃ (.entries b (b.2.2 * K + k) salt o)
  let tree ← growing b K fun k => (leaves k).2
  pure ⟨x, f, padWith 0 fun k => (leaves k).1, tree, ← ora₃ (.node b d tree.top)⟩
/-- The values to which a party commits, as the board notes them. -/
def sheetOf (k : (Fin 128 → ℤ) × Four) (e : ℕ → Option Leaf) : Sheet := ⟨hat k.1, k.2, fun n => (e n).map fun l => { l with entry.d := 1 }⟩
/-- List: commits to `B` blocks of `K` attempts and to the key block. -/
def commitPool (id : Sid) (i : Party Γ.ρ) (K B : ℕ) (k : (Fin 128 → ℤ) × Four) (e : ℕ → Option Leaf) : Code₃ Γ Made := do
  let pages ← each B fun b => commitBlock (id, i, b) K (sheetOf k e)
  let x ← sample (sealing (Keyed k)); let f ← x.commit (id, i, 0); let d ← ora₃ (.digest .key (id, i, 0) f.tree.top f.test)
  pure ⟨K, k, sheetOf k e, padWith none fun b => some (pages b), x, f, List.ofFn fun b => (pages b).node, d⟩
/-- The test of the honest prover: the relation holds, with the witness `w`. -/
def Able (Γ : Setting) (y : Sheet) (s : FullClaim Γ) (r : ℤ) (x : Leaf × (Spot .block → Score)) : Prop := y.Proves x.1 s r ∧ Witnesses Γ y x.1 s.shown r x.2
/-- One trial on the transcript. A kept one gives the masked `y`, the matrix and `z`. -/
def Page.trial (g : Page) (b : Name Γ) (s : Shown) (o : Opened × B32) (a : Fin 257 → ℤ) : Code₃ Γ (Option ((Fin 70 → Score) × Wide × (Fin 70 → ℤ))) := do
  let y ← sample testMask; let d (j : Fin 70) : Score := y j - held g.sealed.col (spot (533 + j))
  let G : Wide ← ora₃ (.matrix ⟨b, g.front.tree.top, g.front.test, .early s o.1 o.2 d⟩); let z := y + G *ᵥ a
  pure (if ← sample (keeps y z) then some (d, G, z) else none)
/-- Prove: opens attempt `s.n` and proves `s` at the radius `r`, if the relation holds and a trial is kept. -/
def Made.prove (m : Made) (id : Sid) (i : Party Γ.ρ) (s : FullClaim Γ) (r : ℤ) : Code₃ Γ (Option (Trial × Opening)) :=
  let b : Name Γ := (id, i, s.n / m.K)
  (m.page b.2.2).elim (pure none) fun g => (anyOf (Able Γ m.sheet s r)).elim (pure none) fun (x, w) => do
    let o := g.leaf (s.n % m.K); let u := held g.sealed.col
    (← trials (g.trial b s.shown o x.entry.a) 4096 1).elim (pure none) fun (count, d, G, z) => do
      let later : Later := fun c => w c - u c; let bits (i : Fin 215) : Bool := w (spot (603 + i)) ≠ u (spot (603 + i))
      let π ← g.sealed.prove g.front b ⟨s.shown, o.1, o.2, d, G, z, later, bits⟩
      pure (some ((count, G, z), ⟨o.1, o.2, d, z, later, bits, π, g.tree.path (Nat.clog 2 m.K) (s.n % m.K)⟩))
/-- Link: the proof on the key block, if its relation holds. -/
def Made.proveKey (m : Made) (id : Sid) (i : Party Γ.ρ) (s : KeyClaim) : Code₃ Γ (Option (Proof .key)) :=
  if s.Holds m.key then some <$> m.sealed.prove m.front (id, i, 0) s else pure none

end Glaze.Game.Joined
