import Ml87.Glaze.Centred.Game.Statement.Relation
-- A copy of `Glaze.Centred.Game.Statement.Argument` at the constants of ML-DSA-87.
/-! # Glaze: the argument

Section 10 of specs/glaze.md and code/glaze/proof at 192 bits: SmallWood with the commitment made before the statement.

* A block commits to 224 *columns*, each a polynomial of degree 21. Column `r < 146` carries row `r` of the witness: a mask, or `κ` with its
  digits. Eleven and four columns carry each masking polynomial `M₁` and `M₂` of five repetitions.
* The coefficients stand in four layers of 22 *rows* with 56 entries. Each row takes 27 random values more and is a polynomial of degree
  82. These rows and 20 masks are evaluated at 8,192 points, with one salted leaf of a tree for each point.
* The tree of a pool holds the digests of the blocks and then the salted leaves of the attempts.

Differences from the code. The coins of a block, the salts and the start of the work are exact draws, with no seeds. An opening
has one path for each position, where the code shares nodes. One call gives the bits of the work and the positions. The honest
work stops after `2²⁰` tries. The honest prover takes any later entries that meet the constraints at its radius. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Polynomial Function Classical Matrix
open Finset hiding image
variable {Γ : Setting}

/-! ## Trees -/
inductive HashTree (δ : Type) | leaf (x : δ) | fork (x : δ) (l r : HashTree δ)
namespace HashTree
variable {δ : Type} {M : Type → Type 1} [Monad M] (node : δ → δ → M δ)
def top : HashTree δ → δ | leaf x | fork x .. => x
/-- The tree of depth `d` over the first `2^d` leaves. -/
def grow : ℕ → (ℕ → δ) → M (HashTree δ)
  | 0, x => pure (leaf (x 0))
  | d + 1, x => do let l ← grow d x; let r ← grow d fun i => x (2 ^ d + i); pure (fork (← node l.top r.top) l r)
/-- The siblings on the way from the root to leaf `p`. -/
def path : ℕ → HashTree δ → ℕ → List δ
  | d + 1, fork _ l r, p => if p < 2 ^ d then r.top :: path d l p else l.top :: path d r (p - 2 ^ d)
  | _, _, _ => []
/-- The root to which the leaf `x` at place `p` and the siblings lead. -/
def climb : ℕ → ℕ → δ → List δ → M (Option δ)
  | 0, p, x, s => pure (if p = 0 ∧ s = [] then some x else none)
  | _ + 1, _, _, [] => pure none
  | d + 1, p, x, y :: s => do
    (← climb d (if p < 2 ^ d then p else p - 2 ^ d) x s).elim (pure none) fun z => some <$> if p < 2 ^ d then node z y else node y z
end HashTree

/-! ## Polynomials -/
/-- The polynomial with the coefficients `a`, the first coefficients of a polynomial, and the polynomial with the values `a` at `1, …, n`. -/
def poly {n : ℕ} (a : Fin n → Score) : Score[X] := ∑ r : Fin n, monomial r.val (a r)
def coeffs (n : ℕ) (p : Score[X]) : Fin n → Score := fun r => p.coeff r
def through {n : ℕ} (a : Fin n → Score) : Score[X] := Lagrange.interpolate univ (fun t : Fin n => ((t.val + 1 : ℕ) : Score)) a
/-- The polynomial that vanishes on `Ω = {1, …, 16}`, and the sum of a polynomial over `Ω`. -/
def vanish : Score[X] := ∏ t ∈ range 16, (X - C ((t + 1 : ℕ) : Score))
def overΩ (p : Score[X]) : Score := ∑ t ∈ range 16, p.eval ((t + 1 : ℕ) : Score)
/-- The point of position `p`, on a coset of the subgroup of order `2¹³`. -/
def pointAt (p : Fin 8192) : Score := 7 ^ 1000003 * (148483674554 ^ 16) ^ (p.val % 32 * 256 + p.val / 32)
section Joined
variable {S : Type} [CommRing S] [Algebra Score S] (e : S) (v : Fin 224 → S) (j : Fin 5)
/-- `M₁` and `M₂` of repetition `j` from their columns, as values at `e` or as polynomials in `e = X`. -/
def maskOne : S := ∑ c ∈ range 11, v (Fin.ofNat _ (146 + 11 * j + c)) * e ^ (if c < 10 then 16 * c else 152)
def maskTwo : S := ∑ c ∈ range 4, v (Fin.ofNat _ (201 + 4 * j + c)) * e ^ (if c < 3 then 16 * c else 36)
/-- A law spread over the columns: each term takes the weight `L` of its column, and reads the rows `p`. -/
def spread (g : Form) (L : Fin 16 → S) (p : Fin 146 → S) : S :=
  ∑ m ∈ g.support.erase 0, g.coeff m • (L (if h : m.support.Nonempty then h.choose.2 else 0) * m.prod fun c k => p c.1 ^ k)
end Joined
/-- The challenges of one repetition. -/
abbrev Mix := Fin 146 ⊕ Law → Score
def Mix.rules {S : Type} [CommRing S] [Algebra Score S] (γ : Mix) (p : Fin 146 → S) : S := ∑ r, γ (.inl r) • rule r p
def Mix.laws (γ : Mix) (ρ : Row) (s : Shown) : Form := ∑ l, γ (.inr l) • l.form ρ s
/-- The Lagrange polynomials of `Ω`, and the public polynomial of row `r`. -/
def basis (c : Fin 16) : Score[X] := through (Pi.single c 1)
def added (x : Opened) (y : Later) (r : Fin 146) : Score[X] := through fun t : Fin 22 => if h : t.val < 16 then offset x y (r, ⟨t, h⟩) else 0

/-! ## Oracles and messages -/
abbrev B24 := Fin 24 → Fin 256
/-- Pool, party and block. -/
abbrev Name (Γ : Setting) := B32 × Party Γ.ρ × ℕ
/-- One value for each row, and the 20 polynomials of the degree test. -/
abbrev Rows := Fin 4 → Fin 22 → Score
abbrev Test := Fin 20 → Fin 83 → Score
/-- The start of a transcript: name, statement, digest of the block, opened leaf, root, test and later entries. -/
abbrev Start (Γ : Setting) := Name Γ × Shown × Seed × Opened × Seed × Test × Later
abbrev Quotients := (Fin 5 → Fin 174 → Score) × (Fin 5 → Fin 57 → Score)
/-- The values of the columns at the six points, and the combined random values. -/
abbrev Values := (Fin 6 → Fin 221 → Score) × (Fin 6 → Fin 4 → Fin 27 → Score)
inductive Ora₃ (Γ : Setting)
  | leaf (b : Name Γ) (p : Fin 8192) (x : Rows × (Fin 20 → Score)) (salt : B24) | node (l r : Seed) | degree (b : Name Γ) (root : Seed)
  | block (b : Name Γ) (root : Seed) (t : Test) | entries (b : Name Γ) (k : ℕ) (x : Opened) (salt : B24) | tree (l r : Dig)
  | mix (t : Start Γ) | points (t : Start Γ) (q : Quotients) | finish (t : Start Γ) (q : Quotients) (v : Values) (nonce : ℕ)
abbrev Ora₃.Ans : Ora₃ Γ → Type
  | leaf .. | node .. | block .. | entries .. => Seed | degree .. => Fin 20 → Rows | tree .. => Dig | mix _ => Fin 5 → Mix
  | points .. => Fin 6 → Score | finish .. => Fin 4096 × Finset (Fin 8192)
/-- Six distinct points from `2²⁰` on. Twelve bits of work with 27 distinct positions. -/
def Ora₃.law : (z : Ora₃ Γ) → PMF z.Ans
  | leaf .. | node .. | block .. | entries .. => Common.unif Seed | degree .. => Common.unif (Fin 20 → Rows) | tree .. => Common.unif Dig
  | mix _ => Common.unif (Fin 5 → Mix) | points .. => given (Common.unif (Fin 6 → Score)) fun e => Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val
  | finish .. => given (Common.unif (Fin 4096 × Finset (Fin 8192))) fun x => #x.2 = 27
abbrev Code₃ (Γ : Setting) := Prog (Ora₃ Γ) Ora₃.Ans
def ora₃ (z : Ora₃ Γ) : Code₃ Γ z.Ans := call z
/-- What a position shows: the first 16 rows of each layer, the salt and the path. -/
abbrev Column := (Fin 4 → Fin 16 → Score) × B24 × List Seed
structure Proof where
  (root : Seed) (test : Test) (later : Later) (q : Quotients) (v : Values) (nonce : ℕ) (shown : Fin 8192 → Option Column)
/-- What a reply to Prove holds beside view and link. -/
structure Opening where (leaf : Opened) (salt : B24) (path : List Dig) (block : Dig) (blockPath : List Dig) (proof : Proof)
/-- 48 bytes as a leaf of the pool's tree, and the first 48 bytes of such a leaf. -/
def widen (x : Seed) : Dig := fun i => if h : i.val < 48 then x ⟨i, h⟩ else 0
def narrow (x : Dig) : Seed := fun i => x (i.castLE (by norm_num))
/-- The count of blocks of a pool, and of attempts in a block. -/
structure Shape where (blocks K : ℕ)
instance : Zero Shape := ⟨⟨0, 0⟩⟩
abbrev Shape.size (B : Shape) : ℕ := B.blocks * B.K
abbrev Order.shape (B : Order Γ) : Shape := ⟨B.blocks, B.K⟩
/-- The depth of the tree of a pool. -/
def depth (B : Shape) : ℕ := Nat.clog 2 (B.blocks + B.size)

/-! ## The verifier -/
/-- A row from its 56 entries, read in the columns of layer `k`, and its 27 further values. -/
def rowOf (k : Fin 4) (col : Fin 224 → Score) (more : Fin 27 → Score) : Score[X] :=
  through fun t : Fin 83 => if t.val < 56 then col (Fin.ofNat _ (56 * k + t)) else more (Fin.ofNat _ (t - 56))
/-- The sent values of the columns at point `i`. The last three columns are read as zero. -/
def Values.col (v : Values) (i : Fin 6) (g : Fin 224) : Score := if h : g.val < 221 then v.1 i ⟨g, h⟩ else 0
/-- The values of a leaf at position `p`. The last six rows of each layer solve the equations of the six points, and the masks follow from
the test. -/
def leafValues (γ : Fin 20 → Rows) (t : Test) (e : Fin 6 → Score) (v : Values) (p : Fin 8192) (top : Fin 4 → Fin 16 → Score) :
    Rows × (Fin 20 → Score) :=
  let rest (k) := (Matrix.of fun i (j : Fin 6) => e i ^ (16 + j.val))⁻¹ *ᵥ fun i =>
    (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) - ∑ r, e i ^ r.val * top k r
  let rows : Rows := fun k r => if h : r.val < 16 then top k ⟨r, h⟩ else rest k (Fin.ofNat _ (r - 16))
  (rows, fun j => (poly (t j)).eval (pointAt p) - ∑ k, ∑ r, γ j k r * rows k r)
/-- The two identities of each repetition at each point. -/
def Identities (t : Start Γ) (γ : Fin 5 → Mix) (q : Quotients) (e : Fin 6 → Score) (v : Fin 6 → Fin 221 → Score) : Prop := ∀ j i,
  let col := Values.col (v, 0) i; let rows (r : Fin 146) := col (r.castLE (by norm_num)) + (added t.2.2.2.1 t.2.2.2.2.2.2 r).eval (e i)
  let g := (γ j).laws (Γ.row (Shown.size t.2.1)) t.2.1; let c := (-g.coeff 0 - overΩ (poly (q.2 j) * X)) / 16
  vanish.eval (e i) * ((poly (q.1 j)).eval (e i) - maskOne (e i) col j) = (γ j).rules rows ∧
  (poly (q.2 j)).eval (e i) * e i + c = maskTwo (e i) col j + spread g (fun c => (basis c).eval (e i)) rows
/-- Checks a proof for the block `b` with the digest `d`. -/
def Proof.check (π : Proof) (b : Name Γ) (s : Shown) (d : Seed) (x : Opened) : Code₃ Γ Prop := do
  let d' ← ora₃ (.block b π.root π.test); let γ' ← ora₃ (.degree b π.root)
  let t : Start Γ := (b, s, d, x, π.root, π.test, π.later)
  let γ ← ora₃ (.mix t); let e ← ora₃ (.points t π.q); let w ← ora₃ (.finish t π.q π.v π.nonce)
  let roots ← each 8192 fun p => (if p ∈ w.2 then π.shown p else none).elim (pure none) fun y => do
    HashTree.climb (fun l r => ora₃ (.node l r)) 13 p (← ora₃ (.leaf b p (leafValues γ' π.test e π.v p y.1) y.2.1)) y.2.2
  pure ((∀ k, |s.2.2.1 k| ≤ 1) ∧ d' = d ∧ w.1 = 0 ∧ (∀ p ∈ w.2, roots p = some π.root) ∧ Identities t γ π.q e π.v.1)
/-- Checks an opening against the root `r` of a pool of the shape `B` (V14 and V15). -/
def Opening.check (o : Opening) (r : Root Γ) (B : Shape) (s : Shown) : Code₃ Γ Prop := do
  let b : Name Γ := (r.1, r.2.1, s.1 / B.K); let climb := HashTree.climb (fun l r => ora₃ (.tree l r)) (depth B)
  let x ← climb (B.blocks + s.1) (widen (← ora₃ (.entries b (s.1 % B.K) o.leaf o.salt))) o.path; let y ← climb b.2.2 o.block o.blockPath
  pure (s.1 < B.size ∧ x = some r.2.2 ∧ y = some r.2.2 ∧ (← o.proof.check b s (narrow o.block) o.leaf))

/-! ## The prover -/
/-- The secrets of a block. -/
structure Sealed where (col : Fin 224 → Fin 22 → Score) (more : Fin 27 → Rows) (mask : Test) (salt : Fin 8192 → B24)
/-- The committed matrix: the values of the first 146 columns on `Ω`. -/
def held (col : Fin 224 → Fin 22 → Score) (c : Spot) : Score := (poly (col (c.1.castLE (by norm_num)))).eval ((c.2.val + 1 : ℕ) : Score)
/-- The columns of an honest block hold `κ`, masks at the places of leaf and later entries, and zero at all other places. The last column of each
masking polynomial starts with zeros, each `M₂` sums to zero over `Ω`, and the last three columns are zero. -/
def Fair (κ : Fin 128 → ℤ) (col : Fin 224 → Fin 22 → Score) : Prop :=
  (∀ c, ¬ IsLeaf c → ¬ IsLater c → held col c = if IsKey c then keyEntry κ c else 0) ∧
  (∀ j : Fin 5, (∀ r : Fin 22, (r.val < 8 → col (Fin.ofNat _ (156 + 11 * j)) r = 0) ∧ (r.val < 12 → col (Fin.ofNat _ (204 + 4 * j)) r = 0)) ∧
    overΩ (maskTwo X (fun g => poly (col g)) j) = 0) ∧ ∀ g, 221 ≤ g.val → col g = 0
def sealing (κ : Fin 128 → ℤ) : PMF Sealed := do
  pure ⟨← given (Common.unif _) (Fair κ), ← Common.unif _, ← Common.unif _, ← Common.unif _⟩
def Sealed.row (x : Sealed) (k : Fin 4) (r : Fin 22) : Score[X] := rowOf k (x.col · r) (x.more · k r)
/-- What is public of a block once it is proved: its tree, test and digest. -/
structure Front where (tree : HashTree Seed) (test : Test) (digest : Seed)
/-- The tree over the digests of the leaves, and the digest of the block, where `test` forms the test from its challenge. -/
def front (b : Name Γ) (leaves : Fin 8192 → Seed) (test : (Fin 20 → Rows) → Test) : Code₃ Γ Front := do
  let tree ← HashTree.grow (fun l r => ora₃ (.node l r)) 13 fun p => leaves (Fin.ofNat _ p)
  let t := test (← ora₃ (.degree b tree.top))
  pure ⟨tree, t, ← ora₃ (.block b tree.top t)⟩
def Sealed.commit (x : Sealed) (b : Name Γ) : Code₃ Γ Front := do
  let leaves ← each 8192 fun p => ora₃ (.leaf b p
    (fun k r => (x.row k r).eval (pointAt p), fun j => (poly (x.mask j)).eval (pointAt p)) (x.salt p))
  front b leaves fun γ j => coeffs 83 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r)
/-- The work: the first nonce from `n` on whose bits are zero, within the given number of tries, and its positions. -/
def work (t : Start Γ) (q : Quotients) (v : Values) : ℕ → ℕ → Code₃ Γ (ℕ × Finset (Fin 8192))
  | 0, n => pure (n, ∅)
  | tries + 1, n => do let w ← ora₃ (.finish t q v n); if w.1 = 0 then pure (n, w.2) else work t q v tries (n + 1)
/-- The proof for the witness `w`. -/
def Sealed.prove (x : Sealed) (f : Front) (b : Name Γ) (s : Shown) (leaf : Opened) (w : Spot → Score) : Code₃ Γ Proof := do
  let later : Later := fun c => w c - held x.col c; let t : Start Γ := (b, s, f.digest, leaf, f.tree.top, f.test, later)
  let col (g) := poly (x.col g); let rows (r : Fin 146) := col (r.castLE (by norm_num)) + added leaf later r
  let γ ← ora₃ (.mix t)
  let q : Quotients := (fun j => coeffs 174 (maskOne X col j + (γ j).rules rows /ₘ vanish),
    fun j => coeffs 57 (maskTwo X col j + spread ((γ j).laws (Γ.row s.size) s) basis rows).divX)
  let e ← ora₃ (.points t q)
  let v : Values := (fun i g => (col (g.castLE (by norm_num))).eval (e i), fun i k u => ∑ r, e i ^ r.val * x.more u k r)
  let (nonce, places) ← work t q v (2 ^ 20) (← sample (Common.unif (Fin (2 ^ 63))))
  pure ⟨f.tree.top, f.test, later, q, v, nonce, fun p => if p ∈ places then
    some (fun k r => (x.row k (r.castLE (by norm_num))).eval (pointAt p), x.salt p, f.tree.path 13 p) else none⟩
/-- The tree of a pool over the digests of blocks and attempts. -/
def poolLeaves (B size : ℕ) (blocks : Fin B → Seed) (leaves : Fin size → Seed) (p : ℕ) : Dig :=
  if h : p < B then widen (blocks ⟨p, h⟩) else if h : p - B < size then widen (leaves ⟨p - B, h⟩) else 0
/-- What a party keeps of a pool for its proofs. -/
structure Made where
  (B : Shape) (values : ℕ → Leaf) (block : ℕ → Option (Sealed × Front)) (leaf : ℕ → Opened × B24) (tree : HashTree Dig)
/-- Commits to the values `e` of a pool of the shape `B`. -/
def commitPool (id : B32) (i : Party Γ.ρ) (B : Shape) (e : ℕ → Leaf) : Code₃ Γ Made := do
  let blocks ← each B.blocks fun b => do let x ← sample (sealing (e 0).1.κ); (x, ·) <$> x.commit (id, i, b)
  let block (b : ℕ) := if h : b < B.blocks then some (blocks ⟨b, h⟩) else none
  let leaves ← each B.size fun n => do
    let x : Opened := fun c => (e n).entries c - (block (n / B.K)).elim 0 fun y => held y.1.col c
    let salt ← sample (Common.unif B24); ((x, salt), ·) <$> ora₃ (.entries (id, i, n / B.K) (n % B.K) x salt)
  let tree ← HashTree.grow (fun l r => ora₃ (.tree l r)) (depth B) (poolLeaves B.blocks _ (fun b => (blocks b).2.digest) fun n => (leaves n).2)
  pure ⟨B, e, block, fun n => if h : n < B.size then (leaves ⟨n, h⟩).1 else 0, tree⟩
/-- Opens attempt `s.n` and proves `s` at the radius `r`, if the relation holds. -/
def Made.prove (m : Made) (id : B32) (i : Party Γ.ρ) (s : FullClaim Γ) (r : ℤ) : Code₃ Γ (Option Opening) :=
  let x := m.values s.n; let b := s.n / m.B.K
  if h : s.n < m.B.size ∧ x.Proves s r ∧ ∃ y, Solves (Γ.row s.size) s.shown (x.witness y) ∧ x.witness y (spot 2049) = r then
    (m.block b).elim (pure none) fun z => do
      let π ← z.1.prove z.2 (id, i, b) s.shown (m.leaf s.n).1 (x.witness h.2.2.choose)
      pure (some ⟨(m.leaf s.n).1, (m.leaf s.n).2, m.tree.path (depth m.B) (m.B.blocks + s.n), widen z.2.digest, m.tree.path (depth m.B) b, π⟩)
  else pure none

end Glaze.Game
