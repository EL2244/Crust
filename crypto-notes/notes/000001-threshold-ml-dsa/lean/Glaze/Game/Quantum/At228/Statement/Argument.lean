import Glaze.Game.Statement.Relation
import Glaze.Game.Statement.Argument

/-! # Glaze: the argument, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/Argument`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here.

* A block commits to 236 *columns*, each a polynomial of degree 22. Column `r < 146` carries row `r` of the witness. Eleven and four columns carry each masking
  polynomial `M₁` and `M₂` of six repetitions.
* The coefficients stand in four layers of 23 *rows* with 59 entries. Each row takes 32 random values more and is a polynomial of degree 90. These rows and
  22 masks are evaluated at 8,192 points, with one salted leaf of a tree for each point.
* Digests have 64 bytes (`Dig`) and salts have 32 (`B32`). -/
noncomputable section
namespace Glaze.Game.At228
open Common hiding Vec
open Polynomial Function Classical Matrix
open Finset hiding image
variable {Γ : Setting}

/-! ## Polynomials -/
section Joined
variable {S : Type} [CommRing S] [Algebra Score S] (e : S) (v : Fin 236 → S) (j : Fin 6)
/-- `M₁` and `M₂` of repetition `j` from their columns, as values at `e` or as polynomials in `e = X`. -/
def maskOne : S := ∑ c ∈ range 11, v (Fin.ofNat _ (146 + 11 * j + c)) * e ^ (if c < 10 then 16 * c else 160)
def maskTwo : S := ∑ c ∈ range 4, v (Fin.ofNat _ (212 + 4 * j + c)) * e ^ (if c < 3 then 16 * c else 37)
end Joined
/-- The public polynomial of row `r`. -/
def added (x : Opened) (y : Later) (r : Fin 146) : Score[X] := through fun t : Fin 23 => if h : t.val < 16 then offset x y (r, ⟨t, h⟩) else 0

/-! ## Oracles and messages -/
/-- One value for each row, and the 22 polynomials of the degree test. -/
abbrev Rows := Fin 4 → Fin 23 → Score
abbrev Test := Fin 22 → Fin 91 → Score
/-- The start of a transcript: name, statement, digest of the block, opened leaf, root, test and later entries. -/
abbrev Start (Γ : Setting) := Name Γ × Shown × Dig × Opened × Dig × Test × Later
abbrev Quotients := (Fin 6 → Fin 183 → Score) × (Fin 6 → Fin 59 → Score)
/-- The values of the columns at the seven points, and the combined random values. -/
abbrev Values := (Fin 7 → Fin 236 → Score) × (Fin 7 → Fin 4 → Fin 32 → Score)
inductive Ora₃ (Γ : Setting)
  | leaf (b : Name Γ) (p : Fin 8192) (x : Rows × (Fin 22 → Score)) (salt : B32) | node (l r : Dig) | degree (b : Name Γ) (root : Dig)
  | block (b : Name Γ) (root : Dig) (t : Test) | entries (b : Name Γ) (k : ℕ) (x : Opened) (salt : B32) | tree (l r : Dig)
  | mix (t : Start Γ) | points (t : Start Γ) (q : Quotients) | finish (t : Start Γ) (q : Quotients) (v : Values) (nonce : ℕ)
abbrev Ora₃.Ans : Ora₃ Γ → Type
  | leaf .. | node .. | block .. | entries .. => Dig | degree .. => Fin 22 → Rows | tree .. => Dig | mix _ => Fin 6 → Mix
  | points .. => Fin 7 → Score | finish .. => Fin 4096 × Finset (Fin 8192)
/-- Seven distinct points from `2²⁰` on. Twelve bits of work with 32 distinct positions. -/
def Ora₃.law : (z : Ora₃ Γ) → PMF z.Ans
  | leaf .. | node .. | block .. | entries .. => Common.unif Dig | degree .. => Common.unif (Fin 22 → Rows) | tree .. => Common.unif Dig
  | mix _ => Common.unif (Fin 6 → Mix) | points .. => given (Common.unif (Fin 7 → Score)) fun e => Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val
  | finish .. => given (Common.unif (Fin 4096 × Finset (Fin 8192))) fun x => #x.2 = 32
abbrev Code₃ (Γ : Setting) := Prog (Ora₃ Γ) Ora₃.Ans
def ora₃ (z : Ora₃ Γ) : Code₃ Γ z.Ans := call z
/-- What a position shows: the first 16 rows of each layer, the salt and the path. -/
abbrev Column := (Fin 4 → Fin 16 → Score) × B32 × List Dig
structure Proof where
  (root : Dig) (test : Test) (later : Later) (q : Quotients) (v : Values) (nonce : ℕ) (shown : Fin 8192 → Option Column)
/-- What a reply to Prove holds beside view and link. -/
structure Opening where (leaf : Opened) (salt : B32) (path : List Dig) (block : Dig) (blockPath : List Dig) (proof : Proof)
/-- A digest as a leaf of the pool's tree, and back. At 64 bytes both maps are the identity. -/
def widen (x : Dig) : Dig := fun i => if h : i.val < 64 then x ⟨i, h⟩ else 0
def narrow (x : Dig) : Dig := fun i => x (i.castLE (by norm_num))

/-! ## The verifier -/
/-- A row from its 59 entries, read in the columns of layer `k`, and its 32 further values. -/
def rowOf (k : Fin 4) (col : Fin 236 → Score) (more : Fin 32 → Score) : Score[X] :=
  through fun t : Fin 91 => if t.val < 59 then col (Fin.ofNat _ (59 * k + t)) else more (Fin.ofNat _ (t - 59))
/-- The sent values of the columns at point `i`. All columns are sent. -/
def Values.col (v : Values) (i : Fin 7) (g : Fin 236) : Score := if h : g.val < 236 then v.1 i ⟨g, h⟩ else 0
/-- The values of a leaf at position `p`. The last seven rows of each layer solve the equations of the seven points, and the masks follow from
the test. -/
def leafValues (γ : Fin 22 → Rows) (t : Test) (e : Fin 7 → Score) (v : Values) (p : Fin 8192) (top : Fin 4 → Fin 16 → Score) :
    Rows × (Fin 22 → Score) :=
  let rest (k) := (Matrix.of fun i (j : Fin 7) => e i ^ (16 + j.val))⁻¹ *ᵥ fun i =>
    (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) - ∑ r, e i ^ r.val * top k r
  let rows : Rows := fun k r => if h : r.val < 16 then top k ⟨r, h⟩ else rest k (Fin.ofNat _ (r - 16))
  (rows, fun j => (poly (t j)).eval (pointAt p) - ∑ k, ∑ r, γ j k r * rows k r)
/-- The two identities of each repetition at each point. -/
def Identities (t : Start Γ) (γ : Fin 6 → Mix) (q : Quotients) (e : Fin 7 → Score) (v : Fin 7 → Fin 236 → Score) : Prop := ∀ j i,
  let col := Values.col (v, 0) i; let rows (r : Fin 146) := col (r.castLE (by norm_num)) + (added t.2.2.2.1 t.2.2.2.2.2.2 r).eval (e i)
  let g := (γ j).laws Γ.ρ t.2.1; let c := (-g.coeff 0 - overΩ (poly (q.2 j) * X)) / 16
  vanish.eval (e i) * ((poly (q.1 j)).eval (e i) - maskOne (e i) col j) = (γ j).rules rows ∧
  (poly (q.2 j)).eval (e i) * e i + c = maskTwo (e i) col j + spread g (fun c => (basis c).eval (e i)) rows
/-- Checks a proof for the block `b` with the digest `d`. -/
def Proof.check (π : Proof) (b : Name Γ) (s : Shown) (d : Dig) (x : Opened) : Code₃ Γ Prop := do
  let d' ← ora₃ (.block b π.root π.test); let γ' ← ora₃ (.degree b π.root)
  let t : Start Γ := (b, s, d, x, π.root, π.test, π.later)
  let γ ← ora₃ (.mix t); let e ← ora₃ (.points t π.q); let w ← ora₃ (.finish t π.q π.v π.nonce)
  let roots ← each 8192 fun p => (if p ∈ w.2 then π.shown p else none).elim (pure none) fun y => do
    HashTree.climb (fun l r => ora₃ (.node l r)) 13 p (← ora₃ (.leaf b p (leafValues γ' π.test e π.v p y.1) y.2.1)) y.2.2
  pure ((∀ k, |s.2.2.1 k| ≤ 1) ∧ d' = d ∧ w.1 = 0 ∧ (∀ p ∈ w.2, roots p = some π.root) ∧ Identities t γ π.q e π.v.1)
/-- Checks an opening against the root `r` of a pool of `B` blocks (V14 and V15). -/
def Opening.check (o : Opening) (r : Root Γ) (B : ℕ) (s : Shown) : Code₃ Γ Prop := do
  let b : Name Γ := (r.1, r.2.1, s.1 / Γ.ρ.K); let climb := HashTree.climb (fun l r => ora₃ (.tree l r)) (depth Γ B)
  let x ← climb (B + s.1) (widen (← ora₃ (.entries b (s.1 % Γ.ρ.K) o.leaf o.salt))) o.path; let y ← climb b.2.2 o.block o.blockPath
  pure (s.1 < B * Γ.ρ.K ∧ x = some r.2.2 ∧ y = some r.2.2 ∧ (← o.proof.check b s (narrow o.block) o.leaf))

/-! ## The prover -/
/-- The secrets of a block. -/
structure Sealed where (col : Fin 236 → Fin 23 → Score) (more : Fin 32 → Rows) (mask : Test) (salt : Fin 8192 → B32)
/-- The committed matrix: the values of the first 146 columns on `Ω`. -/
def held (col : Fin 236 → Fin 23 → Score) (c : Spot) : Score := (poly (col (c.1.castLE (by norm_num)))).eval ((c.2.val + 1 : ℕ) : Score)
/-- The columns of an honest block hold `κ`, masks at the places of leaf and later entries, and zero at all other places. The last column of each
`M₂` starts with eleven zeros, and each `M₂` sums to zero over `Ω`. At this set `M₁` fills its columns and no column is left over, so the clauses on these two are empty. -/
def Fair (κ : Fin 128 → ℤ) (col : Fin 236 → Fin 23 → Score) : Prop :=
  (∀ c, ¬ IsLeaf c → ¬ IsLater c → held col c = if IsKey c then keyEntry κ c else 0) ∧
  (∀ j : Fin 6, (∀ r : Fin 23, (r.val < 0 → col (Fin.ofNat _ (156 + 11 * j)) r = 0) ∧ (r.val < 11 → col (Fin.ofNat _ (215 + 4 * j)) r = 0)) ∧
    overΩ (maskTwo X (fun g => poly (col g)) j) = 0) ∧ ∀ g, 236 ≤ g.val → col g = 0
def sealing (κ : Fin 128 → ℤ) : PMF Sealed := do
  pure ⟨← given (Common.unif _) (Fair κ), ← Common.unif _, ← Common.unif _, ← Common.unif _⟩
def Sealed.row (x : Sealed) (k : Fin 4) (r : Fin 23) : Score[X] := rowOf k (x.col · r) (x.more · k r)
/-- What is public of a block once it is proved: its tree, test and digest. -/
structure Front where (tree : HashTree Dig) (test : Test) (digest : Dig)
/-- The tree over the digests of the leaves, and the digest of the block, where `test` forms the test from its challenge. -/
def front (b : Name Γ) (leaves : Fin 8192 → Dig) (test : (Fin 22 → Rows) → Test) : Code₃ Γ Front := do
  let tree ← HashTree.grow (fun l r => ora₃ (.node l r)) 13 fun p => leaves (Fin.ofNat _ p)
  let t := test (← ora₃ (.degree b tree.top))
  pure ⟨tree, t, ← ora₃ (.block b tree.top t)⟩
def Sealed.commit (x : Sealed) (b : Name Γ) : Code₃ Γ Front := do
  let leaves ← each 8192 fun p => ora₃ (.leaf b p
    (fun k r => (x.row k r).eval (pointAt p), fun j => (poly (x.mask j)).eval (pointAt p)) (x.salt p))
  front b leaves fun γ j => coeffs 91 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r)
/-- The work: the first nonce from `n` on whose bits are zero, within the given number of tries, and its positions. -/
def work (t : Start Γ) (q : Quotients) (v : Values) : ℕ → ℕ → Code₃ Γ (ℕ × Finset (Fin 8192))
  | 0, n => pure (n, ∅)
  | tries + 1, n => do let w ← ora₃ (.finish t q v n); if w.1 = 0 then pure (n, w.2) else work t q v tries (n + 1)
/-- The proof for the witness `w`. -/
def Sealed.prove (x : Sealed) (f : Front) (b : Name Γ) (s : Shown) (leaf : Opened) (w : Spot → Score) : Code₃ Γ Proof := do
  let later : Later := fun c => w c - held x.col c; let t : Start Γ := (b, s, f.digest, leaf, f.tree.top, f.test, later)
  let col (g) := poly (x.col g); let rows (r : Fin 146) := col (r.castLE (by norm_num)) + added leaf later r
  let γ ← ora₃ (.mix t)
  let q : Quotients := (fun j => coeffs 183 (maskOne X col j + (γ j).rules rows /ₘ vanish),
    fun j => coeffs 59 (maskTwo X col j + spread ((γ j).laws Γ.ρ s) basis rows).divX)
  let e ← ora₃ (.points t q)
  let v : Values := (fun i g => (col (g.castLE (by norm_num))).eval (e i), fun i k u => ∑ r, e i ^ r.val * x.more u k r)
  let (nonce, places) ← work t q v (2 ^ 20) (← sample (Common.unif (Fin (2 ^ 63))))
  pure ⟨f.tree.top, f.test, later, q, v, nonce, fun p => if p ∈ places then
    some (fun k r => (x.row k (r.castLE (by norm_num))).eval (pointAt p), x.salt p, f.tree.path 13 p) else none⟩
/-- The tree of a pool over the digests of blocks and attempts. -/
def poolLeaves (B size : ℕ) (blocks : Fin B → Dig) (leaves : Fin size → Dig) (p : ℕ) : Dig :=
  if h : p < B then widen (blocks ⟨p, h⟩) else if h : p - B < size then widen (leaves ⟨p - B, h⟩) else 0
/-- What a party keeps of a pool for its proofs. -/
structure Made where
  (B : ℕ) (values : ℕ → Leaf) (block : ℕ → Option (Sealed × Front)) (leaf : ℕ → Opened × B32) (tree : HashTree Dig)
/-- Commits to the values `e` of a pool of `B` blocks. -/
def commitPool (id : B32) (i : Party Γ.ρ) (B : ℕ) (e : ℕ → Leaf) : Code₃ Γ Made := do
  let blocks ← each B fun b => do let x ← sample (sealing (e 0).1.κ); (x, ·) <$> x.commit (id, i, b)
  let block (b : ℕ) := if h : b < B then some (blocks ⟨b, h⟩) else none
  let leaves ← each (B * Γ.ρ.K) fun n => do
    let x : Opened := fun c => (e n).entries c - (block (n / Γ.ρ.K)).elim 0 fun y => held y.1.col c
    let salt ← sample (Common.unif B32); ((x, salt), ·) <$> ora₃ (.entries (id, i, n / Γ.ρ.K) (n % Γ.ρ.K) x salt)
  let tree ← HashTree.grow (fun l r => ora₃ (.tree l r)) (depth Γ B) (poolLeaves B _ (fun b => (blocks b).2.digest) fun n => (leaves n).2)
  pure ⟨B, e, block, fun n => if h : n < B * Γ.ρ.K then (leaves ⟨n, h⟩).1 else 0, tree⟩
/-- Opens attempt `s.n` and proves `s` at the radius `r`, if the relation holds. -/
def Made.prove (m : Made) (id : B32) (i : Party Γ.ρ) (s : FullClaim Γ) (r : ℤ) : Code₃ Γ (Option Opening) :=
  let x := m.values s.n; let b := s.n / Γ.ρ.K
  if h : s.n < m.B * Γ.ρ.K ∧ x.Proves s r ∧ ∃ y, Solves Γ.ρ s.shown (x.witness y) ∧ x.witness y (spot 2049) = r then
    (m.block b).elim (pure none) fun z => do
      let π ← z.1.prove z.2 (id, i, b) s.shown (m.leaf s.n).1 (x.witness h.2.2.choose)
      pure (some ⟨(m.leaf s.n).1, (m.leaf s.n).2, m.tree.path (depth Γ m.B) (m.B + s.n), widen z.2.digest, m.tree.path (depth Γ m.B) b, π⟩)
  else pure none

end Glaze.Game.At228
