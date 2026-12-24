import Ml87.Glaze.Centred.Game.Statement.Extract
import Ml87.Glaze.Common.Tools.Law
-- A copy of `Glaze.Centred.Game.Proof.Argument.Plan` at the constants of ML-DSA-87.
/-! # The parts of the proof of lemma P -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type}

/-- The oracles that give challenges. -/
def IsChallenge : Ora₃ Γ → Prop | .degree .. | .mix _ | .points .. | .finish .. => True | _ => False
/-- The table of digests, and whether a write met a value: at a salted leaf before any top was met, or at the top of a pool's tree. -/
structure Book (Γ : Setting) where (table : Table₃ Γ := fun _ => none) (overLeaf : Prop := False) (overTop : Prop := False)
/-- Answers reads of digests and all writes from the table, and passes reads of challenges on. -/
def booking : (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → Book Γ → Code₃ Γ (Two Ora₃.Ans (fun _ => Unit) y × Book Γ)
  | .inl z, s => if IsChallenge z then (·, s) <$> ora₃ z else
      (s.table z).elim ((fun v => (v, { s with table := update s.table z (some v) })) <$> sample z.law) fun v => pure (v, s)
  | .inr z, s => pure ((), ⟨update s.table z.1 (some z.2), s.overLeaf ∨ (¬ s.overTop ∧ ¬ z.1 matches .tree .. ∧ s.table z.1 ≠ none),
      s.overTop ∨ (z.1 matches .tree .. ∧ s.table z.1 ≠ none)⟩)
def book (p : Pen Γ α) (s : Book Γ) : Code₃ Γ (α × Book Γ) := p.serve booking s
/-- The chance of an event on the result and the last state, for a world with reads `read` and uses `run`. -/
def chance {σ : Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) (read : (z : Ora₃ Γ) → σ → Code₃ Γ (z.Ans × σ))
    (run : Noted Γ → (x : Use Γ) → σ → Code₃ Γ (x.Ans × σ)) (s : σ) (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop) (E : Prop → σ → Prop) : ℝ :=
  (Env.random Ora₃.law).Pr ((fun r => E r.1 r.2.2) <$> D.serve (serving C cap read run) ({}, s))
/-- The test of the honest prover. -/
def Able (B : Shape) (x : Leaf) (s : FullClaim Γ) (r : ℤ) : Prop :=
  s.n < B.size ∧ x.Proves s r ∧ ∃ y, Solves (Γ.row s.size) s.shown (x.witness y) ∧ x.witness y (spot 2049) = r

/-- A pool keeps its shape. -/
theorem size_after {n : Noted Γ} {C cap x} (a : n.Allows C cap x) {id B} (h : n.size id = some B) : (n.after x).size id = some B := by
  have keep {id' B'} (k : ∀ B'' ∈ n.size id', B'' = B') : update n.size id' (some B') id = some B := by
    by_cases e : id = id'
    · subst e; rw [update_self, k B h]
    · rw [update_of_ne e, h]
  cases x
  exacts [keep a.2.2.2.2.2.2.1, keep a.2.2, h, h]

/-! ## World one: salted leaves open late -/
structure Half where (B : Shape) (values : ℕ → Leaf) (block : ℕ → Option (Sealed × (Fin 8192 → Seed) × Front)) (leaf : ℕ → Seed) (tree : HashTree Dig)
def halfPool (id : B32) (i : Party Γ.ρ) (B : Shape) (e : ℕ → Leaf) : Pen Γ Half := do
  let blocks ← each B.blocks fun b => do
    let x ← sample (sealing (e 0).1.κ); let ds ← sample (Common.unif (Fin 8192 → Seed))
    (x, ds, ·) <$> reading (front (id, i, b) ds fun γ j => coeffs 83 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r))
  let leaves ← sample (Common.unif (Fin B.size → Seed))
  let tree ← reading (HashTree.grow (fun l r => ora₃ (.tree l r)) (depth B) (poolLeaves B.blocks _ (fun b => (blocks b).2.2.digest) leaves))
  pure ⟨B, e, fun b => if h : b < B.blocks then some (blocks ⟨b, h⟩) else none, fun n => if h : n < B.size then leaves ⟨n, h⟩ else 0, tree⟩
/-- The honest opening for the witness `w` with the leaf entries `x`, where salts are drawn and leaves written as they open. -/
def halfOpen (K : ℕ) (z : Sealed) (ds : Fin 8192 → Seed) (f : Front) (d : Seed) (b : Name Γ) (s : Shown) (x : Opened) (w : Spot → Score) :
    Pen Γ (Opened × B24 × Proof) := do
  let leaf : Opened := fun c => x c - held z.col c
  let salt ← sample (Common.unif B24); writing (.entries b (s.1 % K) leaf salt) d
  let π ← reading (z.prove f b s leaf w)
  let shown ← each 8192 fun p => (π.shown p).elim (pure none) fun y => do
    let salt ← sample (Common.unif B24)
    writing (.leaf b p (fun k r => (z.row k r).eval (pointAt p), fun j => (poly (z.mask j)).eval (pointAt p)) salt) (ds p)
    pure (some (y.1, salt, y.2.2))
  pure (leaf, salt, { π with shown })
def Half.prove (m : Half) (id : B32) (i : Party Γ.ρ) (s : FullClaim Γ) (r : ℤ) : Pen Γ (Option Opening) :=
  let x := m.values s.n; let b := s.n / m.B.K
  if h : Able m.B x s r then (m.block b).elim (pure none) fun z => do
      let o ← halfOpen m.B.K z.1 z.2.1 z.2.2 (m.leaf s.n) (id, i, b) s.shown x.entries (x.witness h.2.2.choose)
      pure (some ⟨o.1, o.2.1, m.tree.path (depth m.B) (m.B.blocks + s.n), widen z.2.2.digest, m.tree.path (depth m.B) b, o.2.2⟩)
  else pure none
abbrev One (Γ : Setting) := Book Γ × (B32 × Party Γ.ρ → Option Half)
def readOne {σ : Type} (z : Ora₃ Γ) (s : Book Γ × σ) : Code₃ Γ (z.Ans × Book Γ × σ) := (fun r => (r.1, r.2, s.2)) <$> book (reading (ora₃ z)) s.1
def runOne (n : Noted Γ) : (x : Use Γ) → One Γ → Code₃ Γ (x.Ans × One Γ)
  | .commit id i B e, s => (fun r => (r.1.tree.top, r.2, update s.2 (id, i) (some r.1))) <$> book (halfPool id i B e) s.1
  | .accept .., s => pure ((), s)
  | .prove id i c r, s => (s.2 (id, i)).elim (pure (none, s)) fun m => (fun y => (y.1, y.2, s.2)) <$> book (m.prove id i c r) s.1
  | .verify r c o, s => (fun y => (decide y.1, y.2, s.2)) <$> book (reading (o.check r ((n.size r.1).getD 0) c.shown)) s.1

/-! ## World two: simulated openings, true checks, and the board as a ghost -/
structure Ghost (Γ : Setting) where
  (faked : B32 × Party Γ.ρ → Option (Faked × (ℕ → Leaf)) := fun _ => none) (found : Root Γ → Option (ℕ → Option Leaf) := fun _ => none)
  (board : Ideal Γ := {})
  /-- The board would have answered in another way. -/
  (differs : Prop := False)
abbrev Two' (Γ : Setting) := Book Γ × Ghost Γ
def runTwo (C : Finset (Party Γ.ρ)) (n : Noted Γ) : (x : Use Γ) → Two' Γ → Code₃ Γ (x.Ans × Two' Γ) :=
  let board (c) (x : Ask₂ Γ) (z : Ideal Γ) : Code₃ Γ (x.Ans × Ideal Γ) := sample (ideal₂ (· ∈ C) c x z)
  fun
  | .commit id i B e, (s, g) => do
    let (root, z) ← board (some i) (.commit id fun m => if m < B.size then some (e m) else none) g.board
    let (m, s) ← book (fakePool (id, i, root) B) s
    pure (root, s, { g with faked := update g.faked (id, i) (some (m, e)), board := z })
  | .accept r B, (s, g) => do
    let e ← (g.found r).elim (s.table.extract r B) pure
    pure ((), s, { g with found := update g.found r (some e), board := (← board none (.bind r e) g.board).2 })
  | .prove id i c r, (s, g) => (g.faked (id, i)).elim (pure (none, s, g)) fun (m, e) => do
    let (ok, z) ← board (some i) (.prove (id, i, m.tree.top) c r) g.board
    let (o, s) ← if Able m.B (e c.n) c r then book (m.prove id i c.shown) s else pure (none, s)
    pure (o, s, { g with board := z, differs := g.differs ∨ ¬ (ok ↔ Able m.B (e c.n) c r) })
  | .verify r c o, (s, g) => do
    let (ok, s) ← book (reading (o.check r ((n.size r.1).getD 0) c.shown)) s
    if ok then
      let (_, z) ← board none (.prove r c (radiusFor ((g.found r).getD fun _ => none) c)) g.board
      let (held, z) ← board none (.verify r c) z
      pure (true, s, { g with board := z, differs := g.differs ∨ ¬ held })
    else pure (false, s, g)

/-! ## The hops -/
/-- A claim for all environments within the counts, where `Q` counts all calls. -/
def ForAll (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_cap _Q : ℕ) (_ : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop), Prop) : Prop :=
  ∀ Γ C cap q m D, Γ.ρ ∈ rows → Law.Calls Sum.isLeft D q → Law.Calls Sum.isRight D m → claim Γ C cap (argumentCalls q m cap) D
variable (C : Finset (Party Γ.ρ)) (cap : ℕ) (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop)
def zero : ℝ := chance C cap (fun z s => (·, s) <$> ora₃ z) arguing (fun _ => none) D fun a _ => a
def one (E : Prop → One Γ → Prop) : ℝ := chance C cap readOne runOne ({}, fun _ => none) D E
def two (E : Prop → Two' Γ → Prop) : ℝ := chance C cap readOne (runTwo C) ({}, {}) D E
def three : ℝ := (Env.random (R := Nothing) fun e => e.elim).Pr (Prod.fst <$> D.serve
  (serving C cap (fun z s => (fun r => (r.1, r.2, s.2)) <$> s.1.pen (reading (ora₃ z))) (boarding C)) ({}, {}, {}))
/-- **Part A.** A salt is guessed with chance `2⁻¹⁹²` a call. -/
def Salts : Prop := ForAll fun _ C cap Q D => zero C cap D ≤ one C cap D (fun a s => a ∧ ¬ s.1.overLeaf) + Q / 2 ^ 192
/-- **Part B.** Openings are simulated, and the root is written. -/
def Hides : Prop := ForAll fun _ C cap _ D => one C cap D (fun a s => a ∧ ¬ s.1.overLeaf) ≤
  two C cap D (fun a s => a ∧ ¬ s.1.overLeaf ∧ ¬ s.1.overTop) + two C cap D fun _ s => s.1.overTop ∧ ¬ s.1.overLeaf
/-- **Part C.** The board answers as the ghost does. -/
def Boards : Prop := ForAll fun _ C cap _ D => two C cap D (fun a s => a ∧ ¬ s.2.differs) ≤ three C cap D
/-- **Part D.** The board rarely differs, and the top of a tree is rarely met. -/
def Agrees : Prop := ForAll fun Γ C cap Q D => Γ.Δ.OnRows →
  two C cap D (fun _ s => (s.2.differs ∨ s.1.overTop) ∧ ¬ s.1.overLeaf) ≤ Q / 2 ^ 198 + 2 * Q ^ 2 / 2 ^ 384

/-! ## Facts of algebra -/
/-- The points of the coset are distinct, and none is among `1, …, 83`. -/
def Coset : Prop := Injective pointAt ∧ ∀ p, ∀ t < 83, pointAt p ≠ ((t + 1 : ℕ) : Score)
/-- The values `a` fit a polynomial of degree 82 on the positions `G`. -/
def Fits (G : Finset (Fin 8192)) (a : Fin 8192 → Score) : Prop := ∃ f : Score[X], f.degree ≤ 82 ∧ ∀ p ∈ G, f.eval (pointAt p) = a p
/-- The challenge of the degree test hides a row that fits no polynomial. -/
def HidesRow (A : Finset (Fin 8192)) (x : Fin 8192 → Rows × (Fin 20 → Score)) (γ : Fin 20 → Rows) : Prop :=
  ∃ G ⊆ A, #G = 84 ∧ (∃ k r, ¬ Fits G fun p => (x p).1 k r) ∧ ∀ j, Fits G fun p => (x p).2 j + ∑ k, ∑ r, γ j k r * (x p).1 k r
/-- **The degree test.** -/
def DegreeTest : Prop := ∀ A x, mean (Common.unif _) (fun γ => ind (HidesRow A x γ)) ≤ 2⁻¹ ^ 206 ∧
  ∀ γ, ¬ HidesRow A x γ → ∀ G ⊆ A, (∀ j, Fits G fun p => (x p).2 j + ∑ k, ∑ r, γ j k r * (x p).1 k r) → ∀ k r, Fits G fun p => (x p).1 k r
/-- The gaps of the two identities of repetition `j` as polynomials, for the columns `col`. -/
def gaps (t : Start Γ) (col : Fin 224 → Fin 22 → Score) (γ : Mix) (j : Fin 5) (q₁ : Fin 174 → Score) (q₂ : Fin 57 → Score) : Score[X] × Score[X] :=
  let P (g) := poly (col g); let rows (r : Fin 146) := P (r.castLE (by norm_num)) + added t.2.2.2.1 t.2.2.2.2.2.2 r
  let g := γ.laws (Γ.row (Shown.size t.2.1)) t.2.1
  (vanish * (poly q₁ - maskOne X P j) - γ.rules rows,
    poly q₂ * X + Polynomial.C ((-g.coeff 0 - overΩ (poly q₂ * X)) / 16) - maskTwo X P j - spread g basis rows)
/-- **The combinations.** For a witness that breaks a constraint, all ten gaps can vanish only with chance `P⁻⁵`. -/
def Mixes : Prop := ∀ (Γ : Setting) (t : Start Γ) col, ¬ Solves (Γ.row (Shown.size t.2.1)) t.2.1 (fun c => held col c + offset t.2.2.2.1 t.2.2.2.2.2.2 c) →
  mean (Common.unif (Fin 5 → Mix)) (fun γ => ind (∀ j, ∃ q₁ q₂, gaps t col (γ j) j q₁ q₂ = 0)) ≤ 2⁻¹ ^ 219
/-- **The points.** Gaps have degree 189 at most, true values turn the identities into values of the gaps, and six points rarely miss a gap. -/
def Points : Prop := ∀ (Γ : Setting) (t : Start Γ) col (γ : Fin 5 → Mix) (q : Quotients),
  (∀ e, Identities t γ q e (fun i g => (poly (col (g.castLE (by norm_num)))).eval (e i)) ↔
    ∀ j i, (gaps t col (γ j) j (q.1 j) (q.2 j)).1.eval (e i) = 0 ∧ (gaps t col (γ j) j (q.1 j) (q.2 j)).2.eval (e i) = 0) ∧
  ((∃ j, gaps t col (γ j) j (q.1 j) (q.2 j) ≠ 0) → mean (Ora₃.points t q).law (fun e =>
    ind (Identities t γ q e fun i g => (poly (col (g.castLE (by norm_num)))).eval (e i))) ≤ 2⁻¹ ^ 217)
/-- The positions at which the verifier's values of the rows can be those of the polynomials `R`. -/
def agreeing (R : Fin 4 → Fin 22 → Score[X]) (e : Fin 6 → Score) (v : Values) : Finset (Fin 8192) :=
  {p | ∀ i k, (rowOf k (v.col i) (v.2 i k)).eval (pointAt p) = ∑ r, e i ^ r.val * (R k r).eval (pointAt p)}
/-- **The positions.** The verifier's rows meet the sent combinations. False values agree with the true rows at 82 positions at most, and
the work with 27 positions rarely falls into such a set or onto a given set. -/
def Places : Prop :=
  (∀ γ t e v p top (R : Fin 4 → Fin 22 → Score[X]), Injective e → (∀ i, e i ≠ 0) →
    (∀ k r, (leafValues γ t e v p top).1 k r = (R k r).eval (pointAt p)) → p ∈ agreeing R e v) ∧
  (∀ (R : Fin 4 → Fin 22 → Score[X]) e v, (∀ k r, (R k r).degree ≤ 82) → 83 ≤ #(agreeing R e v) → ∀ i (g : Fin 221),
    v.1 i g = (poly fun r => (R (Fin.ofNat _ (g / 56)) r).eval ((g.val % 56 + 1 : ℕ) : Score)).eval (e i)) ∧
  ∀ (Γ : Setting) (t : Start Γ) q v n,
    (∀ G : Finset (Fin 8192), #G ≤ 82 → mean (Ora₃.finish t q v n).law (fun w => ind (w.1 = 0 ∧ w.2 ⊆ G)) ≤ .ofReal (2 ^ (-198.1 : ℝ))) ∧
    ∀ G, mean (Ora₃.finish t q v n).law (fun w => ind (w.1 = 0 ∧ w.2 = G)) ≤ 2⁻¹ ^ 269
/-- The simulated opening of one block, as `Faked.prove` makes it. -/
def fakeOpen (K : ℕ) (ds : Fin 8192 → Seed) (f : Front) (d : Seed) (b : Name Γ) (s : Shown) : Pen Γ (Opened × B24 × Proof) :=
  (fun o => o.elim (0, 0, ⟨0, 0, 0, 0, 0, 0, fun _ => none⟩) fun o => (o.leaf, o.salt, o.proof)) <$>
    Faked.prove ⟨⟨0, K⟩, fun _ => some (ds, f), fun _ => d, .leaf 0⟩ b.1 b.2.1 s
/-- **Zero knowledge of one block.** Fix the oracles that give challenges, a tree, its test and a witness that meets the constraints. Draw the
columns and further values late, and let the masks follow from the test. Then the honest opening with its writes has the distribution
of the simulated one, for each table. -/
def Blind : Prop := ∀ (Γ : Setting) (g : (z : Ora₃ Γ) → z.Ans) (K : ℕ) (ds : Fin 8192 → Seed) (f : Front) (d : Seed) (b : Name Γ) (s : Shown)
  (x : Leaf) (y : Later) (k : Book Γ), (∀ z, g z ∈ z.law.support) → b.2.2 = s.1 / K → Solves (Γ.row s.size) s (x.witness y) →
  ((sealing x.1.κ).bind fun z => let γ := g (.degree b f.tree.top)
    let z' : Sealed := { z with mask := fun j => coeffs 83 (poly (f.test j) - ∑ k, ∑ r, γ j k r • z.row k r) }
    fixed g (book (halfOpen K z' ds f d b s x.entries (x.witness y)) k)) = fixed g (book (fakeOpen K ds f d b s) k)

end Glaze.Game.Argument
