import Glaze.Game.Proof.Argument.Plan
import Common.Tools.OracleTable
/-! # World two over single draws

The simulator of world two is written over six kinds of calls. The host of these calls keeps the table of digests, the table of challenges,
the strings that have shown so far, the honest proofs, and a flag for an unlucky draw. -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type}

/-! ## The calls and the programs over them -/
abbrev More := Fin 6 → Fin 4 → Fin 27 → Score
/-- Read an oracle, write a salted leaf, draw the digest of a salted leaf, draw and write the top of a pool's tree, read the values behind a root, and
do the work of an honest proof. -/
inductive Low (Γ : Setting)
  | read (z : Ora₃ Γ) | write (z : Ora₃ Γ) (v : z.Ans) | fresh | top (l r : Dig) | look (r : Root Γ) (B : ℕ)
  | toil (t : Start Γ) (q : Quotients) (v : Fin 6 → Fin 221 → Score)
abbrev Low.Ans : Low Γ → Type
  | read z => z.Ans | write .. => Unit | fresh => Seed | top .. => Dig | look .. => ℕ → Option Leaf
  | toil .. => More × ℕ × Finset (Fin 8192)
abbrev Work (Γ : Setting) := Prog (Low Γ) Low.Ans
def low (x : Low Γ) : Work Γ x.Ans := call x
def reads (p : Code₃ Γ α) : Work Γ α := p.via fun z => low (.read z)
/-- One block of an honest pool. -/
def lowBlock (b : Name Γ) : Work Γ ((Fin 8192 → Seed) × Front) := do
  let x ← each 8192 fun _ => low .fresh; let t ← sample (Common.unif Test)
  (x, ·) <$> reads (front b x fun _ => t)
/-- An honest pool, whose root is drawn last. -/
def lowPool (id : B32) (i : Party Γ.ρ) (B : ℕ) : Work Γ Faked := do
  let blocks ← each B fun b => lowBlock (id, i, b)
  let leaves ← each (B * Γ.ρ.K) fun _ => low .fresh
  let all := poolLeaves B _ (fun b => (blocks b).2.digest) leaves; let d := depth Γ B - 1
  let grow (x) := reads (HashTree.grow (fun l r => ora₃ (.tree l r)) d x)
  let left ← grow all; let right ← grow fun p => all (2 ^ d + p)
  let root ← low (.top left.top right.top)
  pure ⟨B, fun b => if h : b < B then some (blocks ⟨b, h⟩) else none, fun n => if h : n < B * Γ.ρ.K then leaves ⟨n, h⟩ else 0,
    .fork root left right⟩
/-- An honest opening. -/
def lowProve (m : Faked) (id : B32) (i : Party Γ.ρ) (s : Shown) : Work Γ (Option Opening) :=
  let b : Name Γ := (id, i, s.1 / Γ.ρ.K)
  (m.block b.2.2).elim (pure none) fun (leaves, f) => do
    let (x, salt) ← sample (Common.unif (Opened × B24)); low (.write (.entries b (s.1 % Γ.ρ.K) x salt) (m.leaf s.1))
    let later ← sample (Common.unif Later); let t : Start Γ := (b, s, f.digest, x, f.tree.top, f.test, later)
    let γ ← low (.read (.mix t)); let q ← sample (Common.unif Quotients); let e ← low (.read (.points t q))
    let v ← sample (given (Common.unif _) (Identities t γ q e))
    let (more, nonce, places) ← low (.toil t q v)
    let γ' ← low (.read (.degree b f.tree.top))
    let shown ← each 8192 fun p => if p ∈ places then do
        let (top, salt) ← sample (Common.unif ((Fin 4 → Fin 16 → Score) × B24))
        low (.write (.leaf b p (leafValues γ' f.test e (v, more) p top) salt) (leaves p)); pure (some (top, salt, f.tree.path 13 p))
      else pure none
    pure (some ⟨x, salt, m.tree.path (depth Γ m.B) (m.B + s.1), widen f.digest, m.tree.path (depth Γ m.B) b.2.2,
      f.tree.top, f.test, later, q, (v, more), nonce, shown⟩)
/-- The steps of the board as functions. -/
def binds (z : Ideal Γ) (r : Root Γ) (c : Option (Party Γ.ρ)) (e : ℕ → Option Leaf) : Ideal Γ :=
  { z with bound := update z.bound r ((z.bound r).or (some (some (c, e)))) }
def Takes (C : Finset (Party Γ.ρ)) (z : Ideal Γ) (c : Option (Party Γ.ρ)) (r : Root Γ) (s : FullClaim Γ) (radius : ℤ) : Prop :=
  ∃ e, z.bound r = some (some (c, e)) ∧ ((∃ x ∈ e s.n, x.Proves s radius) ∨ c = none ∧ ¬ r.2.1 ∈ C)
def notes (C : Finset (Party Γ.ρ)) (z : Ideal Γ) (c : Option (Party Γ.ρ)) (r : Root Γ) (s : FullClaim Γ) (radius : ℤ) : Ideal Γ :=
  if Takes C z c r s radius then { z with proved := update z.proved (r, s.shown) (some radius) } else z
/-- The values that an honest root binds. -/
def upTo (N : ℕ) (e : ℕ → Leaf) (n : ℕ) : Option Leaf := if n < N then some (e n) else none
def readLow (z : Ora₃ Γ) (g : Ghost Γ) : Work Γ (z.Ans × Ghost Γ) := (·, g) <$> low (.read z)
/-- The uses of world two. -/
def runLow (C : Finset (Party Γ.ρ)) (n : Noted Γ) : (x : Use Γ) → Ghost Γ → Work Γ (x.Ans × Ghost Γ)
  | .commit id i B e, g => (fun m => (m.tree.top, { g with
      faked := update g.faked (id, i) (some (m, e)), board := binds g.board (id, i, m.tree.top) (some i) (upTo (B * Γ.ρ.K) e) })) <$>
      lowPool id i B
  | .accept r B, g => (fun e => ((), { g with found := update g.found r (some e), board := binds g.board r none e })) <$>
      (g.found r).elim (low (.look r B)) pure
  | .prove id i c r, g => (g.faked (id, i)).elim (pure (none, g)) fun (m, e) =>
    (·, { g with
      board := notes C g.board (some i) (id, i, m.tree.top) c r
      differs := g.differs ∨ ¬ (Takes C g.board (some i) (id, i, m.tree.top) c r ↔ Able m.B (e c.n) c r) }) <$>
      if Able m.B (e c.n) c r then lowProve m id i c.shown else pure none
  | .verify r c o, g => (fun ok => if ok then
        let z := notes C g.board none r c (radiusFor ((g.found r).getD fun _ => none) c)
        (true, { g with board := z, differs := g.differs ∨ z.proved (r, c.shown) = none })
      else (false, g)) <$> reads (o.check r ((n.size r.1).getD 0) c.shown)
/-- The whole game over these calls. -/
def played (C : Finset (Party Γ.ρ)) (cap : ℕ) (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop) : Work Γ (Prop × Noted Γ × Ghost Γ) :=
  D.serve (serving C cap readLow (runLow C)) ({}, {})

/-! ## What a table gives for a block -/
/-- The values in the leaf at position `p` below a root, if the leaf has a preimage. -/
def leafAt (T : Table₃ Γ) (b : Name Γ) (root : Seed) (p : Fin 8192) : Option (Rows × (Fin 20 → Score)) := do
  let x ← HashTree.walk (fun x => anyOf fun z => T (.node z.1 z.2) = some x) 13 p root
  (·.1) <$> anyOf fun v : (Rows × (Fin 20 → Score)) × B24 => T (.leaf b p v.1 v.2) = some x
abbrev Polys := Fin 4 → Fin 22 → Score[X]
/-- The polynomials of the rows, and the columns that they hold. -/
def rowsOf (T : Table₃ Γ) (b : Name Γ) (y : Seed × Test) (γ : Fin 20 → Rows) : Option Polys :=
  anyOf fun R => 83 ≤ #{p | T.passing b y γ p ≠ none} ∧ (∀ k r, (R k r).degree ≤ 82) ∧
    ∀ p, ∀ v ∈ T.passing b y γ p, ∀ k r, (R k r).eval (pointAt p) = v k r
def colsOf (R : Polys) (g : Fin 224) (r : Fin 22) : Score := (R (Fin.ofNat _ (g / 56)) r).eval ((g.val % 56 + 1 : ℕ) : Score)

/-! ## The host -/
structure Lab (Γ : Setting) where
  (book : Book Γ := {}) (chal : Table₃ Γ := fun _ => none) (known : Finset Seed := {0})
  /-- The statement and the positions of each honest proof. -/
  (done : Name Γ → Option (Shown × Finset (Fin 8192)) := fun _ => none) (bad : Prop := False)
/-- The first 48 bytes of a digest. -/
def key : (z : Ora₃ Γ) → z.Ans → Seed
  | .leaf .., v | .node .., v | .block .., v | .entries .., v => v
  | .tree .., v => narrow v
  | _, _ => 0
/-- The strings that a call holds as children of a node or as the root of a degree test. -/
def holds : Ora₃ Γ → Finset Seed | .node l r => {l, r} | .tree l r => {narrow l, narrow r} | .degree _ root => {root} | _ => ∅
/-- The call that gives the challenge of the degree test for a transcript. -/
def tested (t : Start Γ) : Ora₃ Γ := .degree t.1 t.2.2.2.2.1
namespace Lab
variable (s : Lab Γ)
def full : Table₃ Γ := fun z => if IsChallenge z then s.chal z else s.book.table z
/-- The polynomials behind a transcript. -/
def rows (t : Start Γ) : Option Polys := (s.chal (tested t)).bind (rowsOf s.book.table t.1 (t.2.2.2.2.1, t.2.2.2.2.2.1))
/-- The positions that a proof with the values `v` can show. -/
def spots (t : Start Γ) (e : Fin 6 → Score) (v : Values) : Finset (Fin 8192) :=
  (s.rows t).elim (univ.filter fun p => ∃ γ ∈ s.chal (tested t), s.book.table.passing t.1 (t.2.2.2.2.1, t.2.2.2.2.2.1) γ p ≠ none)
    fun R => agreeing R e v
/-- A challenge that helps a false proof. -/
def Unlucky : (z : Ora₃ Γ) → z.Ans → Prop
  | .degree b root, γ => HidesRow {p | leafAt s.book.table b root p ≠ none} (fun p => (leafAt s.book.table b root p).getD 0) γ
  | .mix t, γ => ∃ R ∈ s.rows t, ¬ Solves Γ.ρ t.2.1 (fun c => held (colsOf R) c + offset t.2.2.2.1 t.2.2.2.2.2.2 c) ∧
      ∀ j, ∃ q₁ q₂, gaps t (colsOf R) (γ j) j q₁ q₂ = 0
  | .points t q, e => ∃ R ∈ s.rows t, ∃ γ ∈ s.chal (.mix t), (∃ j, gaps t (colsOf R) (γ j) j (q.1 j) (q.2 j) ≠ 0) ∧
      Identities t γ q e fun i g => (poly (colsOf R (g.castLE (by norm_num)))).eval (e i)
  | .finish t q v _, w => ∃ e ∈ s.chal (.points t q), #(s.spots t e v) ≤ 82 ∧ w.1 = 0 ∧ w.2 ⊆ s.spots t e v
  | _, _ => False
/-- A challenge that gives the positions of an honest proof. -/
def Meets : (z : Ora₃ Γ) → z.Ans → Prop
  | .finish t .., w => ∃ x ∈ s.done t.1, w.1 = 0 ∧ w.2 = x.2
  | _, _ => False
/-- An earlier call under the name `b` gave the positions `P`. -/
def Clash (b : Name Γ) (P : Finset (Fin 8192)) : Prop :=
  P ≠ ∅ ∧ ∃ t q v n, ∃ w ∈ s.chal (.finish t q v n), t.1 = b ∧ w.1 = 0 ∧ w.2 = P
/-- Enters a new value of an oracle. -/
def put (z : Ora₃ Γ) (v : z.Ans) : Lab Γ :=
  if IsChallenge z then
    { s with chal := update s.chal z (some v), known := s.known ∪ holds z, bad := s.bad ∨ s.Unlucky z v ∨ s.Meets z v }
  else { s with
    book := { s.book with table := update s.book.table z (some v) }, known := insert (key z v) (s.known ∪ holds z)
    bad := s.bad ∨ key z v ∈ s.known ∪ holds z }
end Lab
/-- One read of an oracle. -/
def prim (z : Ora₃ Γ) (s : Lab Γ) : PMF (z.Ans × Lab Γ) := (s.full z).elim (z.law.map fun v => (v, s.put z v)) fun v => .pure (v, s)
/-- A read draws the challenges before it in its transcript first. -/
def early : (z : Ora₃ Γ) → Code₃ Γ z.Ans
  | .block b root t => do let _ ← ora₃ (.degree b root); ora₃ (.block b root t)
  | .mix t => do let _ ← ora₃ (tested t); ora₃ (.mix t)
  | .points t q => do let _ ← ora₃ (tested t); let _ ← ora₃ (.mix t); ora₃ (.points t q)
  | .finish t q v n => do let _ ← ora₃ (tested t); let _ ← ora₃ (.mix t); let _ ← ora₃ (.points t q); ora₃ (.finish t q v n)
  | z => ora₃ z
/-- The last values of an honest transcript and the work. -/
def labour (t : Start Γ) (q : Quotients) (v : Fin 6 → Fin 221 → Score) : Code₃ Γ (More × ℕ × Finset (Fin 8192)) := do
  let more ← sample (Common.unif More); (more, ·) <$> work t q (v, more) (2 ^ 20) (← sample (Common.unif (Fin (2 ^ 63))))
/-- The book after a write. -/
def Book.write (k : Book Γ) (z : Ora₃ Γ) (v : z.Ans) : Book Γ := match booking (.inr ⟨z, v⟩) k with | .ret r => r.2 | _ => k
theorem booking_write (k : Book Γ) (z : Ora₃ Γ) (v : z.Ans) : booking (.inr ⟨z, v⟩) k = pure ((), k.write z v) := rfl
@[simp] theorem Book.write_table (k : Book Γ) (z : Ora₃ Γ) (v : z.Ans) : (k.write z v).table = update k.table z (some v) := rfl
theorem Book.write_overTop (k : Book Γ) (z : Ora₃ Γ) (v : z.Ans) :
    (k.write z v).overTop ↔ k.overTop ∨ (∃ l r, z = .tree l r) ∧ k.table z ≠ none := by
  cases z <;> simp [Book.write, booking, Pure.pure]
def lab : (x : Low Γ) → Lab Γ → PMF (x.Ans × Lab Γ)
  | .read z, s => lawWith prim (early z) s
  | .write z v, s => .pure ((), { s with book := s.book.write z v, known := insert (key z v) (s.known ∪ holds z) })
  | .fresh, s => (Common.unif Seed).map fun u => (u, { s with known := insert u s.known, bad := s.bad ∨ u ∈ s.known })
  | .top l r, s => (Common.unif Dig).map fun x => (x, { s with
      book := s.book.write (.tree l r) x, known := insert (narrow x) (s.known ∪ {narrow l, narrow r})
      bad := s.bad ∨ narrow x ∈ s.known ∪ {narrow l, narrow r} })
  | .look r B, s => (lawWith (ro Ora₃.law) (s.book.table.extract r B) s.chal).map fun y =>
      (y.1, { s with chal := y.2, known := insert (narrow r.2.2) s.known })
  | .toil t q v, s => (lawWith (ro Ora₃.law) (labour t q v) s.chal).map fun r => (r.1, { s with
      chal := r.2, done := update s.done t.1 (some (t.2.1, r.1.2.2)), bad := s.bad ∨ s.done t.1 = none ∧ s.Clash t.1 r.1.2.2 })

/-! ## The four parts -/
/-- The game over single draws has the events of world two. -/
def Mirrors : Prop := ∀ (Γ : Setting) C cap (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop),
  two C cap D (fun _ s => s.2.differs ∨ s.1.overTop) =
    (mean (lawWith lab (played C cap D) {}) fun r => ind (r.1.2.2.differs ∨ r.2.book.overTop)).toReal
/-- On each path whose answers meet `ok` the program makes at most `n` calls. -/
def Costs {Q : Type} {R : Q → Type} (ok : (x : Q) → R x → Prop) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Costs ok (k b) n
  | .ask x k, n => 1 ≤ n ∧ ∀ r, ok x r → Costs ok (k r) (n - 1)
/-- An answer holds at most 27 positions. -/
def Few : (z : Ora₃ Γ) → z.Ans → Prop | .finish .., w => #w.2 ≤ 27 | _, _ => True
def Lawful : (x : Low Γ) → x.Ans → Prop | .read z, w => Few z w | .toil .., r => #r.2.2 ≤ 27 | _, _ => True
/-- The number of calls. -/
def Counted : Prop := ForAll fun _ C cap Q D => Costs Lawful (played C cap D) Q
/-- An unlucky draw is rare. -/
def Rare : Prop := ∀ (Γ : Setting) (α : Type) (p : Work Γ α) (n : ℕ), Costs Lawful p n →
  (mean (lawWith lab p {}) fun r => ind r.2.bad).toReal ≤ n / 2 ^ 198 + 2 * n ^ 2 / 2 ^ 384
/-- With no unlucky draw the board agrees, and the top of each tree is new. -/
def Steady : Prop := ∀ (Γ : Setting) C cap (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop), Γ.ρ ∈ rows →
  ∀ r ∈ (lawWith lab (played C cap D) {}).support, ¬ r.2.bad → ¬ r.1.2.2.differs ∧ ¬ r.2.book.overTop

theorem agrees_of_parts (hM : Mirrors) (hN : Counted) (hR : Rare) (hS : Steady) : Agrees := by
  intro Γ C cap q m D row hq hm
  refine le_trans (Env.pr_mono_map _ _ fun r _ h => h.1) ?_
  refine le_trans (hM Γ C cap D).le (le_trans ?_ (hR Γ _ _ _ (hN Γ C cap q m D row hq hm)))
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun r hr h => by_contra fun b => ?_)
  exact h.elim (hS Γ C cap D row r hr b).1 (hS Γ C cap D row r hr b).2

end Glaze.Game.Argument
