import Ml87.Glaze.Centred.Game.Proof.Argument.Agrees
import Ml87.Glaze.Groups.Proof.Argument.Pens
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Lab` for keys on small groups.
/-! # World two over single draws -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
variable {Γ : Setting} {α : Type} {κ : Kind}

/-! ## The calls and the programs over them -/
/-- A point that the simulator writes with a fresh value: the node of a block, or the digest of a key block. -/
abbrev Roof (Γ : Setting) := (Name Γ × Seed × Seed) ⊕ (Name Γ × Seed × Degree .key)
def Roof.point : Roof Γ → Ora₃ Γ | .inl y => .node y.1 y.2.1 y.2.2 | .inr y => .digest .key y.1 y.2.1 y.2.2
def Roof.value : (y : Roof Γ) → Seed → y.point.Ans | .inl _, x => x | .inr _, x => x
/-- What the work of an honest proof gives: quotients, counter, points, values, counter and positions. -/
abbrev Toiled (κ : Kind) := Quotients × (ℕ × (Fin 5 → Score)) × Values κ × ℕ × Finset (Fin 16384)
abbrev Pulled := (ℕ → Option Sheet) × Option ((Fin 128 → ℤ) × Four)
/-- Read an oracle, write a leaf or a matrix, draw the digest of a leaf, draw and write a node, note an accepted string, read the values behind a list, and do the work of an honest proof. -/
inductive Low (Γ : Setting)
  | read (z : Ora₃ Γ) | write (z : Ora₃ Γ) (v : z.Ans) | fresh | top (y : Roof Γ) | mark (u : Seed) | look (id : Sid) (l : Party Γ.ρ) (K : ℕ) (x : Listed)
  | toil (κ : Kind) (t : Start Γ κ) (γ : Fin 5 → Mix κ)
abbrev Low.Ans : Low Γ → Type
  | read z => z.Ans | write .. | mark _ => Unit | fresh | top _ => Seed | look .. => Pulled | toil κ .. => Toiled κ
abbrev Work (Γ : Setting) := Prog (Low Γ) Low.Ans
def low (x : Low Γ) : Work Γ x.Ans := call x
def reads (p : Code₃ Γ α) : Work Γ α := p.via fun z => low (.read z)
def lowBlank (κ : Kind) (b : Name Γ) : Work Γ (Blank κ) := do
  let x ← each 16384 fun _ => low .fresh; let t ← sample (Common.unif (Degree κ))
  (⟨x, ·⟩) <$> reads (front b x fun _ => t)
abbrev Sheaf := Blank .block × (ℕ → Seed) × HashTree Seed
/-- One block of an honest pool, whose node is drawn last. -/
def lowPage (b : Name Γ) (K : ℕ) : Work Γ (Sheaf × Seed) := do
  let y ← lowBlank .block b; let d ← low (.read (.digest .block b y.front.tree.top y.front.test))
  let leaves ← each K fun _ => low .fresh; let tree ← reads (growing b K leaves)
  ((y, padWith 0 leaves, tree), ·) <$> low (.top (.inl (b, d, tree.top)))
def lowPool (id : Sid) (i : Party Γ.ρ) (K B : ℕ) : Work Γ Faked := do
  let pages ← each B fun b => lowPage (id, i, b) K
  let y ← lowBlank .key (id, i, 0); let k ← low (.top (.inr ((id, i, 0), y.front.tree.top, y.front.test)))
  pure ⟨K, (List.ofFn fun b => (pages b).2, k), padWith none fun b => some (pages b).1, y⟩
/-- An honest proof, and an honest opening. -/
def lowProof (y : Blank κ) (b : Name Γ) (s : κ.Says) : Work Γ (Proof κ) := do
  let t : Start Γ κ := ⟨b, y.front.tree.top, y.front.test, s⟩
  let γ ← low (.read (.mix κ t)); let w ← low (.toil κ t γ); let γ' ← low (.read (.degree κ b t.root))
  let shown ← each 16384 fun p => if p ∈ w.2.2.2.2 then do
      let top ← sample (Common.unif (Fin κ.layers → Fin 17 → Score))
      low (.write (.leaf κ b p (leafValues γ' t.test w.2.1.2 w.2.2.1 p top)) (y.leaves p)); pure (some (top, y.front.tree.path 14 p))
    else pure none
  pure ⟨t.root, t.test, w.1, w.2.1.1, w.2.2.1, w.2.2.2.1, shown⟩
def lowProve (m : Faked) (id : Sid) (i : Party Γ.ρ) (s : Shown) (τ : Trial) : Work Γ (Option Opening) :=
  let b : Name Γ := (id, i, s.n / m.K)
  (m.page b.2.2).elim (pure none) fun (y, leaves, tree) => do
    let (salt, x) ← sample (Common.unif (B32 × Opened)); low (.write (.entries b s.n salt x) (leaves (s.n % m.K)))
    let d ← sample (Common.unif (Fin 70 → Score)); low (.write (.matrix ⟨b, y.front.tree.top, y.front.test, .early s x salt d⟩) τ.2.1)
    let (later, bits) ← sample (Common.unif (Later × (Fin 215 → Bool)))
    let π ← lowProof y b ⟨s, x, salt, d, τ.2.1, τ.2.2, later, bits⟩
    pure (some ⟨x, salt, d, τ.2.2, later, bits, π, tree.path (Nat.clog 2 m.K) (s.n % m.K)⟩)

/-! ## The steps of the board as functions -/
/-- The node lies in the list `x` of member `l` of the pool. -/
abbrev Lies (id : Sid) (l : Party Γ.ρ) (x : List Seed) (r : Node Γ) : Prop := r.1 = id ∧ r.2.1 = l ∧ x[r.2.2.1]? = some r.2.2.2
def commits (z : Board Γ) (id : Sid) (i : Party Γ.ρ) (x : List Seed × Seed) (k : (Fin 128 → ℤ) × Four) (y : Sheet) : Board Γ := { z with
  bound := fun r => if Lies id i x.1 r then (z.bound r).or (some (some (some i, y))) else z.bound r
  keyed := update z.keyed (id, i, x.2) ((z.keyed (id, i, x.2)).or (some (some (some i, k)))) }
def binds (z : Board Γ) (id : Sid) (l : Party Γ.ρ) (x : Listed) (y : Pulled) : Board Γ := { z with
  bound := fun r => if Lies id l x.nodes r then (z.bound r).or (some ((y.1 r.2.2.1).map (none, ·))) else z.bound r
  keyed := update z.keyed (id, l, x.key) ((z.keyed (id, l, x.key)).or (some (y.2.map (none, ·)))) }
variable (C : Finset (Party Γ.ρ))
def Takes (z : Board Γ) (r : Node Γ) (s : FullClaim Γ) (radius : ℤ) : Prop :=
  (∃ x y, z.bound r = some (some (none, y)) ∧ y.Proves x s radius) ∨ r.2.1 ∉ C ∧ ∀ i y, z.bound r ≠ some (some (some i, y))
def noting (z : Board Γ) (r : Node Γ) (s : FullClaim Γ) (radius : ℤ) : Board Γ := { z with proved := update z.proved (r, s.shown) (some radius) }
def notes (z : Board Γ) (r : Node Γ) (s : FullClaim Γ) (radius : ℤ) : Board Γ := if Takes C z r s radius then noting z r s radius else z
abbrev TakesKey (z : Board Γ) (c : Option (Party Γ.ρ)) (r : KeyRoot Γ) (s : KeyClaim) : Prop :=
  (∃ x, z.keyed r = some (some (c, x)) ∧ s.Holds x) ∨ c = none ∧ r.2.1 ∉ C ∧ ∀ i x, z.keyed r ≠ some (some (some i, x))
def ties (z : Board Γ) (c : Option (Party Γ.ρ)) (r : KeyRoot Γ) (s : KeyClaim) : Board Γ := if TakesKey C z c r s then { z with tied := insert (r, s) z.tied } else z
def readLow (z : Ora₃ Γ) (g : Ghost Γ) : Work Γ (z.Ans × Ghost Γ) := (·, g) <$> low (.read z)
/-- Notes the strings of a list, and reads the values behind it. -/
def lowLook (id : Sid) (l : Party Γ.ρ) (K : ℕ) (x : Listed) : Work Γ Pulled := do
  let _ ← each x.nodes.length fun b => low (.mark x.nodes[b]); low (.mark x.key); low (.look id l K x)
/-- The uses of world two. -/
def runLow (n : Noted Γ) : (x : Use Γ) → Ghost Γ → Work Γ (x.Ans × Ghost Γ)
  | .commit id i K B k e, g => (fun m => (m.listed, { g with
      faked := update g.faked (id, i) (some (m, k, sheetOf k e)), board := commits g.board id i m.listed k (sheetOf k e) })) <$> lowPool id i K B
  | .accept id l K x, g => (fun y => ((), { g with found := finds g.found id l x y.1, board := binds g.board id l x y })) <$> lowLook id l K x
  | .prove id i c r, g => (g.faked (id, i)).elim (pure (none, g)) fun (m, _, y) =>
    let node := nodeOf m id i c.n
    (able m y c r).elim (pure (none, { g with differs := g.differs ∨ ∃ x y', g.board.bound node = some (some (some i, y')) ∧ y'.Proves x c r })) fun (x, _) => do
      let g := { g with differs := g.differs ∨ g.board.bound node ≠ some (some (some i, y)) }
      (← sample (realTest x.entry.a)).elim (pure (none, g)) fun τ => (fun o => (o.map (τ, ·), { g with board := noting g.board node c r })) <$> lowProve m id i c.shown τ
  | .verify r c o, g => (fun ok => if ok then
        let z := notes C g.board r c (radiusFor (g.found r).join c)
        (true, { g with board := z, differs := g.differs ∨ z.proved (r, c.shown) = none })
      else (false, g)) <$> reads (o.check r ((n.size r.1).getD 0) c.shown)
  | .proveKey id i c, g => (g.faked (id, i)).elim (pure (none, g)) fun (m, k, _) =>
    (·, { g with board := ties C g.board (some i) (id, i, m.listed.2) c, differs := g.differs ∨ ¬ (TakesKey C g.board (some i) (id, i, m.listed.2) c ↔ c.Holds k) }) <$>
      if c.Holds k then some <$> lowProof m.key (id, i, 0) c else pure none
  | .verifyKey r c π, g => (fun ok => if ok then
        let z := ties C g.board none r c
        (true, { g with board := z, differs := g.differs ∨ (r, c) ∉ z.tied })
      else (false, g)) <$> reads (π.checkKey r c)
/-- The whole game over these calls. -/
def played (cap : ℕ) (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop) : Work Γ (Prop × Noted Γ × Ghost Γ) := D.serve (serving C cap readLow (runLow C)) ({}, {})
variable {C}

/-! ## The host -/
abbrev Polys (κ : Kind) := Fin κ.layers → Fin 22 → Score[X]
/-- The polynomials of the lines. -/
def linesOf (T : Table₃ Γ) (b : Name Γ) (y : Seed × Degree κ) (γ : Fin 17 → Lines κ) : Option (Polys κ) :=
  anyOf fun R => κ.span ≤ #{p | T.passing b y γ p ≠ none} ∧ (∀ k r, (R k r).degree < κ.span) ∧ ∀ p, ∀ v ∈ T.passing b y γ p, ∀ k r, (R k r).eval (pointAt p) = v k r
/-- The statement in what was said. -/
def label : {κ : Kind} → κ.Says → Shown ⊕ KeyClaim | .block, s => .inl s.shown | .key, s => .inr s
structure Lab (Γ : Setting) where
  (table chal : Table₃ Γ := fun _ => none) (known : Finset Seed := ∅)
  /-- The statement and the positions of each honest proof. -/
  (done : Kind × Name Γ → Option ((Shown ⊕ KeyClaim) × Finset (Fin 16384)) := fun _ => none) (bad : Prop := False)
/-- The oracles that give digests, and their values. -/
def IsDigest : Ora₃ Γ → Prop | .leaf .. | .fork .. | .digest .. | .entries .. | .tree .. | .node .. => True | _ => False
def key : (z : Ora₃ Γ) → z.Ans → Seed
  | .leaf .., v | .fork .., v | .digest .., v | .entries .., v | .tree .., v | .node .., v => v
  | _, _ => 0
/-- The strings that a call holds as children or as a root. -/
def holds : Ora₃ Γ → Finset Seed | .fork l r | .tree _ l r | .node _ l r => {l, r} | .degree _ _ root | .digest _ _ root _ => {root} | _ => ∅
/-- The call that gives the challenge of the degree test for a transcript. -/
def tested (t : Start Γ κ) : Ora₃ Γ := .degree κ t.name t.root
namespace Lab
variable (s : Lab Γ)
def full : Table₃ Γ := fun z => if IsChallenge z then s.chal z else s.table z
/-- The polynomials behind a transcript. -/
def lines (t : Start Γ κ) : Option (Polys κ) := (s.chal (.degree κ t.name t.root)).bind (linesOf s.table t.name (t.root, t.test))
/-- The positions that a proof with the values `v` can show. -/
def spots (t : Start Γ κ) (e : Fin 5 → Score) (v : Values κ) : Finset (Fin 16384) :=
  (s.lines t).elim (univ.filter fun p => ∃ γ ∈ s.chal (.degree κ t.name t.root), s.table.passing t.name (t.root, t.test) γ p ≠ none) fun R => agreeing R e v
/-- A challenge that helps a false proof. -/
def Unlucky : (z : Ora₃ Γ) → z.Ans → Prop
  | .degree κ b root, γ => HidesLine {p | s.table.leafAt κ b root p ≠ none} (fun p => (s.table.leafAt κ b root p).getD 0) γ
  | .matrix t, G => ∃ R ∈ s.lines t, let w := held (colsOf R) + offset t.said; ¬ Brief (direction w) ∧ Slips (direction w) (fun j => w (spot (533 + j))) G
  | .mix _ t, γ => ∃ R ∈ s.lines t, ¬ Solves Γ t.said (held (colsOf R) + offset t.said) ∧ ∀ j, ∃ q, gap Γ t.said (colsOf R) (γ j) j q = 0
  | .points κ t q _, e => ∃ R ∈ s.lines t, ∃ γ ∈ s.chal (.mix κ t), (∃ j, gap Γ t.said (colsOf R) (γ j) j (q j) ≠ 0) ∧
      e.1 = 0 ∧ ∀ i j, (gap Γ t.said (colsOf R) (γ j) j (q j)).eval (e.2 i) = 0
  | .finish κ t q n v _, w => ∃ e ∈ s.chal (.points κ t q n), #(s.spots t e.2 v) < κ.span ∧ w.1 = 0 ∧ w.2 ⊆ s.spots t e.2 v
  | _, _ => False
/-- A challenge that gives the positions of an honest proof. -/
def Meets : (z : Ora₃ Γ) → z.Ans → Prop
  | .finish κ t .., w => ∃ x ∈ s.done (κ, t.name), w.2 = x.2
  | _, _ => False
/-- An earlier call under the name `b` gave the positions `P`. -/
def Clash (κ : Kind) (b : Name Γ) (P : Finset (Fin 16384)) : Prop := ∃ t q n v n', ∃ w ∈ s.chal (.finish κ t q n v n'), t.name = b ∧ w.2 = P
/-- Enters a new value of an oracle. -/
def put (z : Ora₃ Γ) (v : z.Ans) : Lab Γ :=
  if IsChallenge z then { s with chal := update s.chal z (some v), known := s.known ∪ holds z, bad := s.bad ∨ s.Unlucky z v ∨ s.Meets z v }
  else if IsDigest z then { s with table := update s.table z (some v), known := insert (key z v) (s.known ∪ holds z), bad := s.bad ∨ key z v ∈ s.known ∪ holds z }
  else { s with table := update s.table z (some v), bad := s.bad ∨ s.Unlucky z v }
end Lab
/-- One read of an oracle. -/
def prim (z : Ora₃ Γ) (s : Lab Γ) : PMF (z.Ans × Lab Γ) := (s.full z).elim (z.law.map fun v => (v, s.put z v)) fun v => .pure (v, s)
/-- A read draws the challenges before it in its transcript first. -/
def ahead : (z : Ora₃ Γ) → Code₃ Γ z.Ans
  | .digest κ b root t => do let _ ← ora₃ (.degree κ b root); ora₃ (.digest κ b root t)
  | .matrix t => do let _ ← ora₃ (tested t); ora₃ (.matrix t)
  | .mix κ t => do let _ ← ora₃ (tested t); ora₃ (.mix κ t)
  | .points κ t q n => do let _ ← ora₃ (tested t); let _ ← ora₃ (.mix κ t); ora₃ (.points κ t q n)
  | .finish κ t q n v n' => do let _ ← ora₃ (tested t); let _ ← ora₃ (.mix κ t); let _ ← ora₃ (.points κ t q n); ora₃ (.finish κ t q n v n')
  | z => ora₃ z
/-- The messages of an honest transcript from the quotients on, with both works. -/
def labour (t : Start Γ κ) (γ : Fin 5 → Mix κ) : Code₃ Γ (Toiled κ) := do
  let q ← sample (Common.unif Quotients); let e ← grind (fun n => ora₃ (.points κ t q n)) (2 ^ 24) 0
  let u ← sample (Common.unif (Values κ)); let v : Values κ := (fun i => solved Γ t.said γ q (e.2 i) (u.1 i), u.2)
  (q, e, v, ·) <$> grind (fun n' => ora₃ (.finish κ t q e.1 v n')) (2 ^ 24) 0
def lab : (x : Low Γ) → Lab Γ → PMF (x.Ans × Lab Γ)
  | .read z, s => lawWith prim (ahead z) s
  | .write z v, s => .pure ((), { s with table := update s.table z (some v), known := insert (key z v) (s.known ∪ holds z) })
  | .fresh, s => (Common.unif Seed).map fun u => (u, { s with known := insert u s.known, bad := s.bad ∨ u ∈ s.known })
  | .top y, s => (Common.unif Seed).map fun x => (x, { s with
      table := update s.table y.point (some (y.value x)), known := insert x (s.known ∪ holds y.point), bad := s.bad ∨ x ∈ s.known ∪ holds y.point })
  | .mark u, s => .pure ((), { s with known := insert u s.known })
  | .look id l K x, s => (lawWith (ro Ora₃.law) (s.table.extract id l K x) s.chal).map fun y => (y.1, { s with chal := y.2 })
  | .toil κ t γ, s => (lawWith (ro Ora₃.law) (labour t γ) s.chal).map fun r => (r.1, { s with
      chal := r.2, done := update s.done (κ, t.name) (some (label t.said, r.1.2.2.2.2)), bad := s.bad ∨ s.done (κ, t.name) = none ∧ s.Clash κ t.name r.1.2.2.2.2 })

/-! ## The four parts -/
/-- The game over single draws has the events of world two. -/
def Mirrors : Prop := ∀ (Γ : Setting) C cap (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop),
  two C cap D (fun _ s => s.2.differs) = (mean (lawWith lab (played C cap D) {}) fun r => ind r.1.2.2.differs).toReal
/-- An answer holds at most 21 positions. -/
def Few : (z : Ora₃ Γ) → z.Ans → Prop | .finish .., w => #w.2 ≤ 21 | _, _ => True
def Lawful : (x : Low Γ) → x.Ans → Prop | .read z, w => Few z w | .toil .., r => #r.2.2.2.2 ≤ 21 | _, _ => True
/-- The number of calls. -/
def Counted : Prop := ForAll fun _ C cap Q D => Costs Lawful (played C cap D) Q
/-- An unlucky draw is rare. -/
def Rare : Prop := ∀ (Γ : Setting) (α : Type) (p : Work Γ α) (n : ℕ), Costs Lawful p n →
  (mean (lawWith lab p {}) fun r => ind r.2.bad).toReal ≤ n / 2 ^ (192.7 : ℝ) + 2 * n ^ 2 / 2 ^ 384
/-- With no unlucky draw the board agrees. -/
def Steady : Prop := ∀ (Γ : Setting) C cap (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop), Γ.OnLines →
  ∀ r ∈ (lawWith lab (played C cap D) {}).support, ¬ r.2.bad → ¬ r.1.2.2.differs

theorem agrees_of_parts (hM : Mirrors) (hN : Counted) (hR : Rare) (hS : Steady) : Agrees := by
  intro Γ C cap q m D row hq hm
  refine le_trans (hM Γ C cap D).le (le_trans ?_ (hR Γ _ _ _ (hN Γ C cap q m D row hq hm)))
  exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun r hr h => by_contra fun b => hS Γ C cap D row r hr b h)

end Glaze.Game.Joined.Argument
