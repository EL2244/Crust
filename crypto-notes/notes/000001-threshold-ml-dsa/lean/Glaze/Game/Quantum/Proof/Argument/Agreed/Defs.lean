import Glaze.Game.Quantum.Proof.Argument.Plan
import Glaze.Game.Proof.Argument.Paths
/-! # The board rarely differs: notions

World five is written again with its labels as calls. A host answers these calls from a tape, so that the labels are fixed before the
run. A list of the classical calls then ties a run to each database that fits it. -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open Game.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {Q α β σ : Type} {R : Q → Type}

/-! ## World five with labels as calls -/
/-- A draw together with the fact that it lies in the support. -/
def tight (p : PMF α) : PMF {a // a ∈ p.support} := p.bindOnSupport fun a h => .pure ⟨a, h⟩
/-- The values that a private oracle can give, and their law. -/
abbrev Told (z : Apart Γ) := {w : Apart.Ans z // w ∈ (Apart.law z).support}
def toldLaw (z : Apart Γ) : PMF (Told z) := tight (Apart.law z)
/-- Read a private oracle, take the label of a leaf or of a written node, or note an accepted root. -/
inductive Want (Γ : Setting) | apart (z : Apart Γ) | seed | node | note (r : Dig)
abbrev Want.Ans : Want Γ → Type | apart z => Told z | seed | node => Dig | note _ => Unit
abbrev Ask (Γ : Setting) := Call (Cell Γ) (Tag Γ) (Want Γ)
abbrev Ask.Ans (x : Ask Γ) := x.Reply Dig Want.Ans
abbrev Ahead (Γ : Setting) := Extract.Code (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ))
def want (x : Want Γ) : Ahead Γ x.Ans := call (R := Call.Reply Dig Want.Ans) (.other x)
def up (p : Deep Γ α) : Ahead Γ α := p.via fun
  | .hash c => call (R := Call.Reply Dig Want.Ans) (.hash c) | .extract τ => call (R := Call.Reply Dig Want.Ans) (.extract τ)
  | .other z => Subtype.val <$> want (.apart z)
def labels (n : ℕ) : Ahead Γ (Fin n → Seed) := each n fun _ => narrow <$> want .seed
/-- As `plant`. -/
def plants (g : Bench Γ) : (d : ℕ) → (ℕ → Dig) → (p : ℕ) → (top : Dig) → Ahead Γ (HashTree Dig × List (ℕ × (Dig × Dig) × Dig))
  | 0, x, _, _ => pure (.leaf (x 0), [])
  | d + 1, x, p, top => do
    let grow (x) := up (g.reads (HashTree.grow (fun l r => ora₃ (.tree l r)) d x)); let u ← want .node
    let (l, r, w) ← if p < 2 ^ d then do let y ← plants g d x p u; pure (y.1, ← grow fun i => x (2 ^ d + i), y.2)
      else do let y ← plants g d (fun i => x (2 ^ d + i)) (p - 2 ^ d) u; pure (← grow x, y.1, y.2)
    pure (.fork top l r, (d + 1, (l.top, r.top), top) :: w)
/-- As `Bench.made`. -/
def makes (g : Bench Γ) (r : Root Γ) (B : ℕ) : Ahead Γ (Bench Γ) := do
  let blocks ← each B fun b => do
    let x ← labels 8192; let t ← sample (Common.unif Game.Test); (x, ·) <$> up (g.reads (front (r.1, r.2.1, b) x fun _ => t))
  let leaves ← labels (B * Γ.ρ.K)
  let (tree, w) ← plants g (depth Γ B) (poolLeaves B _ (fun b => (blocks b).2.digest) leaves) B r.2.2
  pure { g with
    path := w.foldl (fun T x => update T x.1 (update (T x.1) x.2.1 (some x.2.2))) g.path
    faked := update g.faked (r.1, r.2.1) (some ⟨B, fun b => if h : b < B then some (blocks ⟨b, h⟩) else none,
      fun n => if h : n < B * Γ.ρ.K then leaves ⟨n, h⟩ else 0, tree⟩) }
variable (C : Finset (Party Γ.ρ)) (cap : ℕ)
def runAhead (n : Noted Γ) : (x : Use Γ) → Bench Γ × Ghost Γ → Ahead Γ (x.Ans × Bench Γ × Ghost Γ)
  | .commit id i B e, s => do
    let root ← want .node
    pure (root, ← makes s.1 (id, i, root) B, update s.2.1 (id, i) e, binds s.2.2.1 (id, i, root) (some i) (upTo (B * Γ.ρ.K) e), s.2.2.2)
  | .accept r B, s => do want (.note r.2.2); up (runFive C n (.accept r B) s)
  | .prove id i c r, s => up (runFive C n (.prove id i c r) s)
  | .verify r c o, s => up (runFive C n (.verify r c o) s)
/-- The front, which returns the flag of the ghost. -/
def ahead : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) Prop :=
  ⟨Noted Γ × Bench Γ × Ghost Γ, ({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0), {}, False),
    serving C cap (fun z s => (·, s) <$> up (s.1.read z)) (runAhead C), fun _ s => pure s.2.2.2.2⟩

/-! ## The list of calls and the tape -/
abbrev Diary (Γ : Setting) := List (Σ x : Ask Γ, x.Ans)
/-- The same player, which also returns its classical calls with their answers. -/
def kept {S : Regs} : Extract.Player S (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) α → Diary Γ →
    Extract.Player S (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) (α × Diary Γ)
  | .ret a, L => .ret (a, L)
  | .draw p k, L => .draw p fun b => kept (k b) L
  | .ask x k, L => .ask x fun r => kept (k r) (⟨x, r⟩ :: L)
  | .act m op k, L => .act m op fun i => kept (k i) L
  | .layer l f k, L => .layer l f (kept k L)
/-- The labels to come, the labels of nodes and the roots that have shown, and whether a label of a node had shown before. -/
structure Feed where (tape : List Dig := []) (seen : Finset Dig := ∅) (early : Prop := False)
def pop : List Dig → Prog Q R (Dig × List Dig)
  | [] => (·, []) <$> sample (Common.unif Dig)
  | y :: l => pure (y, l)
/-- Answers labels from the tape, or by draws once it is empty, and private oracles by `tell`. -/
def feed (tell : (z : Apart Γ) → Prog Q R (Told z)) : (x : Want Γ) → Feed → Prog Q R (x.Ans × Feed)
  | .apart z, s => (·, s) <$> tell z
  | .seed, s => (fun r => (r.1, { s with tape := r.2 })) <$> pop s.tape
  | .node, s => (fun r => (r.1, ⟨r.2, insert r.1 s.seen, s.early ∨ r.1 ∈ s.seen⟩)) <$> pop s.tape
  | .note r, s => pure ((), { s with seen := insert r s.seen })
/-- The chance of an event on the flag, the list of calls and the mark for an early label, from the tape `ω`. -/
def fed (𝒟 : User Γ) (ω : List Dig) (E : Prop → Diary Γ → Prop → Prop) : ℝ := (Env.random toldLaw).Pr ((fun r => E r.1.1 r.1.2 r.2.early) <$>
  (Extract.simulated mark (kept ((ahead C cap).player 𝒟 ()) []) 𝒟.start).serve (feed call) { tape := ω })
/-- Marks of calls. -/
def Want.isApart : Want Γ → Bool | .apart _ => true | _ => false
def isHash : Ask Γ → Bool | .hash _ => true | _ => false
def isExtract : Ask Γ → Bool | .extract _ => true | _ => false
def isChallenge : Ask Γ → Bool | .other (.apart (.inl z)) => decide (IsChallenge z) | _ => false
def isLabel : Ask Γ → Bool | .other .seed | .other .node => true | _ => false
def isShown : Ask Γ → Bool | .other .node | .other (.note _) => true | _ => false

/-! ## Unlucky challenges -/
abbrev Leaves' := Fin 8192 → Option (Rows × (Fin 20 → Score))
/-- The values of the leaves below a root, as an extraction finds them in the database. -/
def leavesAt (D : DB (Cell Γ) Dig) (b : Name Γ) (root : Seed) : Leaves' := fun p => do
  let a ← short b
  let d ← HashTree.walk (fun x => (first mark (.node x) D).bind fun | .inr (.inr (.inl z)) => some z | _ => none) 13 p root
  match first mark (.leaf a p d) D with | some (.inl x) => some x.2.2.1 | _ => none
/-- The leaves that pass the test, and the polynomials of the rows, as in `columns`. -/
def passes (t : Game.Test) (xs : Leaves') (γ : Fin 20 → Rows) (p : Fin 8192) : Option (Rows × (Fin 20 → Score)) :=
  (xs p).filter fun v => ∀ j, (poly (t j)).eval (pointAt p) = v.2 j + ∑ k, ∑ r, γ j k r * v.1 k r
def rowsIn (t : Game.Test) (xs : Leaves') (γ : Fin 20 → Rows) : Option Game.Argument.Polys :=
  anyOf fun R => 83 ≤ #{p | passes t xs γ p ≠ none} ∧ (∀ k r, (R k r).degree ≤ 82) ∧
    ∀ p, ∀ v ∈ passes t xs γ p, ∀ k r, (R k r).eval (pointAt p) = v.1 k r
/-- The positions that a proof with the values `v` can show. -/
def spotsIn (t : Game.Test) (xs : Leaves') (γ : Fin 20 → Rows) (e : Fin 6 → Score) (v : Values) : Finset (Fin 8192) :=
  (rowsIn t xs γ).elim (univ.filter fun p => passes t xs γ p ≠ none) fun R => agreeing R e v
/-- The first try with zero bits gives the positions `P`. -/
def Placed (try' : ℕ → Fin 4096 × Finset (Fin 8192) → Prop) (P : Finset (Fin 8192)) : Prop :=
  ∃ j, (∀ j' < j, ∃ w, try' j' w ∧ w.1 ≠ 0) ∧ try' j (0, P)
abbrev Tables (Γ : Setting) := (z : Apart Γ) → Apart.Ans z
/-- A challenge that helps a false proof over the leaves `lv`, or that gives the positions of an honest proof. -/
def Unlucky (lv : Name Γ → Seed → Leaves') (γ : Tables Γ) : (z : Ora₃ Γ) → z.Ans → Prop
  | .degree b root, w => HidesRow {p | lv b root p ≠ none} (fun p => (lv b root p).getD 0) w
  | .mix t, w => ∃ R ∈ rowsIn t.2.2.2.2.2.1 (lv t.1 t.2.2.2.2.1) (γ (.inl (tested t))),
      ¬ Solves Γ.ρ t.2.1 (fun c => held (colsOf R) c + offset t.2.2.2.1 t.2.2.2.2.2.2 c) ∧ ∀ j, ∃ q₁ q₂, gaps t (colsOf R) (w j) j q₁ q₂ = 0
  | .points t q, w => ∃ R ∈ rowsIn t.2.2.2.2.2.1 (lv t.1 t.2.2.2.2.1) (γ (.inl (tested t))),
      (∃ j, gaps t (colsOf R) (γ (.inl (.mix t)) j) j (q.1 j) (q.2 j) ≠ 0) ∧
      Identities t (γ (.inl (.mix t))) q w fun i g => (poly (colsOf R (g.castLE (by norm_num)))).eval (w i)
  | .finish t q v _, w => let G := spotsIn t.2.2.2.2.2.1 (lv t.1 t.2.2.2.2.1) (γ (.inl (tested t))) (γ (.inl (.points t q))) v
      w.1 = 0 ∧ (#G ≤ 82 ∧ w.2 ⊆ G ∨ Placed (fun j u => γ (.inr (t.1, j)) = u) w.2)
  | _, _ => False

/-! ## Runs within a set of calls -/
/-- The program can return `a` on answers that meet `ok`. -/
def Walks (ok : (x : Q) → R x → Prop) : Prog Q R α → α → Prop
  | .ret a, b => b = a
  | .draw p k, b => ∃ x ∈ p.support, Walks ok (k x) b
  | .ask x k, b => ∃ r, ok x r ∧ Walks ok (k r) b
/-- The same with a state, which each call moves by `ok`. -/
def Moves (ok : (x : Q) → R x → σ → σ → Prop) : Prog Q R α → σ → α → σ → Prop
  | .ret a, s, b, s' => b = a ∧ s' = s
  | .draw p k, s, b, s' => ∃ x ∈ p.support, Moves ok (k x) s b s'
  | .ask x k, s, b, s' => ∃ r s₁, ok x r s s₁ ∧ Moves ok (k r) s₁ b s'
/-- A set of calls with their answers. -/
def Trail (Γ : Setting) := (x : Ask Γ) → x.Ans → Prop
def Diary.trail (L : Diary Γ) : Trail Γ := fun x r => ⟨x, r⟩ ∈ L
namespace Trail
variable (V : Trail Γ)
def told (z : Apart Γ) (w : Apart.Ans z) : Prop := ∃ h, V (.other (.apart z)) ⟨w, h⟩
def label (y : Dig) : Prop := V (.other .seed) y ∨ V (.other .node) y
def deep : (x : Call (Cell Γ) (Tag Γ) (Apart Γ)) → x.Reply Dig Apart.Ans → Prop
  | .hash c, y => V (.hash c) y | .extract τ, a => V (.extract τ) a | .other z, w => V.told z w
/-- The label of a node is new. -/
def step : (x : Ask Γ) → x.Ans → Finset Dig → Finset Dig → Prop
  | .other .node, y, s, s' => V (.other .node) y ∧ y ∉ s ∧ s' = insert y s
  | .other (.note r), _, s, s' => s' = insert r s
  | x, y, s, s' => V x y ∧ s' = s
/-- The database and the tables hold the calls. No two entries have one key, and no key is zero or a label. -/
structure Fits (D : DB (Cell Γ) Dig) (γ : Tables Γ) : Prop where
  hash : ∀ c y, V (.hash c) y → D c = some y
  got : ∀ τ a, V (.extract τ) a → a = first mark τ D
  told : ∀ z w, V.told z w → γ z = w
  once : ∀ c c' y y', D c = some y → D c' = some y' → narrow y = narrow y' → c = c'
  zero : ∀ c y, D c = some y → narrow y ≠ 0
  clean : ∀ c y l, D c = some y → V.label l → narrow y ≠ narrow l
/-- A challenge was read that is unlucky for all that fits. -/
def Struck (z : Ora₃ Γ) : Prop := IsChallenge z ∧ ∃ w, V.told (.inl z) w ∧ ∀ D γ, V.Fits D γ → Unlucky (leavesAt D) γ z w
end Trail

/-! ## One challenge oracle at a time -/
/-- An oracle of challenges with uniform values in `W`. Luck at its points does not read its other points. -/
structure Dare (Γ : Setting) where
  (W : Type) [fin : Fintype W] [some' : Inhabited W] (pick : (z : Ora₃ Γ) → Option (W → Told (.inl z))) (ε : ℝ)
  sign : 0 ≤ ε
  kind : ∀ z, pick z ≠ none → IsChallenge z
  law : ∀ z, ∀ f ∈ pick z, (Common.unif W).map f = toldLaw (.inl z)
  rare : ∀ z, pick z ≠ none → ∀ lv γ, mean z.law (fun w => ind (Unlucky lv γ z w)) ≤ .ofReal ε
  blind : ∀ z, pick z ≠ none → ∀ lv (γ γ' : Tables Γ) w, (∀ y, pick y = none → γ (.inl y) = γ' (.inl y)) → (∀ y, γ (.inr y) = γ' (.inr y)) →
    Unlucky lv γ z w → Unlucky lv γ' z w
attribute [instance] Dare.fin Dare.some'
/-- Sends the calls of this oracle to a new family, and answers the others by `rest`. -/
def Dare.route (δ : Dare Γ) (rest : (z : Apart Γ) → Prog (Q ⊕ Ora₃ Γ) (Two R fun _ => δ.W) (Told z)) :
    (z : Apart Γ) → Prog (Q ⊕ Ora₃ Γ) (Two R fun _ => δ.W) (Told z)
  | .inl z => (δ.pick z).elim (rest (.inl z)) fun f => f <$> call (R := Two R fun _ => δ.W) (.inr z)
  | .inr z => rest (.inr z)
/-- The other oracles are the fixed table `g`. -/
def Dare.part (δ : Dare Γ) (g : (z : Apart Γ) → Told z) : (z : Apart Γ) → Prog (Empty ⊕ Ora₃ Γ) (Two Nothing fun _ => δ.W) (Told z) :=
  δ.route fun z => pure (g z)
/-- An extraction missed, two entries have one key, or a key is zero or a label on the tape. -/
def Spoilt (ω : List Dig) (E : List (Tag Γ × Option (Cell Γ))) (D : DB (Cell Γ) Dig) : Prop :=
  (∃ e ∈ E, e.2 ≠ first mark e.1 D) ∨ (∃ c c' y y', D c = some y ∧ D c' = some y' ∧ narrow y = narrow y' ∧ c ≠ c') ∨
    ∃ c y, D c = some y ∧ (narrow y = 0 ∨ ∃ l ∈ ω, narrow y = narrow l)
def Dare.Hits (δ : Dare Γ) (g : (z : Apart Γ) → Told z) (z : Ora₃ Γ) (w : δ.W) (D : DB (Cell Γ) Dig) : Prop :=
  ∃ f ∈ δ.pick z, Unlucky (leavesAt D) (fun y => (g y).1) z (f w).1
/-- The event that this oracle pays for. -/
def Dare.Bad (δ : Dare Γ) (flag : Prop) (L : Diary Γ) (early : Prop) : Prop :=
  (∃ z, δ.pick z ≠ none ∧ L.trail.Struck z) ∨ flag ∧ ¬ early ∧ ¬ ∃ z, L.trail.Struck z
/-- An entry of the list stands in the lists of `noted`, in the table or on the tape. -/
def Dare.Backs (δ : Dare Γ) (g : (z : Apart Γ) → Told z) (ω : List Dig) (E : List (Tag Γ × Option (Cell Γ))) (H : List (Cell Γ × Dig))
    (G : List (Ora₃ Γ × δ.W)) : (x : Ask Γ) → x.Ans → Prop
  | .hash c, y => (c, y) ∈ H
  | .extract τ, a => (τ, a) ∈ E
  | .other (.apart (.inl z)), w => (δ.pick z).elim (w = g (.inl z)) fun f => ∃ u, (z, u) ∈ G ∧ w = f u
  | .other (.apart (.inr z)), w => w = g (.inr z)
  | .other .seed, y | .other .node, y => y ∈ ω
  | .other (.note _), _ => True

end Glaze.Game.Quantum.Argument.Agree
