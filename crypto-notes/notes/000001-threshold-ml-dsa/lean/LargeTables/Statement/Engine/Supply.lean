import LargeTables.Statement.Engine.Rules

/-! # The engine for large groups: dealing on pair keys, and the mix

Section 1 of proofs/seed-engine-large.md. A *pool* holds the words of one code. Each word has a dealer, who reads one stream value for each column of each
holder, takes the word that *meets* these streams, and lists stream less word. An information set gives such a map, and so does any additive map onto the
code that fixes its words. The witnesses deal by such a map and not by an information set. Rows mix the words by a public matrix. The claims show that such
pools have the property Shifts, and that the matrices of that section serve. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine

/-- A pool among the holders H. A holder has its points of a word in W. The values that a dealer chooses lie in Val, which is trivial for random words. -/
structure Pool (H : Type) where
  (W Val Col Row : Type)
  [w : AddCommGroup W] [w' : Fintype W] [val : AddCommGroup Val] [cols : Fintype Col] [rows : Fintype Row]
  code : AddSubgroup (H → W)
  chosen : (H → W) →+ Val
  dealer : Col → H
  meet : Col → (H → W) × Val →+ H → W
  mix : Row → Col → ℤ
attribute [instance] Pool.w Pool.w' Pool.val Pool.cols Pool.rows
namespace Pool
variable {H : Type} (p : Pool H)
/-- The word lies in the code and has the chosen values, and a word of the code meets itself. -/
def Meets : Prop := ∀ c, (∀ s v, p.meet c (s, v) ∈ p.code ∧ p.chosen (p.meet c (s, v)) = v) ∧ ∀ y ∈ p.code, p.meet c (y, p.chosen y) = y
/-- The draft of j on a row: streams toward it, and its true point on a word that it deals. Here s c j is the stream of the dealer of c toward j. -/
def draft (j : H) (s : p.Col → H → p.W) (v : p.Col → p.Val) (r : p.Row) : p.W :=
  ∑ c, p.mix r c • if p.dealer c = j then p.meet c (s c, v c) j else s c j
/-- The list of j: stream less word at all other holders, for each word that it deals. -/
def list (j : H) (s : p.Col → H → p.W) (v : p.Col → p.Val) : p.Col → H → p.W :=
  fun c l => if p.dealer c = j ∧ l ≠ j then s c l - p.meet c (s c, v c) l else 0
/-- The merged correction, from all lists. -/
def correction (lists : p.Col → H → p.W) (r : p.Row) (l : H) : p.W := ∑ c, p.mix r c • lists c l
/-- The words of the code that vanish on C'. -/
def Quiet (C' : Finset H) (y : H → p.W) : Prop := y ∈ p.code ∧ ∀ j ∈ C', y j = 0
/-- Each family of rows that vanish on C' and have the values that v gives is the mix of such words of dealers outside C'. -/
def Onto (C' : Finset H) : Prop := ∀ (y : p.Row → H → p.W) (v : p.Col → p.Val), (∀ c, p.dealer c ∈ C' → v c = 0) → (∀ r, p.Quiet C' (y r)) →
  (∀ r, p.chosen (y r) = ∑ c, p.mix r c • v c) →
  ∃ x : p.Col → H → p.W, (∀ c, p.Quiet C' (x c) ∧ p.chosen (x c) = v c ∧ (p.dealer c ∈ C' → x c = 0)) ∧ ∀ r, y r = ∑ c, p.mix r c • x c
end Pool

/-- **The part of Lemma 2 that the proof reads, on pair keys, for one pool.** Words that vanish on C' are the drafts of streams that vanish at each key with an end in C', and all lists vanish.
Also word = draft - correction, and the word lies in the code. -/
def PoolShifts : Prop := ∀ (H : Type) (p : Pool H) (C' : Finset H), p.Meets →
  (p.Onto C' → ∀ (y : p.Row → H → p.W) (v : p.Col → p.Val), (∀ c, p.dealer c ∈ C' → v c = 0) → (∀ r, p.Quiet C' (y r)) → (∀ r, p.chosen (y r) = ∑ c, p.mix r c • v c) →
    ∃ s : p.Col → H → p.W, (∀ c j, p.dealer c ∈ C' ∨ j ∈ C' → s c j = 0) ∧ ∀ j, p.list j s v = 0 ∧ ∀ r, p.draft j s v r = y r j) ∧
  ∀ s v r, let y := fun j => p.draft j s v r - p.correction (fun c => p.list (p.dealer c) s v c) r j
    y ∈ p.code ∧ p.chosen y = ∑ c, p.mix r c • v c
/-- **An information set gives a dealing.** Let the points of a holder have coordinates, each in a group of its own, and let the words of a code with given values correspond one to
one to their coordinates on the columns I. Then one additive map meets the streams on I. -/
def Informs : Prop := ∀ (H J Val : Type) (A : J → Type) [∀ t, AddCommGroup (A t)] [AddCommGroup Val] (code : AddSubgroup (H → (t : J) → A t))
  (chosen : (H → (t : J) → A t) →+ Val) (I : Set (H × J)), Bijective (fun y : code => ((fun c : I => y.1 c.1.1 c.1.2), chosen y)) →
  ∃ meet : (H → (t : J) → A t) × Val →+ H → (t : J) → A t,
    (∀ s v, meet (s, v) ∈ code ∧ chosen (meet (s, v)) = v ∧ ∀ c ∈ I, meet (s, v) c.1 c.2 = s c.1 c.2) ∧ ∀ y ∈ code, meet (y, chosen y) = y
/-- The matrix [I | V] on R rows of groups and R + f dealers, for the Cauchy matrix V on the elements a and b of a field, with each entry written as its
matrix of multiplication in a basis over the prime field and read over the integers. -/
def cauchy {F : Type} [Field F] {p w R f : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (basis : Module.Basis (Fin w) (ZMod p) F) (a : Fin R → F) (b : Fin f → F) :
    Fin R × Fin w → (Fin R ⊕ Fin f) × Fin w → ℤ
  | r, (.inl i, t) => if r = (i, t) then 1 else 0
  | r, (.inr j, t) => (basis.repr ((a r.1 - b j)⁻¹ * basis t) r.2).val
/-- **The mix of drawn words** is onto from any R of its R + f distinct dealers, for each code that a power of p kills. -/
def MixOnto : Prop := ∀ (H F : Type) [Field F] (p w R f n : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (basis : Module.Basis (Fin w) (ZMod p) F)
  (a : Fin R → F) (b : Fin f → F) (W : Type) [AddCommGroup W] [Fintype W] (code : AddSubgroup (H → W)) (dealer : Fin R ⊕ Fin f → H)
  (meet : (Fin R ⊕ Fin f) × Fin w → (H → W) × Unit →+ H → W) (C' : Finset H),
  Injective (Sum.elim a b) → Injective dealer → (∀ y : W, p ^ n • y = 0) → #C' ≤ f →
  Pool.Onto ⟨W, Unit, _, Fin R × Fin w, code, 0, fun c => dealer c.1, meet, cauchy basis a b⟩ C'
/-- **A row of chosen words** from any f + 1 dealers. Distinct dealers put one outside C', which a use of the row needs. The code is that of one wire, whose slots are the chosen values. -/
def RowOnto : Prop := ∀ (H σ : Type) [Fintype H] [Fintype σ] (k : Ring H σ) (f : ℕ) (h : k.Shape) (code : AddSubgroup (H → k.P))
  (chosen : (H → k.P) →+ h.domain) (dealer : Fin (f + 1) → H) (meet : Fin (f + 1) → (H → k.P) × h.domain →+ H → k.P) (C' : Finset H),
  h.used.Nonempty → h.deg f < Fintype.card H → (∀ y, y ∈ code ↔ k.Fits univ (h.deg f) y ∧ h.values univ y ∈ h.domain) →
  (∀ y ∈ code, (chosen y).1 = h.values univ y) → #C' = f →
  Pool.Onto ⟨k.P, h.domain, Fin (f + 1), Unit, code, chosen, dealer, meet, fun _ _ => 1⟩ C'
/-- **Blocks.** Onto passes to many copies of a mix, with rows and columns renamed. Groups of a pool and the words of a wedge deal need this. -/
def OntoBlocks : Prop := ∀ (H ι Col Row : Type) [Fintype ι] [Fintype Col] [Fintype Row] (p : Pool H) (meet : Col → (H → p.W) × p.Val →+ H → p.W)
  (eC : Col ≃ ι × p.Col) (eR : Row ≃ ι × p.Row) (C' : Finset H), p.Onto C' → Pool.Onto ⟨p.W, p.Val, Col, Row, p.code, p.chosen, fun c => p.dealer (eC c).2, meet,
    fun r c => if (eR r).1 = (eC c).1 then p.mix (eR r).2 (eC c).2 else 0⟩ C'

/-! ## A program on pools -/
namespace Setting
variable {G : Setting}
/-- The pools of a program, the key of each pair (the own key for j and j), the positions in its stream, the values that a dealer chooses, and the places of
rows in drafts and of lists in messages. -/
structure Dealing (G : Setting) where
  I : Type
  pool : I → Pool G.H
  key : G.H → G.H → G.Key
  read : (i : I) → (pool i).Col → G.H → G.St →+ (pool i).W
  value : (i : I) → (pool i).Col → G.Priv →+ (pool i).Val
  place : ((i : I) → (pool i).Row → (pool i).W) →+ G.Drafts
  pack : ((i : I) → (pool i).Col → G.H → (pool i).W) →+ G.Listed
namespace Dealing
variable (D : G.Dealing) (P : G.Program)
/-- The stream of the dealer of c toward j. -/
def streams (u : G.Streams) (i : D.I) (c : (D.pool i).Col) (j : G.H) : (D.pool i).W := D.read i c j (u (D.key ((D.pool i).dealer c) j))
/-- Under the digest g of the name, the supply of the program is that of these pools. -/
def Serves (g : G.Dg) : Prop := ∀ j u x, P.draft g j (u, x) = D.place (fun i => (D.pool i).draft j (D.streams u i) (D.value i · x)) ∧
  P.list g j (u, x) = D.pack fun i => (D.pool i).list j (D.streams u i) (D.value i · x)
/-- Keys belong to pairs, and each column has positions of its own: under each key the values that are read take all values together. -/
def Apart : Prop := (∀ j l, G.members (D.key j l) = {j, l}) ∧ ∀ (k : G.Key) (s : (i : D.I) → (D.pool i).Col → G.H → (D.pool i).W),
  ∃ a : G.St, ∀ i c j, D.key ((D.pool i).dealer c) j = k → D.read i c j a = s i c j
/-- The codes of the pools are those of the program: words that vanish on a set are placed rows that vanish there, and placed rows are words. -/
def Codes : Prop :=
  (∀ (C' : Finset G.H) d δ, (∀ j ∈ C', d j = 0) → P.Words d δ → ∃ y : (i : D.I) → (D.pool i).Row → G.H → (D.pool i).W,
    (∀ i r, (D.pool i).Quiet C' (y i r) ∧ (D.pool i).chosen (y i r) = ∑ c, (D.pool i).mix r c • D.value i c (δ ((D.pool i).dealer c))) ∧
    ∀ j, P.Agree (D.place fun i r => y i r j) (d j)) ∧
  ∀ (y : (i : D.I) → (D.pool i).Row → G.H → (D.pool i).W) δ, (∀ i r, y i r ∈ (D.pool i).code ∧
    (D.pool i).chosen (y i r) = ∑ c, (D.pool i).mix r c • D.value i c (δ ((D.pool i).dealer c))) → P.Words (fun j => D.place fun i r => y i r j) δ
end Dealing
/-- Drafts less corrections, which the lists give, are words. An honest coordinator needs this. -/
def Program.Corrects (P : G.Program) (fix : G.Dg → (G.H → G.Listed) → G.H → G.Drafts) : Prop :=
  ∀ g u (x : G.H → G.Priv), P.Words (fun j => P.draft g j (u, x j) - fix g (fun l => P.list g l (u, x l)) j) x
end Setting
/-- **The same for a program.** A program on pools has the property that the theorem reads, its parties read their own keys only, and lists give corrections. The pools, and so
their dealers, may follow from the digest of the name. -/
def Dealt : Prop := ∀ (G : Setting) (D : G.Dg → G.Dealing) (P : G.Program), (∀ g, (D g).Serves P g ∧ (D g).Apart ∧ (D g).Codes P ∧ ∀ i, ((D g).pool i).Meets) →
  (∀ C', (∀ g i, ((D g).pool i).Onto C') → P.Shifts C') ∧ P.Local ∧
  ((∀ g j u x, P.list g j (u, x) = 0 → ∀ i, ((D g).pool i).list j ((D g).streams u i) ((D g).value i · x) = 0) → ∃ fix, P.Corrects fix)

end LargeTables
