import Moulin.Engine.Program
import MoulinUnaided.Statement.Programs
/-! # Names of values and products on the engine

Each random value of a session and each product has a name. A placing gives each name its cell. -/
open Moulin
noncomputable section
namespace MoulinUnaided.Layout
open Classical Finset MoulinUnaided.Box
open Moulin.Engine (Form Cell one)

/-- Key generation, a batch of `nb` blocks, or a resharing. -/
inductive Kind | keygen | batch (nb : ℕ) | reshare
/-- The masks at each place of a stack. -/
def Kind.c : Kind → ℕ | batch _ => 3 | _ => 2
/-- The task is a batch that has block `b`. -/
def Kind.Block (k : Kind) (b : Fin 8) : Prop := ∃ nb, k = .batch nb ∧ b.val < nb
/-- The task is a key generation or a resharing. -/
def Kind.Deals (k : Kind) : Prop := k = .keygen ∨ k = .reshare
/-- The number of an attempt. -/
def Tn.no (i : Tn) : ℕ := 4 * i.1.val + i.2.val
/-- Attempts whose rows lie at the same slots of their stacks share their copies. -/
def Tn.slot (i : Tn) : Fin 12 := .ofNat 12 (Tn.no i + 3)

/-- The MAC rows. -/
inductive RowId
  | tag | key (b : Fin 982) | tie (g : Fin 7) | omega (g : Fin 4) | bits | tz (x : Fin 256 × Fin 2)
  | gate (i : Tn) | cell (i : Tn) | digit (i : Tn) (g : Fin 256) | cover (i : Tn) (g : Fin 429)
deriving Fintype
/-- The masks of a row. -/
@[reducible] def RowId.size : RowId → ℕ
  | tag => 2946 | key _ => 9 | tie _ => 1283 | omega _ => 3 | bits => 2 | tz _ => 8
  | gate _ => 3201 | cell _ => 120 | digit .. => 3 | cover .. => 1
/-- The task has this row. -/
def RowId.Uses (k : Kind) : RowId → Prop
  | tag => True | key _ => k ≠ .keygen | tie _ | omega _ => k.Deals | bits | tz _ => k = .keygen
  | gate i | cell i | digit i _ | cover i _ => k.Block i.1
/-- A candidate for a uniform value below `P`. -/
inductive Cand | try (i : Tn) (c : Fin 2) | key (c : Fin 6)
deriving Fintype
/-- The task has this candidate. -/
def Cand.Uses (k : Kind) : Cand → Prop | .try i _ => k.Block i.1 | key _ => k = .keygen
/-- A number held as bits. -/
inductive NumId | U (i : Tn) (j : Fin 12) | cand (c : Cand)
deriving Fintype
/-- The number has `2 g` bits. -/
@[reducible] def NumId.g : NumId → ℕ | U .. => 23 | cand _ => 22
/-- The task has this number. -/
def NumId.Uses (k : Kind) : NumId → Prop | U i _ => k.Block i.1 | cand c => c.Uses k
/-- The comparisons. -/
inductive Cmp | th (i : Tn) (j : Fin 13) | good (c : Cand) | cap (x : Fin 2) (second : Fin 2)
deriving Fintype
/-- The compared number has `2 g` bits. -/
@[reducible] def Cmp.g : Cmp → ℕ | th .. => 23 | _ => 22
/-- The task has this comparison. -/
def Cmp.Uses (k : Kind) : Cmp → Prop | th i _ => k.Block i.1 | good c => c.Uses k | cap .. => k = .keygen
/-- The number of segments before round `r`. -/
def Cmp.len (c : Cmp) (r : ℕ) : ℕ := (c.g + 2 ^ r - 1) / 2 ^ r
/-- The sources of signs. -/
inductive Sign
  | qm (i : Fin (6 * 256)) (j : Fin 20) | bit (n : NumId) (i : Fin n.g) (a : Fin 2)
  | nb (i : Tn) (j : Fin 124) | e (b : Fin 8) (g : Fin 11264) (j : Fin 14) | lc (b : Fin 8) (g : Fin 11264) (j : Fin 7)
  | sg (b : Fin 8) (g : Fin 11264)
/-- The task has this sign. -/
def Sign.Uses (k : Kind) : Sign → Prop
  | qm .. => k = .keygen | bit n .. => n.Uses k | nb i _ => k.Block i.1 | e b .. | lc b .. | sg b _ => k.Block b
/-- The join that makes the product of the set `T`, if one does. -/
def joinOf (T : Finset (Fin 7)) : Option (Finset (Fin 7) × Finset (Fin 7)) :=
  if Joins {5, 6} {3, 4} T then some ({5, 6}, {3, 4}) else if Joins {1, 2} {0} T then some ({1, 2}, {0})
  else if Joins {3, 4, 5, 6} {0, 1, 2} T then some ({3, 4, 5, 6}, {0, 1, 2}) else none
/-- The square masks. -/
inductive Blind
  | pair (n : NumId) (i : Fin n.g) | round (c : Cmp) (r : Fin 5) (j : Fin 12) (s : Fin 2)
  | join (i : Tn) (c : Fin 2) (T : Finset (Fin 7)) | gram (i : Fin 127)
deriving Fintype
/-- The task has this square mask. -/
def Blind.Uses (k : Kind) : Blind → Prop
  | pair n _ => n.Uses k | round c r j s => c.Uses k ∧ 2 * j.val + 1 + s.val < c.len r
  | join i _ T => k.Block i.1 ∧ (joinOf T).isSome | gram _ => k = .keygen
/-- Pairs of masks with their product in a hidden slot. -/
inductive Factors | gm (b : Fin 11) (i : Fin 128) | lc (b : Fin 8) (g : Fin 11264)
deriving Fintype
/-- The task has this pair of masks. -/
def Factors.Uses (k : Kind) : Factors → Prop | gm .. => k = .keygen | lc b _ => k.Block b

/-- The values that a tie may fix. -/
inductive Mask
  | key (r : RowId) (u : Fin r.size) (l : Fin 3) | mask (r : RowId) (i : Fin r.size) | blind (β : Blind)
  | left (τ : Factors) | right (τ : Factors) | sg (b : Fin 8) (g : Fin 11264) | copy (σ : Fin 12) (x : Fin 2816) | tw (i : Trit)
deriving Fintype
/-- The task has this mask. -/
def Mask.Uses (k : Kind) : Mask → Prop
  | key r u _ => r.Uses k ∧ k.c * u.val < r.size | mask r _ => r.Uses k | blind β => β.Uses k
  | left τ | right τ => τ.Uses k | sg b _ => k.Block b | copy σ _ => ∃ i : Tn, k.Block i.1 ∧ Tn.slot i = σ
  | tw _ => k = .keygen
/-- All random values of a session. -/
inductive Name | sign (s : Sign) | plain (p : Place) | mask (m : Mask) | source (i : Trit)
/-- The task has this value. -/
def Name.Uses (k : Kind) : Name → Prop
  | sign s => s.Uses k | mask m => m.Uses k | source _ => k = .keygen
  | plain p => k = .keygen ∨ (∃ x, p = .inl (.inr (.inr x))) ∨ k = .reshare ∧ ∃ l, p = .inr l
/-- The place of mask `i` in its row. -/
def Kind.place (k : Kind) {n : ℕ} (i : Fin n) : Fin n := ⟨i / k.c, (Nat.div_le_self _ _).trans_lt i.2⟩
/-- The products that the engine gives. -/
inductive Pr
  | row (r : RowId) (l : Fin 3) (i : Fin r.size) | sign (s : Sign) | blind (β : Blind) | twin (τ : Factors)
  | sg (b : Fin 8) (g : Fin 11264) | cross (i : Tn) (x : Fin 2816) | sq (i : Trit) | tw (i : Trit)
/-- The two factors of a product. -/
def Pr.sides (k : Kind) : Pr → Name × Name
  | row r l i => (.mask (.key r (k.place i) l), .mask (.mask r i)) | sign s => (.sign s, .sign s)
  | blind β => (.mask (.blind β), .mask (.blind β)) | twin τ => (.mask (.left τ), .mask (.right τ))
  | sg b g => (.sign (.sg b g), .mask (.sg b g))
  | cross i x => (.mask (.mask (.gate i) (x.castLE (show 2816 ≤ 3201 by decide))), .mask (.copy (Tn.slot i) x))
  | sq i => (.source i, .source i) | tw i => (.mask (.tw i), .source i)
/-- The task has both factors. -/
def Pr.Uses (k : Kind) (p : Pr) : Prop := (p.sides k).1.Uses k ∧ (p.sides k).2.Uses k

/-- A named value, a product, or a higher coefficient of a dealing, which no opening reads. -/
inductive Atom | cell (x : Name) | prod (p : Pr) | loose (e : Fin 127) (p : Place)
/-- Formulas that are affine in values and products. -/
def Lin : Type := (Atom →₀ Fp) × Fp
instance : AddCommGroup Lin := inferInstanceAs (AddCommGroup (_ × _))
instance : Module Fp Lin := inferInstanceAs (Module Fp (_ × _))
instance : One Lin := ⟨(0, 1)⟩
/-- The formula that is the atom `a`. -/
def atom (a : Atom) : Lin := (Finsupp.single a 1, 0)
/-- The map that gives each atom `a` the value `f a`, and 1 the value `u`. -/
def Lin.lift {S : Type} [AddCommGroup S] [Module Fp S] (f : Atom → S) (u : S) : Lin →ₗ[Fp] S :=
  Finsupp.linearCombination Fp f ∘ₗ LinearMap.fst Fp _ _ + (LinearMap.snd Fp _ _).smulRight u

/-- The ciphertexts and pairs, the slot of each name, and the pair of each product. -/
structure Placing where
  (cts : ℕ) (pairs : List (Fin 176 × Fin 176)) (spot : Name → Fin 176 × Cell) (pair : Pr → Fin 192)
/-- Names lie in distinct cells, the two factors of a product lie at one cell of a pair, and the list of pairs meets the
engine's caps. -/
structure Placing.Ok (P : Placing) (k : Kind) : Prop where
  apart : Set.InjOn P.spot {x | x.Uses k}
  inside : ∀ x, x.Uses k → (P.spot x).1.val < P.cts
  paired : ∀ p, p.Uses k → (P.spot (p.sides k).1).2 = (P.spot (p.sides k).2).2 ∧
    P.pairs[(P.pair p).val]? = some ((P.spot (p.sides k).1).1, (P.spot (p.sides k).2).1)
  pairs : P.pairs.length ≤ 192 ∧ P.pairs.Nodup ∧ ∀ p ∈ P.pairs, p.1 ≤ p.2 ∧ p.2.val < P.cts
  norm : ∀ y : Fin 176 → ℝ, ∑ i, (∑ j, ((P.pairs.countP fun p => p = (i, j)) + (P.pairs.countP fun p => p = (j, i)) : ℝ) * y j) ^ 2 ≤
    25 * ∑ i, y i ^ 2
/-- The pair and the slot of a product. -/
def Placing.at (P : Placing) (k : Kind) (p : Pr) : Fin 192 × Cell := (P.pair p, (P.spot (p.sides k).1).2)
/-- A formula on the engine's slots. -/
def Placing.form (P : Placing) (k : Kind) : Lin →ₗ[Fp] Form := Lin.lift (fun
  | .cell x => if x.Uses k then one (.inl (P.spot x)) else 0
  | .prod p => if p.Uses k then one (.inr (P.at k p)) else 0
  | .loose .. => 0) 1
end MoulinUnaided.Layout
