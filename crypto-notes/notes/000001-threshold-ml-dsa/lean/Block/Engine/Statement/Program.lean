import Moulin.Engine.Program
/-! # Tasks, programs and layouts, with blocks beside shorter sessions

A program runs on formulas that are affine in the cells of ciphertexts (random values) and of pairs of ciphertexts
(their products). It opens values round by round. In key generation and resharing the parties also deal Shamir shares
of masks to the receiving committee, modulo `P` and modulo `q`. The program and its places are data of a layout, so
the claims hold for each layout that fits.

This file and its neighbours restate the model in `Moulin.Engine` for two sets of constants. Most
definitions that read none of them are not restated. The `export` line at the head of each file takes them from there,
together with the functions on their types, such as `Dist.pmf` and `Relation.mod`. -/
open Common
noncomputable section
namespace MoulinBlock.Engine
export Moulin (Fp P)
export Moulin.Engine (Cell Coin Heard Party Place Setup)
open Classical Finset
variable {G : Setup} {α β ι : Type} [Fintype ι] {n : ℕ}

/-- Key generation on committee `ρ`, a block of `K` attempts by the signers `P` on a stored share, or a resharing to
committee `ρ`. -/
inductive Kind (G : Setup)
  | make (ρ : ℕ) | batch (P : Finset (Party G)) (home no : ℕ) (K : ℕ) | hand (P : Finset (Party G)) (home no : ℕ) (ρ : ℕ)
/-- A task, by its kind. -/
structure Task (G : Setup) where (kind : Kind G)
/-- The parties that run the engine. -/
def Task.old (t : Task G) : Finset (Party G) := match t.kind with | .make ρ => G.on ρ | .batch P .. | .hand P .. => P
/-- The committee that receives a dealing. -/
def Task.to (t : Task G) : Option ℕ := match t.kind with | .make ρ | .hand _ _ _ ρ => some ρ | .batch .. => none
/-- The parties that receive a dealing. -/
def Task.new (t : Task G) : Finset (Party G) := t.to.elim ∅ G.on
/-- The test on a task that reads no stored share. A block has 238 attempts. -/
def Task.Ok (t : Task G) : Prop := (∀ ρ ∈ t.to, G.t ρ ≤ #(G.on ρ)) ∧ match t.kind with
  | .make _ => True
  | .batch P home _ K => P ⊆ G.on home ∧ G.t home ≤ #P ∧ K = 238
  | .hand P home _ ρ => P ⊆ G.on home ∧ G.t home ≤ #P ∧ ρ ≠ home

/-- A cell of a ciphertext. -/
abbrev Spot := Fin 656 × Cell
/-- A cell of a ciphertext or of a pair. -/
abbrev Var := Spot ⊕ Fin 728 × Cell
/-- An affine formula in the cells. -/
def Form : Type := (Var → Fp) × Fp
instance : AddCommGroup Form := inferInstanceAs (AddCommGroup (_ × _))
instance : Module Fp Form := inferInstanceAs (Module Fp (_ × _))
instance : One Form := ⟨(0, 1)⟩
/-- The formula on values or shares `σ`, without its constant. -/
def Form.on (f : Form) (σ : Var → Fp) : Fp := ∑ v, f.1 v * σ v
/-- The formula that is the cell `v`. -/
def one (v : Var) : Form := (Pi.single v 1, 0)

/-- A program in rounds. A step opens the values `v`, and may open the toss or list the announced sums. -/
inductive Rounds (G : Setup) (β : Type) | done (b : β) | step (toss say : Bool) (v : List Form) (k : Heard G → Rounds G β)
/-- On each path the program opens at most `n` values, each on a formula that meets `ok`. -/
def Rounds.Within (ok : Form → Prop) : Rounds G β → ℕ → Prop
  | .done _, _ => True
  | .step _ _ v k, n => v.length ≤ n ∧ (∀ f ∈ v, ok f) ∧ ∀ h, (k h).Within ok (n - v.length)
/-- No step opens the toss. The first step lists the announced sums exactly if `say` holds, and then no output comes before it. No later step lists them. -/
def Rounds.Lists : Rounds G (Option β) → Bool → Prop
  | .done b, say => b.isSome → say = false
  | .step toss y _ k, say => toss = false ∧ y = say ∧ ∀ h, (k h).Lists false
/-- The part of toss 1 that a program reads: 468,025 bytes for each of 18 directions, which hold the public signs of a
block. -/
abbrev Signs := Fin 18 → Fin 468025 → Fin 256
/-- The public values and the formulas of the shared outputs. -/
structure Results where (told : List Fp) (held : List Form)

/-- Whether the session takes the constants of a block, the number of ciphertexts, the pairs to multiply, the cells that are dealt, the cells of pairs that are opened at
once (in round 3, with the products), and the program. -/
structure Layout (G : Setup) where
  (block : Bool) (cts : ℕ) (pairs : List (Fin 656 × Fin 656)) (base : Place → Spot) (shown : Fin 728 → Cell → Prop)
  (run : (Fin 728 → Cell → Fp) → Coin → Signs → Rounds G (Option Results))
variable (L : Layout G)
/-- The values of all cells, where a cell of a pair is the product of its two cells. -/
def Layout.exact (val : Spot → Fp) : Var → Fp :=
  Sum.elim val fun x => val ((L.pairs.getD x.1 0).1, x.2) * val ((L.pairs.getD x.1 0).2, x.2)
/-- Cell `c` of pair `p` is opened at once. -/
def Layout.Shown (_t : Task G) (p : Fin 728) (c : Cell) : Prop := L.shown p c
/-- The value at 0 of each dealt polynomial. -/
def base (t : Task G) (p : Place) : Form := let _ := t; one (.inl (L.base p))
/-- The program of the task, from the opened cells, the toss that tests the dealing and the public signs. -/
def program (cells : Fin 728 → Cell → Fp) (g0 : Coin) (signs : Signs) : Rounds G (Option Results) := L.run cells g0 signs
/-- The matrix of pairs: 1 at both places of a pair, and 2 on the diagonal for a square. -/
def Layout.mat (k k' : Fin 656) : ℝ :=
  (L.pairs.countP fun p => p = (k, k')) + (L.pairs.countP fun p => p = (k', k))
/-- The bound on the operator norm of that matrix, at the constants of a block (`true`) and at those of shorter sessions. -/
def normCap : Bool → ℝ | true => 4.2 | false => 5
/-- At most 656 ciphertexts, or 176 at the constants of shorter sessions, at most 728 distinct pairs, the bound on the norm, distinct dealt cells, all cells in
range, rounds that meet `Rounds.Lists`,
and at most `2^23` values opened by the program, from round 4 on. -/
structure Layout.Fits (t : Task G) : Prop where
  pairs : L.pairs.length ≤ 728 ∧ L.pairs.Nodup ∧ ∀ p ∈ L.pairs, p.1 ≤ p.2 ∧ p.2.val < L.cts
  norm : ∀ a : Fin 656 → ℝ, ∑ k, (∑ k', L.mat k k' * a k') ^ 2 ≤ normCap L.block ^ 2 * ∑ k, a k ^ 2
  short : L.block = false → L.cts ≤ 176
  base : Function.Injective L.base ∧ ∀ p, (L.base p).1.val < L.cts
  shown : ∀ p c, L.Shown t p c → p.val < L.pairs.length
  within : ∀ cells g signs, (L.run cells g signs).Within (fun f => ∀ v, f.1 v ≠ 0 →
    v.elim (·.1.val < L.cts) (·.1.val < L.pairs.length)) 8388608
  lists : ∀ cells g signs, (L.run cells g signs).Lists t.to.isSome
end MoulinBlock.Engine
