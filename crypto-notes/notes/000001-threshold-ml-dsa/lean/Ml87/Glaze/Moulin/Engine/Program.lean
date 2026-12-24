import Ml87.Glaze.Moulin.Engine.Ring
import Moulin.Engine.Setup
-- A copy of `Moulin.Engine.Program`, cut to what is used here, with no constant changed.
/-! # Tasks, programs and layouts

A program runs on formulas that are affine in the cells of ciphertexts (random values) and of pairs of ciphertexts
(their products). It opens values round by round. In key generation and resharing the parties also deal Shamir shares
of masks to the receiving committee, modulo `P` and modulo `q`. The program and its places are data of a layout, and
the files `Statement/Engine` of `Game`, `Centred/Game`, `Joined` and `Groups`, and `SmallPool/Statement/Session`, give the layouts in use.

*The dealing keeps the sizes of ML-DSA-65.* It has 1,280 wide masks for `s₁`, which has 1,792 coefficients at ML-DSA-87, and
5,895 places for the key vector with its MAC key and tags. So the tasks `make` and `hand` cannot generate or reshare a key of
this set. Glaze runs batches, which deal nothing, and its layouts end each other task with no output. -/
open Common
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {α β ι : Type} [Fintype ι] {n : ℕ}

/-- The point of party `j` modulo `P`. -/
def node (j : Party G) : Fp := (G.point j : ℕ)
/-- The point of party `j` modulo `q`. -/
def nodeq (j : Party G) : Fq := (G.point j : ℕ)
/-- The places of the dealing modulo `P`: 5,895 masks for the key vector, its MAC key and its tags, and six that mask the
test. -/
abbrev Place := Fin 5895 ⊕ Fin 6
/-- The places of the dealing modulo `q`: 1,280 wide masks for the `s₁` of ML-DSA-65, and 21 that mask the test of share conversion. -/
abbrev Low := Fin 1301
/-- What a receiver holds from the dealing, in both fields. -/
abbrev Dealt := (Place → Fp) × (Low → Fq)
/-- A party's own inputs to the dealing: the higher coefficients of its polynomials in both fields, and its integer share
of each wide mask. -/
abbrev Inputs := (Fin 127 → Place → Fp) × (Fin 127 → Low → Fq) × (Low → ℤ)
/-- The toss that tests the dealing modulo `P`: six vectors of weights. -/
abbrev Coin := Fin 6 → Fin 5895 → Fp
/-- The six weighted sums that a receiver announces. -/
def said (g : Coin) (v : Dealt) : Fin 6 → Fp := fun l => v.1 (.inr l) + ∑ p, g l p * v.1 (.inl p)
/-- A value for each party, and one for the point 0 or the coordinator (`none`). -/
abbrev Points (G : Setup) := Option (Party G) → Dealt
/-- The announced sums and the opened sums at 0 lie on polynomials of degree below the threshold. -/
def OnePolynomial (ρ : ℕ) (Y : Fin 6 → Fp) (y : Party G → Fin 6 → Fp) : Prop :=
  ∀ l, ∃ F : Polynomial Fp, F.degree < G.t ρ ∧ F.eval 0 = Y l ∧ ∀ i ∈ G.on ρ, F.eval (node i) = y i l
/-- A list as a vector, with zeros past its end. -/
def vec (y : List Fp) : Fin n → Fp := fun i => y.getD i 0

/-- Key generation on committee `ρ`, a batch of `K` attempts by the signers `P` on a stored share, or a resharing to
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
/-- The test on a task that reads no stored share. -/
def Task.Ok (t : Task G) : Prop := (∀ ρ ∈ t.to, G.t ρ ≤ #(G.on ρ)) ∧ match t.kind with
  | .make _ => True
  | .batch P home _ K => P ⊆ G.on home ∧ G.t home ≤ #P ∧ 4 ≤ K ∧ K ≤ 32 ∧ 4 ∣ K
  | .hand P home _ ρ => P ⊆ G.on home ∧ G.t home ≤ #P ∧ ρ ≠ home

/-- A cell of a ciphertext. -/
abbrev Spot := Fin 176 × Cell
/-- A cell of a ciphertext or of a pair. -/
abbrev Var := Spot ⊕ Fin 192 × Cell
/-- An affine formula in the cells. -/
def Form : Type := (Var → Fp) × Fp
instance : AddCommGroup Form := inferInstanceAs (AddCommGroup (_ × _))
instance : Module Fp Form := inferInstanceAs (Module Fp (_ × _))
instance : One Form := ⟨(0, 1)⟩
/-- The formula on values or shares `σ`, without its constant. -/
def Form.on (f : Form) (σ : Var → Fp) : Fp := ∑ v, f.1 v * σ v
/-- The formula that is the cell `v`. -/
def one (v : Var) : Form := (Pi.single v 1, 0)

/-- What a party holds after a round: the toss, the announced sums and the opened values. -/
structure Heard (G : Setup) where (g : Coin) (y : Party G → Fin 6 → Fp) (v : List Fp)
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
/-- The public values and the formulas of the shared outputs. -/
structure Results where (told : List Fp) (held : List Form)

/-- The number of ciphertexts, the pairs to multiply, the cells that are dealt, the cells of pairs that are opened at
once, and the program. -/
structure Layout (G : Setup) where
  (cts : ℕ) (pairs : List (Fin 176 × Fin 176)) (base : Place → Spot) (shown : Fin 192 → Cell → Prop)
  (run : (Fin 192 → Cell → Fp) → Coin → Rounds G (Option Results))
variable (L : Layout G)
/-- The values of all cells, where a cell of a pair is the product of its two cells. -/
def Layout.exact (val : Spot → Fp) : Var → Fp :=
  Sum.elim val fun x => val ((L.pairs.getD x.1 0).1, x.2) * val ((L.pairs.getD x.1 0).2, x.2)
/-- Cell `c` of pair `p` is opened at once. -/
def Layout.Shown (_t : Task G) (p : Fin 192) (c : Cell) : Prop := L.shown p c
/-- The value at 0 of each dealt polynomial. -/
def base (t : Task G) (p : Place) : Form := let _ := t; one (.inl (L.base p))
/-- The program of the task, from the opened cells and the toss that tests the dealing. -/
def program (cells : Fin 192 → Cell → Fp) (g0 : Coin) : Rounds G (Option Results) := L.run cells g0
/-- The matrix of pairs: 1 at both places of a pair, and 2 on the diagonal for a square. -/
def Layout.mat (k k' : Fin 176) : ℝ :=
  (L.pairs.countP fun p => p = (k, k')) + (L.pairs.countP fun p => p = (k', k))
/-- At most 176 ciphertexts and 192 distinct pairs, a matrix of pairs of operator norm at most 5, distinct dealt cells, all cells in range, rounds that meet
`Rounds.Lists`, and, beside the cells of pairs that open at once, at most `2^21`
opened values. -/
structure Layout.Fits (t : Task G) : Prop where
  pairs : L.pairs.length ≤ 192 ∧ L.pairs.Nodup ∧ ∀ p ∈ L.pairs, p.1 ≤ p.2 ∧ p.2.val < L.cts
  norm : ∀ a : Fin 176 → ℝ, ∑ k, (∑ k', L.mat k k' * a k') ^ 2 ≤ 25 * ∑ k, a k ^ 2
  base : Function.Injective L.base ∧ ∀ p, (L.base p).1.val < L.cts
  shown : ∀ p c, L.Shown t p c → p.val < L.pairs.length
  within : ∀ cells g, (L.run cells g).Within (fun f => ∀ v, f.1 v ≠ 0 →
    v.elim (·.1.val < L.cts) (·.1.val < L.pairs.length)) 2097152
  lists : ∀ cells g, (L.run cells g).Lists t.to.isSome
end Moulin.Engine
