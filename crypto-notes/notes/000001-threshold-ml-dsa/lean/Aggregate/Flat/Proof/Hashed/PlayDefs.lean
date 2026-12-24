import Aggregate.Flat.Proof.Hashed.PlayTree
import Aggregate.Flat.Statement.Prover

/-! # The honest prover of category 3, as a plan

The prover follows a strategy that survives run by run. It hashes each tree that it commits in full, sends the root,
tries nonces until the round's value lets the strategy go on, and opens rows with their siblings. The plan's output is the
proof words from here on.
-/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Reader (Nw cut posOf)
variable [F : Frame] {A : Type}

/-- **Survival run by run,** for a prover that commits rows of the plan's widths. `rw i x` is row `x` of tree `i` as words,
and run `j` passes with chance at least `ks[j]`. -/
def SurvQ (p : Flat3.Plan) (R : A → Prop) : Iop F.Row A → (ℕ → ℕ → List Word) → List ℚ → Prop
  | .done o, _, ks => ks = [] ∧ ∃ a ∈ o, R a
  | .send _ k, rw, ks => ∃ m, SurvQ p R (k m) rw ks
  | .commit i _ k, rw, ks => ∃ r : ℕ → List Word, (∀ x, (r x).length = p.width i) ∧
      ∀ m, SurvQ p R (k m) (Function.update rw i r) ks
  | .chal _ μ k, rw, δ :: ks => ENNReal.ofReal δ ≤ Pr μ {c | SurvQ p R (k c) rw ks}
  | .chal _ _ _, _, [] => False
  | .read i t xs k, rw, ks => 0 < t ∧ SurvQ p R (k fun h => F.row i (rw i (xs h))) rw ks

/-- A plan of the honest prover. -/
abbrev HPlan := Aggregate.Hashed.Plan

section
variable {C C' V O O' : Type}
/-- A plan with its output changed, and with its cells changed. -/
def _root_.Aggregate.Hashed.Plan.mapOut (f : O → O') : HPlan C V O → HPlan C V O'
  | .done o => .done (o.map f)
  | .ask c k => .ask c fun v => (k v).mapOut f
  | .seek n δ cell good k => .seek n δ cell good fun i v => (k i v).mapOut f
@[inherit_doc Aggregate.Hashed.Plan.mapOut]
def _root_.Aggregate.Hashed.Plan.mapCell (φ : C → C') : HPlan C V O → HPlan C' V O
  | .done o => .done o
  | .ask c k => .ask (φ c) fun v => (k v).mapCell φ
  | .seek n δ cell good k => .seek n δ (fun i => φ (cell i)) good fun i v => (k i v).mapCell φ

/-- Asks the cells in turn, and goes on with their values. -/
def asks : List C → (List V → HPlan C V O) → HPlan C V O
  | [], k => k []
  | c :: cs, k => .ask c fun v => asks cs fun vs => k (v :: vs)
end

section
variable {C O : Type} (φ : Cell Srt → C) (tree : Compile.Tree)
/-- Hashes the nodes of `n` heights from `h + 1` on, and goes on with all digests. -/
def nodesPlan : ℕ → ℕ → (ℕ → ℕ → Dig) → ((ℕ → ℕ → Dig) → HPlan C Val O) → HPlan C Val O
  | _, 0, dg, k => k dg
  | h, n + 1, dg, k => asks ((List.range (2 ^ n)).map fun j => φ (.node (posOf tree (h + 1) j) (dg h (2 * j))
      (dg h (2 * j + 1)))) fun vs => nodesPlan (h + 1) n (fun h' j => if h' = h + 1 then dig (vs.getD j 0) else dg h' j) k
/-- Hashes the whole tree over `rows` through `φ`, and goes on with its digests. -/
def treePlan (depth : ℕ) (rows : ℕ → List Word) (k : (ℕ → ℕ → Dig) → HPlan C Val O) : HPlan C Val O :=
  asks ((List.range (2 ^ depth)).map fun j => φ (.leaf tree (leaf j) (cut (rows j)))) fun vs =>
    nodesPlan φ tree 0 depth (fun _ j => dig (vs.getD j 0)) k
end

/-- Words that `d` reads as `m`. -/
def enc {M : Type} (d : Decode M) (m : M) : List Word :=
  if h : Function.Surjective d.run then List.ofFn (Function.surjInv h m) else []

/-- What the prover holds: the open transcript, the rows of the committed trees, the roots that the check holds, and the
digests of each tree. -/
structure Hst where
  link : Link
  rows : ℕ → ℕ → List Word
  roots : ℕ → Dig
  dgs : ℕ → ℕ → ℕ → Dig
/-- The transcript with more words. -/
def Link.say (l : Link) (w : List Word) : Link := { l with msg := l.msg ++ w }
@[inherit_doc Link.say]
def Hst.say (st : Hst) (w : List Word) : Hst := { st with link := st.link.say w }

/-- The count of tries for a nonce of grinding value `g`, and the words of try `i`. -/
def triesOf (g : ℕ) : ℕ := if g = 0 then 1 else 2 ^ (g % 64 + 6)
@[inherit_doc triesOf]
def nonceOf (g i : ℕ) : List Word := if g = 0 then [] else [Fin.ofNat _ i]

variable (p : Flat3.Plan) (odds : ℕ → ℚ) (k : A → Iop F.Row Unit) (gs' : List ℕ)
/-- The strategy survives this part and the part `k` after it. -/
abbrev Lives (q : Iop F.Row A) (rw : ℕ → ℕ → List Word) (gs : List ℕ) : Prop :=
  SurvQ p (fun _ => True) (andThen q k) rw ((gs ++ gs').map odds)

/-- **The honest prover** of one part of a check. It outputs the proof words of this part, and then those of `cont`. -/
def hplay (cont : A → Hst → HPlan (Cell Srt) Val (List Word)) :
    Iop F.Row A → List Step → List ℕ → Hst → HPlan (Cell Srt) Val (List Word)
  | .done o, _, _, st => o.elim (.done none) fun a => cont a st
  | .read i _ xs c, ss, gs, st =>
    let pos := (univ.image xs).sort (· ≤ ·)
    if pos = [] then .done none else (hplay cont (c fun h => F.row i (st.rows i (xs h))) ss gs st).mapOut
      ((pos.flatMap (st.rows i) ++ path (st.dgs i) 0 pos (p.depth i)) ++ ·)
  | .send M c, .msg (M := M') d :: ss, gs, st =>
    if h : M' = M ∧ ∃ m, Lives p odds k gs' (c m) st.rows gs then
      let w := enc d (cast h.1.symm h.2.choose)
      (hplay cont (c h.2.choose) ss gs (st.say w)).mapOut (w ++ ·)
    else .done none
  | .commit i M c, .msg (M := M') d :: ss, gs, st =>
    if h : M' = M ∧ ∃ r : ℕ → List Word, (∀ x, (r x).length = p.width i) ∧
        ∀ m, Lives p odds k gs' (c m) (Function.update st.rows i r) gs then
      treePlan id (F.tree i) (p.depth i) h.2.choose fun dg =>
        let w := List.ofFn (dg (p.depth i) 0) ++ List.replicate (d.w - F.hw) 0
        (hplay cont (c (cast h.1 (d.run fun j => w.getD j 0))) ss gs ⟨st.link.say w, Function.update st.rows i h.2.choose,
          Function.update st.roots i fun j => w.getD j 0, Function.update st.dgs i dg⟩).mapOut (w ++ ·)
    else .done none
  | .chal C _ c, .draw (C := C') d :: ss, g :: gs, st =>
    if h : C' = C ∧ d.w ≤ 208 then
      let dec (v : Val) : C := cast h.1 (d.pad 208 h.2 (stream v))
      .seek (triesOf g) (odds g) (fun i => (st.link.say (nonceOf g i)).next.last)
        (fun v => Lives p odds k gs' (c (dec v)) st.rows gs) fun i v =>
        (hplay cont (c (dec v)) ss gs { st with link := (st.link.say (nonceOf g i)).closed v }).mapOut (nonceOf g i ++ ·)
    else .done none
  | _, _, _, _ => .done none

end Aggregate.Flat3
