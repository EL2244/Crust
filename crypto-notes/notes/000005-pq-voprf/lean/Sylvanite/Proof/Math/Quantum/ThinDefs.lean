import Sylvanite.Proof.Math.Quantum.LocalInst
import Sylvanite.Spec.QuantumTree
import Sylvanite.Proof.Math.Quantum.ChainSuites
import Sylvanite.Proof.Math.Quantum.AlgSparse
import Sylvanite.Proof.Math.Quantum.OmuExt
import Sylvanite.Proof.Math.Quantum.KeyGenEmb
/-! The online extractor as a game in which only the Merkle tree's inputs are compressed. -/
open ENNReal
namespace Sylvanite.Nizk
open Quantum
open Sylvanite.Comp hiding pure
variable {St Tab Wit Coins Msg Part Leaf X D Q₂ Y α σ : Type} {R₂ : Q₂ → Type} {RY : Y → Type}

def ofTree : Tree Leaf D → HQ St Msg Leaf D
  | .inl (i, v) => .leaf i v
  | .inr (i, a, b) => .node i a b

/-- `G` on the tree's inputs and `H` elsewhere. -/
def withTree (G : ∀ t, TreeR Leaf D t) (H : ∀ q, Ans St Msg Leaf D X q) :
    ∀ q, Ans St Msg Leaf D X q
  | .inl h => (treeOf (.inl h)).elim (H (.inl h)) G
  | .inr x => H (.inr x)

/-- A read that asks for tree inputs, with the other answers fixed. -/
def treeAt (H : ∀ q, Ans St Msg Leaf D X q) :
    ∀ q, Comp (Tree Leaf D) (TreeR Leaf D) (Ans St Msg Leaf D X q)
  | .inl h => (treeOf (.inl h)).elim (pure (H (.inl h))) (ask (R := TreeR Leaf D))
  | .inr x => pure (H (.inr x))

/-- The register with the work space and initial state of `M` and the tree inputs `DT`. -/
@[reducible] def treeReg {Q' : Type} (M : Reg Q') (DT : Finset (Tree Leaf D)) : Reg (Tree Leaf D) where
  W := M.W
  D := DT
  init := M.init

variable {M : Reg (Q St Msg Leaf D ⊕ Q₂)} {DT : Finset (Tree Leaf D)}

/-- `DT` is the set of tree inputs that the register can query. -/
def TreeDom (M : Reg (Q St Msg Leaf D ⊕ Q₂)) (DT : Finset (Tree Leaf D)) : Prop :=
  ∀ t, t ∈ DT ↔ .inl (.inl (ofTree t)) ∈ M.D

theorem ofTree_treeOf {q : Q St Msg Leaf D} {t} (h : treeOf q = some t) : q = .inl (ofTree t) := by
  rcases q with (_ | _ | _ | _ | _) | _ <;> simp only [treeOf, reduceCtorEq] at h <;>
    split at h <;> cases h <;> rfl

theorem treeOf_ofTree (t : Tree Leaf D) :
    treeOf (.inl (ofTree t) : Q St Msg Leaf D) = some t := by
  rcases t with ⟨i, _⟩ | ⟨i, _⟩ <;> exact dif_pos i.2

theorem withTree_congr {G G' : ∀ t, TreeR Leaf D t} {H H' : ∀ q, Ans St Msg Leaf D X q} {q}
    (h : ∀ t, treeOf q = some t → G t = G' t) (h' : H q = H' q) : withTree G H q = withTree G' H' q := by
  rcases q with q | q
  swap; · exact h'
  simp only [withTree]
  cases e : treeOf (.inl q : Q St Msg Leaf D)
  exacts [h', h _ e]

/-- The query when everything but the tree is fixed. -/
def treeQuery (hD : TreeDom M DT) (q : Query (SumR (Ans St Msg Leaf D X) R₂) M)
    (H : ∀ q, Ans St Msg Leaf D X q) (H₂ : ∀ q, R₂ q) : Query (TreeR Leaf D) (treeReg M DT) where
  at' w := ((q.at' w).bind Sum.getLeft?).bind treeOf
  σ G := q.σ (joinH (withTree G H) H₂)
  dom w t h := by
    rcases e : q.at' w with _ | c | c <;> simp [e] at h
    exact (hD t).2 (ofTree_treeOf h ▸ q.dom w _ e)
  reads G G' w h := q.reads _ _ w fun c e => by
    rcases c with c | _
    exacts [withTree_congr (fun t et => h _ (by simp [e, et])) rfl, rfl]
  keeps G w := by rw [q.keeps]

variable [Fintype X] [Nonempty X] [Fintype D] [Inhabited D] [DecidableEq D]
  [DecidableEq (Tree Leaf D)] {P : Iop St Tab Coins Msg Part Leaf X} {Rel : St → Tab → Prop}
  {ε : ℕ → ℝ≥0∞} {a : ℕ} (r : Rbr P Rel ε a) (K : Rules St Tab Leaf D) (wit : St → Tab → Wit)

/-- The extractor looks at positions of the domain only, and their indices fit the encoding. -/
def Rbr.Narrow : Prop := P.logN ≤ 31 ∧
  ∀ st f f' ms xs, (∀ i < 2 ^ P.logN, f i = f' i) → r.ext st f ms xs = r.ext st f' ms xs

/-- The table extracted from a view of the tree, for the challenges `xs`. -/
noncomputable def extT (v : St × Proof Msg Part D) (xs : List X)
    (p : Quantum.Part (TreeR Leaf D)) : Tab :=
  r.ext v.1 (resolve K.pn K.pl (treeTab (St := Unit) (Msg := Unit) p) P.logN v.2.rt) v.2.msgs xs

/-- One call, with the oracles outside the tree fixed to `H` and `H₂` and the calls `Y` answered
by `g`. `none` ends the game when the extracted table fails the test. -/
noncomputable def tgame (hD : TreeDom M DT) (H : ∀ q, Ans St Msg Leaf D X q) (H₂ : ∀ q, R₂ q)
    (g : ∀ y, σ → PMF (RY y × σ)) : ∀ x : XQry M R₂ Part X Y, σ →
    GameX (TreeR Leaf D) (treeReg M DT) Tab (Option (XAns RY (Option Wit) x × σ))
  | .inl (.act I), s => (fun j => some (j, s)) <$> callX (.inl (.inl (.act (M := treeReg M DT) I)))
  | .inl (.query q), s => (fun j => some (j, s)) <$>
      callX (.inl (.inl (.query (treeQuery hD q H H₂))))
  | .inr (.inl (.inl q)), s => (fun a => some (a, s)) <$> readsX (treeAt H q)
  | .inr (.inl (.inr q)), s => pure (some (H₂ q, s))
  | .inr (.inr (.inl v)), s => readsX ((ver P v).subst (treeAt H)) >>= fun b =>
      if b then (fun W => if K.test v.1 W then some (some (wit v.1 W), s) else none) <$>
        callX (.inr (extT r K v (chalsM (m := Id) ⟨fun q => H (.inl q), fun q => H (.inr q)⟩ v.1 v.2)))
      else pure (some (none, s))
  | .inr (.inr (.inr y)), s => some <$> coin (g y s)

end Sylvanite.Nizk
