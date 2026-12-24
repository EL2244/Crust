import ExactSeeds.Robust.Proof.Plan
/-! The parties as a caller of words, of tallies and of the oracle on all other calls. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open RobustTools (Wording Tallying Committing)
open SlotRuns.Proof (beside)
open scoped ENNReal

namespace Setup
variable (X : Setup) (μ : X.G.Streams)
/-- The streams of `μ`, with the words of places from `w`, and the words of tallies and the hidden pieces of blinds from `v`. -/
def tab (w : X.words.Table) (v : X.entering.Table) : X.G.Streams :=
  { μ with
    word := fun r g c e => w (r, g) ⟨c, e⟩
    tally := v.1
    blind := fun x c i U => if U = X.G.plus then v.2 x c i else μ.blind x c i U }
/-- The store of `j` on all streams. -/
def whole (m : X.Mem) (st : X.St) (j : X.G.H) : X.G.Store :=
  store (wires (Shares.Wire.value X.A X.s st.values) m.named j) (μ.mix m.streams) j
/-- The call for the message of `j` on the view `u`. -/
def sending (m : X.Mem) (st : X.St) (u : X.G.Sight) (j : X.G.H) : X.words.Send :=
  ⟨X.label u, j, X.frame u, fun p => X.own μ m st u j p.1 p.2⟩
/-- The acts of tallies and their answers. -/
abbrev Act := X.entering.commits.Act X.entering.Own
abbrev Act.Ans : X.Act → Type := Committing.Act.Ans X.entering.Blinds
abbrev Split := (X.words.Send ⊕ X.Act) ⊕ X.G.Hash
abbrev Split.Ans : X.Split → Type := Two (Two (fun _ => X.words.Msg) (Act.Ans X)) Hash.Ans
def act (y : X.Act) : Prog X.Split (Split.Ans X) (Act.Ans X y) := call (R := Split.Ans X) (.inl (.inr y))
/-- Calls on tallies go to the host of tallies, and all others to the oracle beside it. -/
def splitCall : (z : X.G.Hash) → Prog X.Split (Split.Ans X) z.Ans
  | .tally z => X.act (.hash z)
  | z => call (R := Split.Ans X) (Sum.inr z)
/-- The parties over hosts of words and of tallies. The state of tallies in the side stays as it is. -/
def split : X.G.Side X.ρ X.Split (Split.Ans X) X.Party :=
  X.withAccounts X.splitCall
    { parties X.ρ X.cap X.splitCall (fun y => pure (X.H y)) X.a X.s μ with
      sends := fun m j u _ x => do
        let y : X.words.Msg ← call (R := Split.Ans X) (.inl (.inl (X.sending μ m x.1 u j)))
        pure (fun c e => if IsBare e then X.own μ m x.1 u j c e else y ⟨c, e⟩, x)
      commits := fun m j u y x => (·, x) <$> X.act (.commit u.g j (u.frame y) (X.ownEntry μ m x.1 u y j))
      reveals := fun j g root x => (·, x) <$> X.act (.root g j root)
      passes := fun j g E x => (·, x) <$> X.act (.list g j E) }
def splitFront := front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) X.splitCall (fun y => pure (X.H y)) X.pk (X.split μ)
/-- The table of the oracle on tallies. -/
abbrev Tt := Tab fun _ : X.entering.commits.Hash => X.G.Dg
abbrev hashes := ro (V := fun _ : X.entering.commits.Hash => X.G.Dg) fun _ => unif X.G.Dg
/-- One table from a table on tallies and a table on all other calls. -/
def merge (S : X.Tt) (T : X.Tb) : X.Tb
  | .tally z => S z
  | z => T z
/-- True words. -/
def trueWords (w : X.words.Table) (c : X.words.Send) (_ : Unit) : PMF (X.words.Msg × Unit) := .pure (Wording.real w c, ())
/-- The honest steps of tallies, and their simulation. -/
def trueTallies (v : X.entering.Table) :=
  under X.hashes (Tallying.steps (G := X.entering) (fun x (_ : Unit) => .pure (Tallying.real v x, ())) (fun _ _ _ _ _ => True) False)
def drawnTallies := under X.hashes (Tallying.steps (G := X.entering) Tallying.ideal
  (fun L κ j a d => L.Others κ a.P j ∧ (L.goal κ a d).Tight a.rings) True)
/-- The three hosts side by side. -/
abbrev splitHost {σ τ : Type} (h : (c : X.words.Send) → σ → PMF (X.words.Msg × σ)) (k : (y : X.Act) → τ → PMF (Act.Ans X y × τ)) :=
  beside (beside h k) (ro X.G.uniform)
/-- A program with the parties behind it. -/
def served {α : Type} (B : X.Caller α) : Prog X.Split (Split.Ans X) (Ends X.ρ α) :=
  (fun y => (y.1, y.2.2.1.1.signed, y.2.2.1.1.given, y.2.2.1.1.values)) <$> B.serve (X.splitFront μ) (Mem.start _ _, X.partyStart)
end Setup
end ExactSeeds.Robust.Proof
