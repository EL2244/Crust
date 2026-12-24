import Frm.PadsAll
namespace Frm.Sum
open Skel Comp Lean.Grind Frm.Lss

section
variable {ι O : Type}
/-- Draw the entry k of the table, if it has none. -/
noncomputable def draw (d : Dist O) (T : ι → Option O) (k : ι) : Dist (ι → Option O) :=
  if T k = none then d.map fun y => put T k (some y) else .pure T
noncomputable def fill (d : Dist O) : List ι → (ι → Option O) → Dist (ι → Option O)
  | [], T => .pure T
  | k :: l, T => (draw d T k).bind (fill d l)
end

variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]
/-- A request and an ordered pair of parties. -/
abbrev PKey (Pt L X O : Type) := GReq Pt L X O × Pt × Pt
abbrev Tab (Pt L X O : Type) := PKey Pt L X O → Option O
/-- The pairs of i with the parties in l, in both orders. -/
def pairs (x : GReq Pt L X O) (i : Pt) (l : List Pt) : List (PKey Pt L X O) := l.flatMap fun j => [(x, i, j), (x, j, i)]
/-- The sum of s(x, i, j) − s(x, j, i) over j in l. -/
def part (K : Type) [CommRing K] [Mod K O] (T : Tab Pt L X O) (x : GReq Pt L X O) (i : Pt) (l : List Pt) : O :=
  msum K l fun j => (T (x, i, j)).getD 0 + neg K ((T (x, j, i)).getD 0)
/-- The adversary reads the value of a pair with a corrupt party. -/
noncomputable def readPair (cor : Pt → Bool) (d : Dist O) (T : Tab Pt L X O) (k : PKey Pt L X O) : Dist (Option O × Tab Pt L X O) :=
  if cor k.2.1 = true ∨ cor k.2.2 = true then (draw d T k).map fun T' => (T' k, T') else .pure (none, T)
/-- **Pairwise pads**: a value s(x, i, j) for each request and ordered pair, drawn at its first use. The pad of i is the sum of
s(x, i, j) − s(x, j, i) over the members j. Only the view of the adversary reads cor. -/
noncomputable def pairPads (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) :
    Res (Pt × GReq Pt L X O) O (PKey Pt L X O) (Option O) where
  σ := Tab Pt L X O
  init := .pure fun _ => none
  hon T q := (fill d (pairs q.2 q.1 q.2.r.W) T).map fun T' => (part K T' q.2 q.1 q.2.r.W, T')
  adv := readPair cor d

/-- The simulator adds to a message the values that its sender shares with corrupt members. -/
noncomputable def addKnown (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) (V : Tab Pt L X O)
    (q : Pt × GReq Pt L X O) : Option O → Dist (Option O × Tab Pt L X O)
  | none => .pure (none, V)
  | some m => (fill d (pairs q.2 q.1 (q.2.r.W.filter cor)) V).map fun V' => (some (m + part K V' q.2 q.1 (q.2.r.W.filter cor)), V')

/-- The MPC layer for weighted shares, on a source of shares Y, tags and pairwise pads. -/
noncomputable def padEnginePair (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (d : Dist O) (Y : Src Pt Pb (R → X) A C) :=
  (summers S co B Q').on ((Y.par (tags B.cor (Msg Pt R L X O))).par (pairPads K B.cor d))
noncomputable def padPairStep (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) (N D A C : Type) (V : Tab Pt L X O) :
    (N ⊕ (Pt × GReq Pt L X O)) ⊕ (A ⊕ PKey Pt L X O) → Prog ((N ⊕ (Pt × GReq Pt L X O)) ⊕ (A ⊕ Empty))
      ((D ⊕ Option O) ⊕ (C ⊕ Empty)) (((D ⊕ Option O) ⊕ (C ⊕ Option O)) × Tab Pt L X O)
  | .inl (.inl n) => (inL (inL (call n))).map fun b => (.inl (.inl b), V)
  | .inl (.inr q) => (inL (inR (call q))).bind fun m => .coin (addKnown K cor d V q m) fun r => .ret (.inl (.inr r.1), r.2)
  | .inr (.inl a) => (inR (inL (call a))).map fun c => (.inr (.inl c), V)
  | .inr (.inr k) => .coin (readPair cor d V k) fun r => .ret (.inr (.inr r.1), r.2)
/-- The simulator keeps the values of pairs with a corrupt party. -/
noncomputable def padPair (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (d : Dist O) (N D A C : Type) :
    Simu ((N ⊕ (Pt × GReq Pt L X O)) ⊕ (A ⊕ PKey Pt L X O)) ((D ⊕ Option O) ⊕ (C ⊕ Option O))
      ((N ⊕ (Pt × GReq Pt L X O)) ⊕ (A ⊕ Empty)) ((D ⊕ Option O) ⊕ (C ⊕ Empty)) :=
  ⟨Tab Pt L X O, fun _ => none, padPairStep K cor d N D A C⟩

end Frm.Sum
