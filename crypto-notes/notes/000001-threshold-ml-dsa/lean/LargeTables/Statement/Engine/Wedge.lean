import LargeTables.Statement.Engine.Supply

/-! # The engine for large groups: keys of three

The wedge dealing on points (section 1 of proofs/seed-engine-large.md, and section 6 of specs/large-engine.md). A *deal* is one run of one dealer on the
streams of groups of holders. Dealing on pair keys is one case, and the wedge on keys of three is another. A program whose words come from sound deals and
a mix has the property Shifts.

**Against specs/large-engine.md.** The nodes are any e + 1 receivers, and the zeros of the second correction are any f holders. The second step is any additive map onto
the code that fixes its words and keeps the points of these f holders, which holds layout 6 of proofs/seed-engine-large.md. The claim SecondStep shows such a
map for sources and gates, and not for lifts or
layout 6. So an instance deals lifts on pair keys, where the specification deals their wires by the wedge. All slots of the difference are listed, where the specification
leaves out the coordinates that vanish. The wedge on columns and keys of four or more are not covered, nor is the set-up that makes the keys. No program on
keys of three is shown. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine

/-- One deal among the holders H, of words with points in W and chosen values in Val. The stream of each group gives it one value in X. The map fix gives the
corrections from the list. -/
structure Deal (H W Val : Type) where
  (Col X L : Type)
  [cols : Fintype Col] [x : AddCommGroup X] [l : AddCommGroup L]
  dealer : H
  draft : H → (Finset H → X) → (Col → Val) → Col → W
  list : (Finset H → X) → (Col → Val) → L
  fix : L → H → Col → W
attribute [instance] Deal.cols Deal.x Deal.l
namespace Deal
variable {H W Val : Type} [AddCommGroup W] [AddCommGroup Val] (d : Deal H W Val) (code : AddSubgroup (H → W)) (chosen : (H → W) →+ Val)
/-- Two families of streams agree on the groups of at most g holders that hold j. -/
def Alike (g : ℕ) (j : H) (u u' : Finset H → d.X) : Prop := ∀ B, j ∈ B → #B ≤ g → u B = u' B
/-- The deal runs on keys of at most g holders and serves against f holders. Drafts and lists are additive and read own keys only, drafts less corrections are
words with the chosen values, and words that vanish on C' are the drafts of hidden streams with the list zero. -/
structure Sound (g f : ℕ) : Prop where
  adds : ∀ u u' v v', (∀ j, d.draft j (u + u') (v + v') = d.draft j u v + d.draft j u' v') ∧ d.list (u + u') (v + v') = d.list u v + d.list u' v'
  own : ∀ j u u' v v', d.Alike g j u u' → (j = d.dealer → v = v') → d.draft j u v = d.draft j u' v' ∧ (j = d.dealer → d.list u v = d.list u' v')
  fits : ∀ u v c, let y := fun j => d.draft j u v c - d.fix (d.list u v) j c; y ∈ code ∧ chosen y = v c
  hides : ∀ (C' : Finset H) (y : d.Col → H → W), #C' ≤ f → d.dealer ∉ C' → (∀ c, y c ∈ code ∧ ∀ j ∈ C', y c j = 0) →
    ∃ u, (∀ B, ¬ Disjoint B C' → u B = 0) ∧ d.list u (chosen <| y ·) = 0 ∧ ∀ j c, d.draft j u (chosen <| y ·) c = y c j

/-- The map onto the code that Pool.Meets asks for. -/
def Meets (meet : (H → W) × Val →+ H → W) : Prop := (∀ s v, meet (s, v) ∈ code ∧ chosen (meet (s, v)) = v) ∧ ∀ y ∈ code, meet (y, chosen y) = y
/-- **One word on pair keys.** The key of the group {p} is the own key. -/
@[reducible] def pair (p : H) (meet : (H → W) × Val →+ H → W) : Deal H W Val where
  Col := Unit
  X := W
  L := H → W
  dealer := p
  draft j u v _ := if j = p then meet (fun l => u {p, l}, v ()) p else u {p, j}
  list u v l := if l = p then 0 else u {p, l} - meet (fun l => u {p, l}, v ()) l
  fix a j _ := a j
end Deal

/-- The data of a wedge: the dealer, the nodes, the words in use, the slots of the wire, the zeros of the second correction, and the second step. A word holds a
point of the wire and further points in W, such as those of a cover, which come from pair keys. -/
structure Wedge {H σ : Type} (k : Ring H σ) (W Val : Type) [AddCommGroup W] [AddCommGroup Val] where
  (dealer : H) (nodes words : Finset H) (used : Finset σ) (zeros : Finset H)
  meet : (H → k.P × W) × Val →+ H → k.P × W
namespace Wedge
variable {H σ W Val : Type} [Fintype H] [LinearOrder H] [AddCommGroup W] [AddCommGroup Val] {k : Ring H σ} (w : Wedge k W Val)
/-- The value W_ab, from the stream of the dealer, a and b. -/
def value (u : Finset H → k.P × (w.words → W)) (a b : H) : k.P :=
  if a < b then (u {w.dealer, a, b}).1 else if b < a then -(u {w.dealer, a, b}).1 else 0
/-- The draft of a receiver on the word with the name c: W_ac less the value at c of the polynomial through W_aj at the nodes j. -/
def early (u : Finset H → k.P × (w.words → W)) (c a : H) : k.P := w.value u a c - k.extend w.nodes (w.value u a) (k.pts.x c)
/-- The word of the wedge, through the drafts of the nodes, beside the streams of pair keys. -/
def first (u : Finset H → k.P × (w.words → W)) (c : w.words) (j : H) : k.P × W :=
  (k.extend w.nodes (w.early u c) (k.pts.x j), (u {w.dealer, j}).2 c)
/-- **The deal.** The first list holds D_ic for c < i. The second one holds the slots of the wire less those of the final word, and stream less word on the further
points. The other values follow from D_ci = -D_ic and D_cc = 0. -/
@[reducible] def deal : Deal H (k.P × W) Val where
  Col := w.words
  X := k.P × (w.words → W)
  L := (H → w.words → k.P) × (w.words → σ → k.P) × (w.words → H → W)
  dealer := w.dealer
  draft j u v c := if j = w.dealer then ((w.first u c j).1, (w.meet (w.first u c, v c) j).2) else (w.early u c j, (w.first u c j).2)
  list u v := (fun i c => if i ∉ w.nodes ∧ i ≠ w.dealer ∧ c < i then w.early u c i - (w.first u c i).1 else 0,
    fun c s => if s ∈ w.used then k.extend univ (fun j => (w.first u c j - w.meet (w.first u c, v c) j).1) (k.slots.a s) else 0,
    fun c j => if j = w.dealer then 0 else (w.first u c j - w.meet (w.first u c, v c) j).2)
  fix a j c := ((if h : j ∈ w.words ∧ j < c then -a.1 c ⟨j, h.1⟩ else a.1 j c) + k.fill w.used w.zeros (a.2.1 c) 0 j, a.2.2 c j)
/-- The sizes for the degree e = f + #used - 1. Words are named by receivers outside the nodes, the first ones in order. The wires of the code fit e, and the second
step keeps the points of the zeros. -/
def Ok (f : ℕ) (code : AddSubgroup (H → k.P × W)) (chosen : (H → k.P × W) →+ Val) : Prop := let e := f + #w.used - 1
  w.used.Nonempty ∧ #w.nodes = e + 1 ∧ w.dealer ∉ w.nodes ∧ #w.zeros = f ∧
  (∀ c ∈ w.words, c ∉ w.nodes ∧ c ≠ w.dealer ∧ ∀ i < c, i ∉ w.nodes → i ≠ w.dealer → i ∈ w.words) ∧ Deal.Meets code chosen w.meet ∧
  (∀ y ∈ code, k.Fits univ e (y · |>.1)) ∧ ∀ s v, k.Fits univ e (s · |>.1) → ∀ j ∈ w.zeros, (w.meet (s, v) j).1 = (s j).1
end Wedge

/-- **Both dealings are sound:** one word on pair keys, and the wedge on keys of three (Lemma 1 on the wedge with the second list, and of Lemma 2 the part that
the engine reads: words that vanish on f holders are shifts of hidden values). That the list is uniform is not claimed. -/
def DealsSound : Prop := ∀ (H W Val : Type) [Fintype H] [LinearOrder H] [AddCommGroup W] [AddCommGroup Val] (f : ℕ),
  (∀ (code : AddSubgroup (H → W)) chosen (p : H) (meet : (H → W) × Val →+ H → W) g, 2 ≤ g → Deal.Meets code chosen meet →
    (Deal.pair p meet).Sound code chosen g f) ∧
  ∀ (σ : Type) (k : Ring H σ) (w : Wedge k W Val) code chosen, w.Ok f code chosen → w.deal.Sound code chosen 3 f
/-- **A second step exists** where the slots m of the wire should equal an aim that reads m and the further points: a projection onto the domain for a source, or
a map of the slots of the cover for a gate. The further points stay as they are drawn. Chosen wires stay on pair keys. -/
def SecondStep : Prop := ∀ (H σ W : Type) [Fintype H] [Fintype σ] [AddCommGroup W] (k : Ring H σ) (f : ℕ) (h : k.Shape) (B : Finset H)
  (aim : (σ → k.P) × (H → W) →+ σ → k.P) (code : AddSubgroup (H → k.P × W)), h.used.Nonempty → #B = f → h.deg f < Fintype.card H →
  (∀ z s, s ∉ h.used → aim z s = 0) → (∀ m z, aim (aim (m, z), z) = aim (m, z)) →
  (∀ y, y ∈ code ↔ k.Fits univ (h.deg f) (y · |>.1) ∧ h.values univ (y · |>.1) = aim (h.values univ (y · |>.1), (y · |>.2))) →
  ∃ meet : (H → k.P × W) × Unit →+ H → k.P × W, Deal.Meets code 0 meet ∧ ∀ s v j, (meet (s, v) j).2 = (s j).2 ∧ (j ∈ B → (meet (s, v) j).1 = (s j).1)

/-! ## A program on deals -/
/-- The deals of one code, and their mix. -/
structure Deals (H : Type) where
  (W Val D Row : Type)
  [w : AddCommGroup W] [w' : Fintype W] [val : AddCommGroup Val] [deals : Fintype D] [rows : Fintype Row]
  code : AddSubgroup (H → W)
  chosen : (H → W) →+ Val
  deal : D → Deal H W Val
  mix : Row → (i : D) × (deal i).Col → ℤ
attribute [instance] Deals.w Deals.w' Deals.val Deals.deals Deals.rows
/-- The words as a pool, for Pool.Onto, which does not read the map meet. -/
def Deals.pool {H : Type} (p : Deals H) : Pool H := ⟨p.W, p.Val, _, p.Row, p.code, p.chosen, fun c => (p.deal c.1).dealer, 0, p.mix⟩
namespace Setting
variable {G : Setting}
/-- As Dealing, with a key for each group. -/
structure Grouped (G : Setting) where
  I : Type
  part : I → Deals G.H
  key : Finset G.H → G.Key
  read : (i : I) → (n : (part i).D) → Finset G.H → G.St →+ ((part i).deal n).X
  value : (i : I) → (n : (part i).D) → ((part i).deal n).Col → G.Priv →+ (part i).Val
  place : ((i : I) → (part i).Row → (part i).W) →+ G.Drafts
  pack : ((i : I) → (n : (part i).D) → ((part i).deal n).L) →+ G.Listed
namespace Grouped
variable (D : G.Grouped) (P : G.Program)
def streams (u : G.Streams) (i : D.I) (n : (D.part i).D) (B : Finset G.H) : ((D.part i).deal n).X := D.read i n B (u (D.key B))
/-- The lists of j, for the deals that it runs. -/
def lists (j : G.H) (u : G.Streams) (x : G.Priv) (i : D.I) (n : (D.part i).D) : ((D.part i).deal n).L :=
  if ((D.part i).deal n).dealer = j then ((D.part i).deal n).list (D.streams u i n) (D.value i n · x) else 0
def Serves (d : G.Dg) : Prop := ∀ j u x, P.list d j (u, x) = D.pack (D.lists j u x) ∧ P.draft d j (u, x) =
  D.place fun i r => ∑ c, (D.part i).mix r c • ((D.part i).deal c.1).draft j (D.streams u i c.1) (D.value i c.1 · x) c.2
/-- Groups of 1 to g holders have keys, and each deal has positions of its own in their streams. It also asks for positions that a deal does not read, which an
instance pads. -/
def Apart (g : ℕ) : Prop := ∀ B, B.Nonempty → #B ≤ g → G.members (D.key B) = B ∧
  ∀ s : (i : D.I) → (n : (D.part i).D) → ((D.part i).deal n).X, ∃ a : G.St, ∀ i n, D.read i n B a = s i n
/-- The codes of the parts are those of the program, as in Dealing.Codes. -/
def Codes : Prop := let sum (δ : G.H → G.Priv) i r := ∑ c, (D.part i).mix r c • D.value i c.1 c.2 (δ ((D.part i).deal c.1).dealer)
  (∀ (C' : Finset G.H) d δ, (∀ j ∈ C', d j = 0) → P.Words d δ → ∃ y : (i : D.I) → (D.part i).Row → G.H → (D.part i).W,
    (∀ i r, (D.part i).pool.Quiet C' (y i r) ∧ (D.part i).chosen (y i r) = sum δ i r) ∧ ∀ j, P.Agree (D.place fun i r => y i r j) (d j)) ∧
  ∀ (y : (i : D.I) → (D.part i).Row → G.H → (D.part i).W) δ, (∀ i r, y i r ∈ (D.part i).code ∧ (D.part i).chosen (y i r) = sum δ i r) →
    P.Words (fun j => D.place fun i r => y i r j) δ
end Grouped
end Setting
/-- **The part of Lemma 2 that the proof reads, on keys of groups.** -/
def DealtOnGroups : Prop := ∀ (G : Setting) (D : G.Dg → G.Grouped) (P : G.Program) (g : ℕ), (∀ d, (D d).Serves P d ∧ (D d).Apart g ∧ (D d).Codes P ∧
    ∀ i n, (((D d).part i).deal n).Sound ((D d).part i).code ((D d).part i).chosen g G.f) →
  (∀ C', #C' ≤ G.f → (∀ d i, ((D d).part i).pool.Onto C') → P.Shifts C') ∧ P.Local ∧
  ((∀ d j u x, P.list d j (u, x) = 0 → (D d).lists j u x = 0) → ∃ fix, P.Corrects fix)

end LargeTables
