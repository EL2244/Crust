import SeedEngine.Statement.Simulator
/-! # Layouts: a program in any slots

This is Lemma 1 of proofs/exact-on-slots.md. On seeds a wire is a public sum of pieces, carried wires and constants. So it has a
*sharing* in each slot, with one value. A program is *relaid* if its wires move to other slots, split into parts in several slots
or go out in several sharings, while each form keeps its value. The claims say that true replies, gaps, rows and the rules (W1)
to (W3) do not read the layout. The engine's theorem then holds with the same bound, for all moduli of its setting.

**Rules (L1) to (L3) in the engine's model.** (L1) is part of `Program.Shape`: both factors of a product stand in one slot, and a place of
a bundle has its form and its mask in the slot of its position. (L2) is part of `Request.Fits`, since an address holds the slot. (L3) is
the code of Verdict, which takes one blind from the same pieces in all slots. Each sharing of an output is an output of the engine
with a name of its own, so the adversary names the points of `C⁺` on each.

**Not covered.** Loose places, as in proofs/exact-on-slots.md. Layouts that read public values: slots and bundles are fixed for each program, and drops are
public coefficients on wires in fixed slots. A side of a tie with parts in several slots, which (L1) of that file allows by name, a batch that
reads one carried wire in two slots, and a lasting wire in another slot than its own. So Lemma 1 holds here if each side of a tie and each
carried wire is read in one slot, as Table 1 asks, and each lasting wire in its own. The programs of this folder need none of these. Proposition 5 of the
engine asks only that a program meets the rules, so it follows from `AnyLayout`, and `Prep.Design.Passes` states it for batches. The
refusal of a request that names two sharings of one wire is a rule of the signer, and it stands in `Statement.Parties`. -/
noncomputable section
namespace ExactSeeds.SlotBatch
open Classical Finset Function Common
open SeedEngine (Setting Kind)
open SeedEngine.Setting (Counts real ideal bound)

variable {G : Setting} [G.Chosen]

/-! ## Programs that agree on values -/

/-- Two forms have one value, on all values of streams and carried wires and on all replies. -/
def SameForm (P : G.Program) {k : Kind G.H G.σ} (φ φ' : G.Form k) : Prop := ∀ h e, P.form φ' 1 none h e = P.form φ 1 none h e
/-- The same for two wires. -/
def SameWire (P : G.Program) {k : Kind G.H G.σ} (w w' : G.Wire k) : Prop := ∀ h e, P.wire w' none h e = P.wire w none h e
/-- A place keeps its row of the table of places, its code and the value of its form. Panels may change. -/
def SameRole (P : G.Program) {k : Kind G.H G.σ} : G.Role k → G.Role k → Prop
  | .idle, .idle => True
  | .input j v, .input j' v' => j' = j ∧ v' = v
  | .note j v, .note j' v' => j' = j ∧ v' = v
  | .kept _ φ, .kept _ φ' => SameForm P φ φ'
  | .opened _ φ a, .opened _ φ' a' => SameForm P φ φ' ∧ a' = a
  | .sum S t w c a, .sum S' t' w' c' a' => SameForm P ⟨[], w⟩ ⟨[], w'⟩ ∧ S' = S ∧ t' = t ∧ c' = c ∧ a' = a
  | _, _ => False
/-- `P'` is `P` under another layout. It may differ in slots, in how forms are split, in panels, bundles, and the layout and joined
products of the check.
Each of its outputs is a sharing of an output of `P`. -/
structure Relaid (P P' : G.Program) : Prop where
  rest : P' = { P with
    role := P'.role, maskSlot := P'.maskSlot, claim := P'.claim, reads := P'.reads, out := P'.out, bit := P'.bit, side := P'.side
    wide := P'.wide, narrow := P'.narrow, lines := P'.lines, blocks := P'.blocks, layout := P'.layout, bundle := P'.bundle
    pack := P'.pack, rings := P'.rings, coins := P'.coins, expand := P'.expand, joins := P'.joins }
  roles : ∀ p, SameRole P (P.role p) (P'.role p)
  claims : ∀ c, (P'.claim c).map (·.1) = (P.claim c).map (·.1) ∧
    ∀ j φ φ', P.claim c = some (j, φ) → P'.claim c = some (j, φ') → SameForm P φ φ'
  reads : ∀ s c, (P'.reads s c).map ({ · with slot := G.base }) = (P.reads s c).map ({ · with slot := G.base })
  bits : ∀ j l i, SameWire P (P.bit j l i) (P'.bit j l i)
  sides : ∀ ι, SameWire P (P.side ι) (P'.side ι)
  outputs : ∀ s o' u', P'.out s o' = some u' →
    ∃ o u, P.out s o = some u ∧ u'.tag = u.tag ∧ u'.knows = u.knows ∧ SameWire P u.wire u'.wire
/-- The rules (W1) to (W3), which read values only. The rule on loose masks is void here. -/
structure OnValues (P : G.Program) (M : G.Matching) : Prop where
  (separates : P.Separates) (meets : P.Meets) (splits : P.Splits M) (ordered : P.Ordered M) (unread : P.Unread M)
  (cancels : P.Cancels M) (gaps : P.Gaps M)

/-! ## One slot for each form -/

/-- The sharing of a wire in slot `s`, from the same pieces, carried wires and constants. -/
def inSlot {k : Kind G.H G.σ} (s : G.σ) (w : G.Wire k) : G.Wire k := { w with slot := s }
def formIn {k : Kind G.H G.σ} (s : G.σ) (φ : G.Form k) : G.Form k :=
  ⟨φ.prods.map fun t => (inSlot s t.1, inSlot s t.2), φ.lin.map (inSlot s)⟩
def roleIn {k : Kind G.H G.σ} (s : G.σ) : G.Role k → G.Role k
  | .kept S φ => .kept S (formIn s φ)
  | .opened S φ a => .opened S (formIn s φ) a
  | .sum S t w c a => .sum S t (w.map (inSlot s)) c a
  | x => x
variable (G) in
/-- A layout that names one slot for the form and mask of each place, for each claim, carried wire and output, for the bits of each
number, and for the side of each tie. -/
structure Placing where
  place : G.Place → G.σ
  claim : G.Claim → G.σ
  carried : (s : G.S) → G.Car s → G.σ
  output : (s : G.S) → G.Out s → G.σ
  number : G.Num → G.σ
  tie : G.Ties → G.σ
/-- The program under this layout. -/
def laid (P : G.Program) (ℓ : Placing G) : G.Program :=
  { P with
    role := fun p => roleIn (ℓ.place p) (P.role p), maskSlot := ℓ.place
    claim := fun c => (P.claim c).map fun x => (x.1, formIn (ℓ.claim c) x.2)
    reads := fun s c => (P.reads s c).map ({ · with slot := ℓ.carried s c })
    out := fun s o => (P.out s o).map fun u => { u with wire := inSlot (ℓ.output s o) u.wire }
    bit := fun j l i => inSlot (ℓ.number l) (P.bit j l i), side := fun ι => inSlot (ℓ.tie ι) (P.side ι) }

/-! ## The claims -/

/-- **Values do not read the layout.** True replies, runs, the wires of sums, own claims, gaps of ties and the values of rows
are the same. -/
def SameValues : Prop := ∀ (G : Setting) [G.Chosen] (P P' : G.Program), Relaid P P' →
  (∀ h x e, P'.truth h x e = P.truth h x e) ∧ (∀ h x e r, P'.run h x e r = P.run h x e r) ∧
  (∀ h e, P'.summed h e = P.summed h e ∧ P'.Holds h e = P.Holds h e ∧ P'.gap h e = P.gap h e) ∧
  ∀ c W v l, (P'.row c none W v l).value = (P.row c none W v l).value
/-- **The rules hold under each layout,** with the same matching, once the new program has the sizes and slots that the engine asks for and
its joined products, if any, keep the weighted sum of the rows. -/
def AnyLayout : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Matching) (P P' : G.Program),
  Relaid P P' → OnValues P M → P'.Shape X → P'.Good M X
/-- **Such layouts relay each program** that has no loose place. -/
def Relays : Prop := ∀ (G : Setting) [G.Chosen] (P : G.Program) (ℓ : Placing G), (∀ p, ¬ P.Loose p) → Relaid P (laid P ℓ)
/-- **Lemma 1.** Let each program of a profile be some program that meets the rules on values, under any layout. Then the engine and
its simulator over the functionality lie within the bound of the engine. -/
def OnSlots : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching), G.Ok → 2 ≤ X.width → X.used.Nonempty →
  X.rowed ⊆ X.used →
  (∀ x y, X.parse x = some y → #y.fields ≤ X.width ∧ y.prog.Shape X ∧ ∃ P, Relaid P y.prog ∧ OnValues P (M y.prog)) →
  ∀ k, 1 ≤ k → (∀ c ∈ X.used, k ≤ SeedEngine.residues (G.ring c).Λ) →
  ∀ (α : Type) (E : Prog G.Call (SeedEngine.Setting.Call.Ans G) α) (c : Counts), c.Bound E →
    statDist ((real X).law E) ((ideal X M).law E) ≤ bound X c k 1
end ExactSeeds.SlotBatch
