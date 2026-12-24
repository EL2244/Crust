import Refine.Yedoma.Statement.Laid
/-! # A line is the sum of its residues

The numbers that dealers enter in bits are bound to residues, so a line in bits and the sum that a party forms on its points agree. -/
noncomputable section
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.seed_engine.program (Wire)
open _root_.ExactSeeds (Fp)
open Common (Fq)
variable {R : Type} [CommRing R]

/-- The residue in lane i of an entry: the value of its side, or the number that the holders outside a set entered. -/
def Entry.residue (V : Values) (v : Wire → ℕ → R) (e : Entry) (i : ℕ) : R := match e.owner with
  | .outside _ => V.number e.bits i
  | _ => e.side.elim 0 (v · i)
/-- The value of its source. -/
def Entry.drawn (v : Wire → ℕ → R) (e : Entry) (i : ℕ) : R := e.source.elim 0 (v · i)
/-- Line k, from a value x for each lane of each entry. -/
def Dealing.row (D : Dealing) (L : Lines) (x : Entry → ℕ → R) (k : ℕ) : R :=
  D.code.row L.count (fun w => joined (fun e => x D.entries[e]!) L.words[w]!) k
/-- The holders outside each set entered the value of its source, as honest holders do. -/
def Entered (D : Dealing) (L : Lines) (V : Values) (v : Wire → ℕ → R) : Prop := ∀ w ∈ L.words, ∀ x ∈ w, let e := D.entries[x.1]!
  ∀ U, e.owner = .outside U → ∀ i < e.count, (V.number e.bits i : R) = e.drawn v i

/-- **On tied replies a line is the row of its residues plus the offset.** Under early lines these residues are the sources. -/
def LinesTied : Prop := ∀ D n (V : Values) L r r', Dealt D n → Opened D n false r → Opened D n true r' → Bound D n false → Bound D n true →
  Covers D L → V.Tied n → ∀ k < L.count,
    (L.long → (V.line D L k : Fq) = D.row L (Entry.residue V V.long) k + D.code.offset 23 ∧
      (Early D L → Entered D L V V.long → D.row L (Entry.residue V V.long) k = D.row L (Entry.drawn V.long) k)) ∧
    (¬ L.long → (V.line D L k : Fp) = D.row L (Entry.residue V V.short) k + D.code.offset 10 ∧
      (Early D L → Entered D L V V.short → D.row L (Entry.residue V V.short) k = D.row L (Entry.drawn V.short) k))

/-- **The sum that a party forms is the row of the sources**, if it reads v for them. -/
def MixesRows : Prop := ∀ [Engine] (D : Dealing) L r x r' (v : Wire → ℕ → ZMod (modulusOf L.long)), Covers D L →
  (∀ e ∈ D.entries, e.long = L.long → ∀ w ∈ e.source, ∃ l, Play.residues (modulusOf L.long) w r = some (l, r) ∧ l.length = e.count ∧
    ∀ i < e.count, ((l[i]! : ℕ) : ZMod _) = v w i) →
  D.mixed L r = some (x, r') → x.length = L.count ∧ ∀ k < L.count, ((x[k]! : ℕ) : ZMod _) = D.row L (Entry.drawn v) k

/-- **The leaders of gates** hold numbers that add up to the side of their tie. -/
def GatesTied : Prop := ∀ (L : Layout) n U carried (V : Values), L.Stands n U carried → L.Links n → V.Tied n → ∀ g ∈ L.gates,
  ∀ k < n.count g.mu, ∑ i ∈ Finset.range L.profile.f, (V.number g.bits[i]! k : Fq) = V.long g.side k

end Refine.Yedoma.Deal
