import Refine.SeedEngine.Statement.Honest
import Refine.SeedEngine.Statement.OnLanes
/-! # Honest steps modulo 2^n, P and the large prime

These claims read no code. They follow such values through the draws, the low bit, a form, the terms and the bundles. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The lanes of a vector in a ring, the points of holders and the slots. -/
structure Reading (R : Type) where
  lanes : Vec → List R
  (point slot : ℕ → R)
def readE (P : Plan) : Reading K := ⟨Vec.ks, pointE (deg P), slotE P.terms⟩
def readQ : Reading Fq := ⟨Vec.qs, pointQ, slotQ⟩
def readZ (P : Plan) (n : ℕ) : Reading (Lam n) := ⟨Vec.ls n, pointZ (deg P) n, slotZ P.terms n⟩
def readP : Reading Fp := ⟨Vec.ps, pointP, fun _ => 0⟩
def readSix : Reading Six := ⟨Vec.sixes, fun j => inSix (pointP j), fun _ => 0⟩
def readLarge : Reading Large.Fp := ⟨Vec.larges, Large.pointP, fun _ => 0⟩
def readLarge6 : Reading Large.Six := ⟨Vec.large6s, fun j => Large.inSix (Large.pointP j), fun _ => 0⟩
/-- The vectors y j of the holders in S have c lanes, which share the values v in slot s with degree d. -/
def Reading.Shares {R : Type} [CommRing R] (A : Reading R) (c s S d : ℕ) (y : ℕ → Vec) (v : ℕ → R) : Prop :=
  (∀ j ∈ members S, (A.lanes (y j)).length = c) ∧ ∀ i < c, OnCurve A.point (A.slot s) S d (fun j => (A.lanes (y j)).getD i 0) (v i)
/-- The vector has the form of the ring, in at least n bits modulo 2^n. -/
def Vec.In : Ring → Vec → Prop
  | .Z n, .two h _ => n.val ≤ h
  | .L n, .two h _ => n.val = h
  | .P, .big _ | .Six, .six _ | .Large, .large _ | .Large6, .large6 _ => True
  | _, _ => False
/-- All lanes modulo 2^n are points of the Galois ring. -/
def Vec.Points (m n : ℕ) (v : Vec) : Prop := ∀ y ∈ v.ls n, ∃ f, y = along (zetaL m n) m f

/-- **Drawn points share the sum of the pieces, or of their second forms,** in all bits that are held. So both wires of a source come from
the same pieces. A holder that knows a source modulo P holds its values. -/
def DrawWide : Prop := ∀ aes P setup seed k u rid (x : ℕ → Mem), Sourced P → DrawOk P → Agree P.terms setup seed k →
  ∀ w < P.nodes.val.length, ∀ r a form, let G := region P r.val
    ((node P w).op = .Drawn r a ∧ form = id ∨ (node P w).op = .Second r a ∧ form = secondForm G.unit) → G.stream = u →
    ∀ S < 2 ^ P.terms.n.val,
    let X (i : ℕ) (κ : Bytes) : ℕ := form (cellAt aes P.terms.long κ G (a.val + i))
    let all {R : Type} [AddCommMonoid R] (g : Bytes → R) := overAll P.terms setup seed rid G g
    let On {R : Type} [CommRing R] (A : Reading R) :=
      A.Shares (node P w).count.val G.slot.val S P.terms.f.val fun j => (drawn aes P (k j) u rid (x j)).points w
    match (node P w).ring with
    | .Z _ => ∀ b, 1 ≤ b → b ≤ heldBits P w → On (readZ P b) fun i => all (X i ·)
    | .L n => 1 ≤ n.val → On (readZ P n.val) fun i => all fun κ => along (genL n.val) 256 fun c => X (256 * i + c) κ
    | .P => On readP (fun i => all (X i ·)) ∧ ∀ j < P.terms.n.val, (node P w).op = .Drawn r a → Owns G.family j →
        (drawn aes P (k j) u rid (x j)).values w = .big ((List.range (node P w).count.val).map fun i => all (X i ·))
    | .Six => On readSix fun i => all fun κ => sixFrom ((List.range 6).map fun c => X (6 * i + c) κ)
    | .Large => On readLarge fun i => all (X i ·)
    | .Large6 => On readLarge6 fun i => all fun κ => Large.sixFrom ((List.range 6).map fun c => X (6 * i + c) κ)
    | .Residue => On readQ fun i => all (X i ·)
    | _ => True
/-- **The low bits of points share the low bits of the values.** -/
def LowWide : Prop := ∀ P h c s S d (y : ℕ → List (Lam h)) (z : ℕ → ℕ), Valid P.terms → 1 ≤ h →
  (readZ P h).Shares c s S d (fun j => .two h (y j)) (z ·) →
  (readE P).Shares c s S d (fun j => .k (Vec.two h (y j)).lows) fun i => bitK ((z i).testBit 0)
/-- **A form less its mask is shared** with degree 2f, and with degree f if it has no product and no star, if its wires share the values V
with degree f. -/
def FormWide : Prop := ∀ P (x : ℕ → Mem) slot S, Plain P → ∀ p < P.steps.val.length, let s := step P p; ∀ f ∈ s.form,
  let Keeps {R : Type} [CommRing R] (A : Reading R) := ∀ V : ℕ → ℕ → R,
    (∀ w ∈ s.mask.toList.map (·.val) ++ reads f, (∀ j ∈ members S, ((x j).points w).In s.ring) ∧
      A.Shares (node P w).count.val slot S P.terms.f.val (fun j => (x j).points w) (V w)) →
    (∀ j ∈ members S, (masked (x j).points s .none).In s.ring) ∧ A.Shares s.count.val slot S
      ((if f.products.val = [] ∧ f.star = none then 1 else 2) * P.terms.f.val) (fun j => masked (x j).points s .none)
      (Words.maskedAt V (fun a => (node P a.2.val).count.val / 256) s)
  (∀ n, s.ring = .Z n → Keeps (readZ P n.val)) ∧ (s.ring = .P → Keeps readP) ∧ (s.ring = .Large → Keeps readLarge)
/-- **Terms add up to the value** in the slot of a place that is not packed, if the degree lies under the number of senders. BuiltPanels gives this
bound for the degree of FormWide. -/
def TermsWide : Prop := ∀ P (x : ℕ → Party) d, Regular P → ∀ p < P.steps.val.length, let s := step P p
  s.packed = none → (∀ j ∈ members s.senders.val, (x j).plan = P ∧ (x j).me = j) → d < (members s.senders.val).card →
  let y (j : ℕ) := masked (x j).mem.points s ((x j).mem.handed p)
  let On {R : Type} [CommRing R] (A : Reading R) := A.Shares s.count.val s.slot.val s.senders.val d y
  let lanes := List.range s.count.val
  (∀ j ∈ members s.senders.val, (y j).In s.ring) → match s.ring with
    | .Z n => ∀ z : ℕ → ℕ, (∀ j ∈ members s.senders.val, (y j).Points (deg P) n.val) → On (readZ P n.val) (z ·) →
        partSum P x p = numbersOf n.val (lanes.map z)
    | .L n => ∀ v, On (readZ P n.val) v → partSum P x p = .two n.val (lanes.map v)
    | .P => ∀ v, On readP v → partSum P x p = .big (lanes.map v)
    | .Six => ∀ v, On readSix v → partSum P x p = .six (lanes.map v)
    | .Large => ∀ v, On readLarge v → partSum P x p = .large (lanes.map v)
    | .Large6 => ∀ v, On readLarge6 v → partSum P x p = .large6 (lanes.map v)
    | _ => True
/-- **Bundles modulo 2^n open to the values.** Let each message hold the bundles of its holder after those of bits and residues, and let
the packed places share their values z with degree 2f. Then no fill bit is set, the covers vanish, and each place gets its values. -/
def BundlesWide : Prop := ∀ P setup seed k r g (x : ℕ → Mem) (M : List Bytes) (z : ℕ → ℕ → ℕ), Plain P → Agree P.terms setup seed k →
  1 ≤ r → r ≤ rounds P → M.length = P.terms.n.val →
  (∀ j < P.terms.n.val, ∃ a b, a.length = bundledFirst P r ∧ M[j]! = a ++ ringBundleBytes (k j) P (x j) r g ++ b) →
  (∀ p ∈ places P r, let s := step P p; s.packed.isSome → ∀ n, s.ring = .Z n → let y (j : ℕ) := masked (x j).points s .none
    (∀ j < P.terms.n.val, (y j).Points (deg P) n.val) ∧
      (readZ P n.val).Shares s.count.val s.slot.val (preparers P) (2 * P.terms.f.val) y (z p ·)) →
  (∀ b ∈ M, RingsFit P r b) ∧ ∀ i < (places P r).length, let s := step P (places P r)[i]!; s.packed.isSome → ∀ n, s.ring = .Z n →
    unpacked P r M i = numbersOf n.val ((List.range s.count.val).map (z (places P r)[i]!))

/-- These steps do not chain into a batch. FormWide needs In, which DrawWide does not give. Modulo 2^n TermsWide and BundlesWide need Points,
which neither of the two gives. No witness meets their premises. -/
def HonestWide : Prop := DrawWide ∧ LowWide ∧ FormWide ∧ TermsWide ∧ BundlesWide

end Refine.SeedEngine.Batch
